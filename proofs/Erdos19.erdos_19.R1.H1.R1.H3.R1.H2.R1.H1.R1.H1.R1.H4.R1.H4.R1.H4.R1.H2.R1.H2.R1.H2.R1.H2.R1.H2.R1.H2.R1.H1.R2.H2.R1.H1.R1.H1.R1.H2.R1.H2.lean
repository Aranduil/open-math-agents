import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1060_1096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 9,
    reject 9,
    reject 9,
    shareMany (0x8b0542a909b6735942a630854662b1365074568a7911428a18320, (packedPaletteRows 17 0x118802a805d042e804724038604c2426108704276803aa01d280e920748452412d1806884)) [(0x29aa5392b8657b0342536075464b7170958764a96411426017320, (packedPaletteRows 20 0x8c4016020ea0114809a0844a02a4807104388144302e0a17044b8214340299010b0085204250212410908)), (0x84a641769b5813b8095380754676a2037489b74aa912125027360, (packedPaletteRows 16 0x8c04160126804d28039200c500621070c0b8485c210e084ac80b5205a50151816844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x135b3802427857a93448b973b69549a59476856021712012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0837497b27b81832ab5695762a3a54089453b56415129014320, color 0x02b73a869478629ba889460a721903874ab9356311624014320, exclude, color 0x08972b43932a4ab67685370b1a1774968aba956123192012430, exclude, exclude, color 0x0a3482279a1970b95a87b4a7244a7350b489356318129014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b8a3467a83503496b7867a2579b127891a25785601536012430, (packedPaletteRows 17 0x5c002c04252012805320208a01c422a1815084680943202d804aa80a5200a80912408902)) [(0x47b3283572a490149618a98235b56ab78693b4715602961013420, (packedPaletteRows 15 0x3f0013040f4106a0144c00228111088881541129900eb00a5401a4229180e842)), (0x17448023b8763a36496a8927b5356b9482985a765601512012430, (packedPaletteRows 15 0xe00a68215240490104502a1811090a8285411118056b0075404a80952116842))] [reject 9, exclude, exclude, exclude, exclude, color 0x21447375789396ba940895185ab8a76139b8756032521013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1848b275290a546a9529a8b6299638346a8915630146b013420, reject 0, reject 10, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19a6248943573047875a845a9a9296287a35656071315012340, exclude, color 0x16893a2859a636704b79978827ab852b4a69374401314032610, color 0x293786a449ba01687431b698a7b984a7493b865102623023410, exclude, exclude, exclude, color 0x7059319b36268049b7b8a575866573a2b58938a10126a725910, exclude, exclude, exclude, exclude, color 0x4289a756ba07653a181a2982369b2478529a665301635012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    shareMany (0x14a38739287592753b9a914a64b058467ab746185608351014320, (packedPaletteRows 14 0x7040720278903c420220850c0a8214c05260244c80b60112c02d4046902)) [(0x485923a74b82715247152ab3a790365876b138755606461013420, (packedPaletteRows 22 0x2740098023a805d2022821328099204c808e2101104b8605c21259012c02a58042a02d405492094845241292052884))] [exclude, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27843013ab57329a57b959a8a9438784a975265101285024310, reject 9, color 0x0813b4a7483559079a37951a9b279ab0274ab65132421021430, exclude, exclude, color 0x18b27938742b45a898253a353075ba5a7349865021419013420, reject 9, reject 9, exclude, exclude, exclude, color 0x71a903a2978a235b6089b24738a4059346b7a65415721014320, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9],
    shareMany (0x4a398301679a8219365a276450ba705691942b7a5615234024130, (packedPaletteRows 14 0x2f010f480794044500e21110c08828441122084ec1085805a90214056902)) [(0x05426a391365127048a567849579897804518692b813234026130, (packedPaletteRows 19 0x55402a6015140a88854422a2095102680a5b401d8216c02b5805a902d4056940b4905a442d2116902))] [exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0685125a956863747983409a76940a349a1574b122328031560, reject 9, exclude, exclude, exclude, exclude, reject 9, reject 9, color 0x049213783875816484aa5649726590a87192b7a613234029130, color 0x694243a53898b71562709b6ba8709a89ba724a0013234624130, exclude, exclude, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareMany (0x310094a98a4394156651857057628057672853a4b612324728310, (packedPaletteRows 19 0x1e102a901528048904c302a109305098224c10a9a016c02a5805a90254056940a4905242292096902)) [(0x429a3107b9a702538b596b4a7a887ab9038496b75611324024310, (packedPaletteRows 12 0xbc1035040a8043300a9010c481a0a0d01486015ac021404a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x037268a495a435987a68650a93520769498a765112431021430, color 0x69254041b837398417907654b757a88967324a8211326056310, color 0x3a009a7364b451699487b4072805765296b3ab611232452a310, color 0x4728534196710b83b95976892a759b37b962456015324024310, exclude, color 0x6a91857245b348b7182952ab704a6b52b987a94011865062710, exclude, color 0x294703b15a869b156b0487a889a405a86452960311326524310, exclude, exclude, exclude, exclude, exclude, color 0x345a036794719375a0865b95962a072b567a4a2112324046310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    shareMany (0x0749b3b6a315298a465818a09bb258a4b0645a625613231021430, (packedPaletteRows 12 0x7e003d401e900f4107a014cc00a4809202884243041d500ea40)) [(0x04897ab3b4a1158033a683697a7986248b02946b5612125024130, (packedPaletteRows 11 0x5e2012821530099404c901e2115104684244048d820ea40))] [exclude, exclude, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3b48735185920b43a9721b77584a97589728556019231021430, reject 9, reject 9, exclude, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareMany (0x182062b46973a473b456b30a489785869386a7927a01312912640, (packedPaletteRows 11 0x5e040700412409884543016108b044580a5c04899010a02)) [(0x193372ab89640a9724566874a5b43a38972ba9635601216013240, (packedPaletteRows 10 0x2f01038028a4014c022500105086085b009d5004a02))] [exclude, color 0x21a8479349bb679b2085a21a7878a965ba38456302375014320, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1460774852394b277b980956385467298a536a2301312568410, reject 9, reject 9, color 0x236598779a40164548aa371898456174a438557102523023690, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareMany (0x4a0783b9b9831ab65625279a485958a7b83427950612314524310, (packedPaletteRows 8 0xbc4055009e500714018601405018214a40)) [(0x049967a383bab41876a412704652765083567ba9ab12354029310, (packedPaletteRows 16 0x8c404520068209402998044a02e480f12018485c142e088704296402b00995010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x23886a474b547b68a5b361a510865b6b517389a012423031420, exclude, exclude, color 0x3969846a41710a736a9427098507a8568539a75212314024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b98487131503962524965b4a694805942b6870012315624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x382a523878544a792b759b3869a0179b51479b5a5601413013420, (packedPaletteRows 12 0xbc101e00a68211402298054a012280512028843c24020896a80)) [(0x2a74614571b834a75689826bba805648753872649b01312032510, (packedPaletteRows 14 0xb1015500aa405504168047240b8841c14020892c8096014aa0254806a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 10, exclude, color 0x784a3294298016459865639198a376286358165207175013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    shareMany (0x0b65732667943a79849a1450369b5254b08a7b298214123015760, (packedPaletteRows 10 0x2e821540259403c481e208508418281c10aa0246d00)) [(0x048a92678435158372a5715b20b983709b6674985632194014320, (packedPaletteRows 9 0x178089a8025042a601528019204421060856c80))] [color 0x4683a79238a08459b74106795ba024187486556213536012430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8769ab55450763367b34068a410287412839a7b112523021560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x047b34b6892767aa289562402a51803977135ab85631514014320 (packedPaletteRows 12 0x8a404d0412805128038904c441a180d04468214c04ada012c80) [reject 9, color 0x06ba387492390887229ab74b154ba0389a51456125359014320, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x0a746384a1b6ba942809a89a91850b769b38165232364014320, exclude, exclude, exclude, color 0x19805372a7abab828794092b0a791b54b739a65435314014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x45a81043372769469a729850b86035681958a736a611247025340 (packedPaletteRows 11 0x26020e900524099010c482e210310228215b40298216c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x840383626a54179a931579276547807a5869254011243723610, reject 10, reject 10, exclude, color 0x4583537106b4a766ab15798a5246802b6a73476012327425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x693815518774236487294830ab90564873279456b701213629510 (packedPaletteRows 9 0xd8206c044d20165011202a8845320298214c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 10, reject 10, exclude, color 0x27a6587082919474096a73157903588a3426556134216043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    reject 9,
    reject 9,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x236a754952748720398630829649a04869767354a611513014520,
    color 0x7128658a4237146058a937a2899373986a9634755602415013420,
    color 0x394a627928469350786470815a504a1695761843a512523031420,
    color 0x3894420a69482539a7365374867178306a1925785a01215718240,
    reject 9,
    reject 9,
    share 0x6845a7507652743b9330b9488a696850774a8b960b11412926510 (packedPaletteRows 0 0x0),
    color 0xa9344823768a52465a472356569715809126a7389801312017a40,
    color 0x8327a33258701849855a1076a16069a5319754a86542427013420,
    reject 9]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1096 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1096]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1096] treecertify1060_1096 (by decide +kernel)

private def treecertify1060_1104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 45,
    shareMany (0x7b13982a6597105744a9980a2b604638ba36b5915632561013420, (packedPaletteRows 19 0x3f001f040f8107c043e011f0057480aa0144c0122411102a8214c0509600492044822a242d0906812)) [(0x4738a0792854b2549165903bab651b70839b18756521423013420, (packedPaletteRows 13 0x980289205412260286c8096013ac0295014a40a50132481d22108c0)), (0x39b4560a845b07293a2b284a7151a5980b9413655621396014320, (packedPaletteRows 16 0x3d00452022500d120688814242e085701275203a5021220e8c044423a111d0850812))] [exclude, color 0x2b791a4543a7083927ab689156378a893a65456021624014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x397ba075ba97625368412848544067952b5a7a9130231421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x397baa9208ba7254391455644287a604587749b60810321517320, (packedPaletteRows 22 0xf40078806c024d02225017240a89054442a2095102286044241a108cc80660432a025241290894825a302d108a848)) [(0x0b7a3986224971ab45827706653b839580b486375612451013420, (packedPaletteRows 23 0x5f002e9017402998054a012405314098904c44262113102384234120e028ac0885801aa02d4814940b4845230290912844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74392068241287a856947b4a96a05396567a306310721514320, exclude, color 0x64771b9232b69086483a08a348799a08b7564a8123142012630, color 0x472a315903718ab8586a5649b8740467ba73908210321421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x047375395aa29381568979a74b48067a694a556216321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x798832476452b0249761a3b8b9385a3981b475695601521013420, (packedPaletteRows 21 0xf8207c045d0222404114028841c24121097048a8221c04a99014c0886011aa0294806a0244905230090914842)) [(0x1784509473ab6b3968a482576b9358b979758a465601631012430, (packedPaletteRows 22 0x704038023a403d0212501724008a014440a121704228091340099004c08260112c0095004a02949012420920548c0))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x71ab33522437916ab8468829b5095b658943756012654014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x371460b8193549792653b28b95a47887425b965102573023410, color 0x05389684487194a36729a03371582750a625765112456021430, color 0x3a1274387569403589a689a6942a36182a79556027541012340, exclude, exclude, color 0x2385934771b4068b949658a752b984476385b65101526023410, exclude, exclude, exclude, exclude, color 0x06b53927a9197a4a2b8039a72b75b0345a76956412463013420, color 0x48398b6725b651403a297399652865477b498b3102351016420, exclude, exclude, color 0x0b596a249312846a188079862b7b504a8659165335421013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4132b0569794aa48bb7298a3627358a7690387455612561013420, (packedPaletteRows 15 0x64013040980429401c8082281712078603c2422108d04898094b20156010890)) [(0x913247b658543a806b7208a762735408b73387455612561013420, (packedPaletteRows 21 0x13c009d004e402710138209c084e02270085280a92054302a0909044b6805320298116b00a54052442d2114884))] [exclude, exclude, color 0x9138b246358204764896a5b72985b489a753856012513013420, exclude, exclude, color 0x49528a3937b40679b1308798456085b78675956214153013240, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x378ab034b65846a384721575a96b05ba7845667120632125430, color 0x2a498093395204767a817a8836255780687595641315a012430, color 0x621083693a71835b59447b8456b0847998b7175120362421360, color 0x0b384842279b4968a5ba5621951954b0965a856312813013420, exclude, exclude, exclude, exclude, exclude, color 0x08378524a39ab86597a0632175193705a756856412418013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab429436537948b2a72b05869ba731a27612a9545601536014230, (packedPaletteRows 19 0x56082b0207480ba0144900222091084882443022090d04236803b20118110c0275400a80a1220a890)) [(0x12b984376ba3532a989b0586a495b6247726b9545601531014230, (packedPaletteRows 19 0xe080700495002a40550212600f20208885c242e108704878213b40299008c08754042808d2114890))] [exclude, color 0x21368b978b417a39a960a47376a298a64796256108234024130, exclude, exclude, color 0x16b39b948352287a40a8b957aba369782a69356201861013240, exclude, exclude, color 0x348909243718a5657b158a753984b979b582456207231014230, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0799864343168709a755a873259627504852965113624024130, exclude, exclude, exclude, color 0x083a16744956580a478932a986958bb72534665121623023410, color 0x198b43296a32197b53784896434670254876156025165014230, exclude, exclude, color 0x29b4670b368694b5a064579a83a37848391b73a102132827160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa843810a66917ba38524257a465769b58932b8760710312926310, (packedPaletteRows 18 0x2b0415804ac0145020e501714098214c04ada008c80460102c02d4056920b4880241151216884)) [(0x257398304758a0ba39b1a47946518b4906a4798bb012352124350, (packedPaletteRows 23 0x16080b005130009201c80a22411110888434409e180308468210c051a0254c02658032a019240c91064821a4099120c884)), (0x06524382a9783465aa198a62b9719057373a94855621478013420, (packedPaletteRows 20 0xc081d401a900d4086a011c42121813090b6803b200d8056b0045405a80a12416910b4825a40ad1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5723a3479458268aa89891646561951789a3260010342125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49aa913785b4307492650867b71a860a5728195a8512432021430, (packedPaletteRows 19 0x5e0213004b4809a042ca006221710838601c121a0886d00b5805a902d4056940b4905a440d2116902)) [(0x93bb413686a7a05432650a74457a870b9825a9615812432021630, (packedPaletteRows 20 0x9e004e802708138209c040d400e8111402198034a02e404310878224404ada00ec08b60122809d2206908)), (0x069741378b39a8b452659568378a6509742a69718a12432021430, (packedPaletteRows 21 0x18400c080d401a9003300794054900621150c0b8481c122a0896d0096045b00ad4806940b4905a442d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0197334596b4a5108b2a879a81b48b560274b8395612352024310, (packedPaletteRows 14 0x2f040d48069403c902a1813048a8225410920294c0876015a80912116904)) [(0x2a384401975617a833a706957a6b85a0769473585612652024310, (packedPaletteRows 24 0x2c105e010b0053408aa0144a0064809110488424412e1083048b8225c052da016c0896015ac02d4816a02b4a05a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07b5a89ba343964596a8523a674208b6462ab65112531021430, exclude, exclude, exclude, color 0x24394093a7807186a76851a9387459695743856112652024310, color 0x273b40564a37ab8ab08a5146387504694735b56112652024310, color 0x29346017879b71361a90875b4948530998b5756312652024310, exclude, exclude, color 0x287849a36107a99a70675a16430859695a83456312652024310, exclude, exclude, exclude, color 0x06187b387b3615756895218929068b94b35266a410324524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043a538717b4690b4a1a95821b5294a7097ab5435612573023410, (packedPaletteRows 16 0xbc10450226804d24068a034121a088d042868042c02d405092084885a42212090902)) [(0x047759831b8a6b014a396582a752a4980a3625975612583023410, (packedPaletteRows 22 0x26a0094804a014cc01e500d24098904c420e1217084682434112a0855012b6805b022d8056920b4885a422d2090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09328b8aa543b9ba556498943a4206874b95865112135024130, color 0x0471549b8b9b872a89203798548507632719856315142023140, exclude, color 0x0738585194bb46a4ba862b9549750b279a48556312893023410, exclude, exclude, color 0x8935701a364084a461935628954a89707456856212573023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8473b9143893a6b2a5650ab968582a609792485612431021430, (packedPaletteRows 13 0x178081a4055021e804930038844c30061211044782134049d500ea40)) [(0x0377548bb418634058a91869295789256b0ab2955612431021430, (packedPaletteRows 14 0x2f10075003a401d022a804f28069203c80ae120d048682154049d9012c08)), (0x01b8737ba4832894b6987309ba39592a70842a7b561a421021430, (packedPaletteRows 7 0xd2012404714038901412159008a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x485b2b49318306747961a972863b7b956978b56012431021430, exclude, color 0x3b572a61438209356977b9875b8a9745a657256018231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b337a9b28a4019739a585267914569ba127536b5604812012340, (packedPaletteRows 12 0xbe0026080a9017408a9805450222215108a881440489804ea80)) [(0x763ba8a648253974a147025625738a76891842575601531012430, (packedPaletteRows 20 0xbd0025201a810d40289805ca02e481320288904c408e1809084a80a4c048d9016c08b60142a0254814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1934a48350267aa7980577a6896984957863a56231521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2741b68993b630874b7509b5465560897a8973618512342021340, (packedPaletteRows 17 0x58202c013d201e811540219401c902a404d12068885440aa0855012a6401aa0294816a02)) [(0x714a3b796a8730469824960446509a18728563715b123b2021340, (packedPaletteRows 15 0x3e082ea015240a9015c50222417104b8811c301a1093012a6402b008d5010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a879317192baab8720429734a80967b398a56416216024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7625a18b219793025845364679a057468b953a47ab01321437520, (packedPaletteRows 14 0x23040d5006a014c9006240910818814c112e0857012260442a0214810a02)) [(0x794b658a1937329458a126437b805746861549b7a801231027530, (packedPaletteRows 12 0xbd004d021a804b300b9401c5016240d10208221404ad9004a40))] [exclude, exclude, exclude, color 0x68ab19292537403849a512374507546836894b8102371471920, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x35a7045852a21b8394b467b69a6074588ba47a9120132817530, exclude, exclude, exclude, exclude, exclude, color 0x2b4764b36310a4857b7a8617068594547a3867a102312826310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037a96b41b4674809498a3b28762a87b0832b9a65611623023410, (packedPaletteRows 12 0x3a800ca01e480504478214c0515900ac0856012aa015480aa02)) [(0x093197843b4525b0946798b2758a8674084b73655611523023410, (packedPaletteRows 19 0x5601268113402194044809e2817108a8821c242a108504428215405299004c08a60152a0294812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x38279187a045a667053a96872a0986953672a564114b3023410, exclude, exclude, color 0x08493b03562874956878736b24563bb5479137a110721625480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4877323aba48965a9605461295761793838659175602514014320 (packedPaletteRows 18 0x2f10098028a805d2006810530079404c900a24170c0b8485c2102028ec80b6045b008d5016a02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x247583656a467394a0b1838674a14b57ab58679102832021a30, exclude, exclude, exclude, color 0x5672028389649794b216b89b42605487b3958a7130351416320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96252546378404735167b086839a6480b977b984ab11532012560, (packedPaletteRows 10 0x2710138209c081d201e804511028811c21099006c08)) [(0x534686a02ab34397879b123798541075468b8254a010152712630, (packedPaletteRows 12 0x5c4015200e811130069402490222413108b8215c0499a016c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b906a65334a7968412374a89107546874a59b9210152712630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b7a082369477a5819946225976405a971a594385621351014320, (packedPaletteRows 13 0x17c003c405d401a9017408ba0134a002280111068423c10a1a00ec02)) [(0x075b98a48326307a164a292487969548017493585621351014320, (packedPaletteRows 11 0x4d402e6011280b9014c481a088d014b6802b20158116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6820704636173545b94385a853925a786b9a51279410124726130, (packedPaletteRows 13 0xd8086c011d2022805720278903c422e2055048b8212404898112c02)) [(0x042a9a35378621454b69452b86575069b135b8a2b810183623140, (packedPaletteRows 15 0x3e0126a00940899804c4826210f104988144300e120f044780a3404a9a016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318909825b705a4b52a1692ab58678a9049a37185642471013420, (packedPaletteRows 13 0x7c003c405e080f02078083c0244a02e240f0c068423c121a0896c08)) [(0x0956867248319052a747b9b97281856b0a4159685632314014320, (packedPaletteRows 16 0xbc0445402e811540279405480a22409110a8811c301e1087042a8095b20158116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x78454372a364b986475857b902367836259819b100521621340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b78946337458590a61b0a56497a2a08b371a7b85631521014320 (packedPaletteRows 11 0x16400b1013500ba043c9026241311098824c40a21811048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x537619a3674539ab848b59ab522047868b76906120321421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a3823b5948ab07424a9850767507ab8979348ab5621521013420 (packedPaletteRows 10 0x2f08038201c014d201e8047280b920344226180d048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x079436258876094a5a58316238a740918a75656231625013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4b08956436721a457113b56a97b290758a6253978010423726410 (packedPaletteRows 8 0x4c015500a6601520298904c440e1815012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, color 0x94a6936a3b142b85047156a864350882b3596b8012912526310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x48190663b5208547a49538b1596a789b03847b965621623013420 (packedPaletteRows 13 0x9a00bc04260122810740219013c482a20850c0a84214122a0895014) [reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9504402863872957186a376a526987a196876345a810423153420,
    color 0x32a389a54a896187594327067564a673818762955604512012340,
    share 0x94a008b36ba882763b574a9764537a41b23741987910862124360 (packedPaletteRows 0 0x0),
    color 0x568248a3a93624a0817697739253a7598918457a6501451013420,
    color 0x95a7498063453a2615247976a398017565269a710810234124530,
    color 0xa5384392798675a82a94622a67917056861498375601354014320,
    color 0x4a6358907425863a9397a63657970451382371a40410852127860,
    color 0x4526683275179245837198a49538376a56917a539a00241316240,
    color 0x952038834aa82761a907626274539a50471a65385641651014320,
    color 0x97239478524a806a5780a362751046a7939a68575612813013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1104] treecertify1060_1104 (by decide +kernel)

private def treecertify1060_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 45,
    reject 53,
    shareMany (0x9568314772bb06468a0a532578a4b0a87314ab78a721321031b20, (packedPaletteRows 21 0x13c009d004e402710138409c104e042701138049c012d00a2500d120480a3302198048b004490224411210a848)) [(0x4288b32a5a693586151067b6782754968a963b150704321914320, (packedPaletteRows 20 0x4d002602130057408aa0144809e208f08498284c122a085501286015aa02d481290234605221010292812)), (0x1953482bb862b85735607aa97640a937547a51695631621041320, (packedPaletteRows 22 0x12804720288904444222101104888114302e10850480822240495810ea020488124229209088404284a122d0896842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31760294846aa89b37b570658b356540817987a47a12632512430, (packedPaletteRows 18 0xb2007880aa200d0212500d202b8901440961081050a82454111d8112b0005204a48252112904)) [(0x653a984b24b510ab399a6056326a5250687b86947812431012430, (packedPaletteRows 20 0x1a202d00a26009280a901444822221110876803b101d8108b0075403a901d280e92074843a302d108e848)), (0x23b9045181457a0426b8a065a359b56083768ab98712431631420, (packedPaletteRows 19 0x16800b04058087a2055020e805328079203c5012204f0c078243c10a9880a92094845230251094844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34a86a41b187209a85b79569582327b4534676b012531031480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28617348a96359a744a9560985a145677a9286b012132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73280995a02b5a3398b794a927a437808a35456112541041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18765b3242930419783a5983785a6a96542986a7560a412012430, (packedPaletteRows 22 0x2f20038081c015d402e6001140b8905c442e2117104b8811b402d8816c08b6012aa02d480aa02348422302d0916842)) [(0x197250483798b314a58a567932a96a26848296755603417012430, (packedPaletteRows 22 0x2f08038081c015d100a501724008a05c302a1097050b8245c112e0856d00b6045b00ad6016a80b5015a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x239870ab6a9b137a3246a917427389148a96756802b16014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b26913537428970689b6abab8754653368a27a101a320219b0, exclude, exclude, exclude, color 0x7526346868351790a8a54a6ab473927b2a943b3102371012960, color 0xb57843625630475a867ba83a5929a6824a71639102314012b50, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128334ab68425a7bba67980a5b26970a854865a5613421013420, (packedPaletteRows 12 0xbc101c420e20871022860342126088f012b6045ac025220e884)) [(0x0899824376353a684b7a1a05a2697756a0242a585617431012430, (packedPaletteRows 16 0xbc1045020a601328099202480ae2407048b6805b02116010a80b4885a422d2096884)), (0x08b12349a6982450bba57389a852695b4a0439655612163013420, (packedPaletteRows 18 0x1f0211440aa04450092404f11068423c141e028f01276803b0211600ea8044903a421d208a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3726a48b89264aab920699812b15a68b4b93856013413013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a642987542809a56198a239a578536095a4356316421013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa89522349b784138a76b0567987a2175831a75946b02314015320, (packedPaletteRows 10 0x2b4015820ac084500ae5005120088824302e1088d00)) [(0x42037914aa891503b89b05786b75a7056b3a58745a21324b24310, (packedPaletteRows 23 0x26201b01135002a0415008e500324098a04c441a211310498813c210609170126680330085600ca8065010a4805210c902)), (0x2ba60345a49b5029387605871b62a7056a3957b49612314714320, (packedPaletteRows 17 0x5820ba800d020e600d280692034809e108b048a8092340218110c0285401a80a12216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x2a394804567ab2383ab56b91254ab7165b9a458012816019320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x283704a5638a299585067a697879581a6935489412314016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21876a07883b3ba699a4679546559b780b59327a0412312512360, (packedPaletteRows 14 0x2f00555004a040d008e2815108a8822c212e0240d00860102c0195016904)) [(0x379a61409b585803728a6a8246580769492536470711352426310, (packedPaletteRows 20 0x3c403d02066015280a92054808624170c0b8422c11260256d0026015ac02d4048920b4885a412d204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0xb75192096378b7544836756463ab94923b86184012152012350, exclude, exclude, color 0x0863847591474ba5a765a8021b420861b2a8765133527021430, exclude, exclude, color 0x5279a813a3b385b77249446514780ab6479218b015382029350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x324a7059957b3a298a7b856414ab708b73192b8014352124350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21386078a5477a923ab64b91756b836173ab54866502514014320, (packedPaletteRows 19 0x16800b04058089a040d00a2500720298840441161817084b8223c10a5a012c0274904a411d2050884)) [(0x170a46387b853904689a502539806547847a21569a21231621730, (packedPaletteRows 19 0x5e20128055280a92034481a21070c0b8422404ada00ac08b6015ac0215016a02b4905a422d2096902)), (0x1b9a0584227b314057b34983ab90564786487a219a63251618230, (packedPaletteRows 13 0x58801c102d402e8817402a9401c901e240b10858810405258044b00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x268946a2576158b3ab88a74205746871435ab43302351017620, exclude, color 0x7689a394a2843686a203b72a05647849a512614513271079530, exclude, exclude, exclude, color 0x274a3081bab21749816b614805746837649526b503273823510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06837751446149285b9a520a83a962608a6583799a13715023740, (packedPaletteRows 17 0x17820a9015c48060903042b68023102d8116c02b5805a902d405694054905a442d2116902)) [(0x3a6952ab74a198307b7550848479a0657729b1636b12362032140, (packedPaletteRows 13 0x78081a2055009250032405809431011810aa02a4904244112114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a44631825057a8a9750668159068a236874957123713043210, color 0x02b7357956326804a63498797ab56a90854b28a113852021630, color 0x634470b32b529847b8905768925b0871658349a131526061320, color 0x094379a55628310441b758bb2ab79aa2783548a131524027310, color 0x28536a4178149786697354869a56079b75236a7012342032140, exclude, color 0x26a58451a797237b3439a91b6417608739a5236051263021540, exclude, exclude, exclude, color 0x235484567095149a567a81387686a046a7931a9012732132450, exclude, color 0xa74293155610a78485704b584b70983b98a27b9213413023a50, exclude, color 0x05989537278b3a8b76401739b456074ab1258a2112432049530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa89261457455b427ba058932a68b7063a63189749812431036720, (packedPaletteRows 20 0xad0006042b00474086a010c48062217104b842041416090b04458215c051a0252c0836015a48112100904)) [(0x2b43a109746984b87a736059683064578687b2a9ab12312036410, (packedPaletteRows 16 0x2c102e0206a00b40899201c8086210b04898222b4011804ab0055012a4815220a902)), (0x264ab03184595645677852397a88796baba836711513241023640, (packedPaletteRows 20 0x2d0006400b01058029a205d00aa501324008a0044402209710288424c1426085701246045300ad6006904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x973b28462594a7960b3b865786a509359468a5a012453136420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b74368a76239b7469a920ab8a961ab9084298b5611432021430, (packedPaletteRows 8 0x3a8054a01e404710836202b0215500aa40)) [(0x07a83365a9424960b6591b85b25a398b6a042a865613421021430, (packedPaletteRows 11 0x3f001ea00f4407a043d00a2500712028224c051d500ea40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4659275b373098ba8962a87a7395894b78b2956011231021430, exclude, color 0x4a5238492570b89469282b795a3a78598793556011471031420, exclude, color 0x08548a2a4923782a517066978a73650a39a4856912431031420, exclude, color 0x2b7948b95745087a310a283a790854b7a987b56313251021430, exclude, color 0x072389a624a50868a8b93a59261964ba34a9656411328031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x849136345b7247918a7806759125a3ab87265934b501526026310, (packedPaletteRows 13 0x11c008d0056082301118024a0454480e1081050282253008d5014a02)) [(0x24971ba664383591a3b9057617b52a9b89a253745601724024310, (packedPaletteRows 21 0x118404a8045102e600f280892044502e221710288603421020a1104888215405260246c4086044300a15010a02)), (0x1a276395674034a78456b4a5896425ab82a531969801321021340, (packedPaletteRows 14 0x2f021140879015c4422210d0c0584204142e0256c08b6015aa0194816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x455387a398026437289914a7a4b5b49869285ab102371051370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7821309b46539568a9562a5056bb0a749a8b93266411382021350, (packedPaletteRows 16 0x7e003e801f080f8207c085e011f0051408aa0124a00640470c0b8425c052d8046a80)) [(0x35269073b789a472686aa0984651b8a0525814377411342051390, (packedPaletteRows 14 0xf10118209a2034c02e500d20298604c120a0254c40860142a029480aa02)), (0x02597a434863465b95a96207b7816750873816258b11342021340, (packedPaletteRows 13 0x13a00aa805d022a6013202a8a02c482a2215104a8811c3025804ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7688213aab734a0689a429439b7067458b17692a5901231421630, (packedPaletteRows 12 0x7c105d00a26011202386054212e085701256042b0095500aa02)) [(0x1623ab56897270b4a54a4373b29067458ab951679501321431620, (packedPaletteRows 15 0x46201e811540289401c80ae2417104286024049d8810c0886014aa0214810a02)), (0xab762384867289513549479345b057468195864b710123102a630, (packedPaletteRows 15 0x57002b4015880ac0456012b00475002828141202088504236043b00ad5004a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a1478b3852b6a0446537b2751a76b80832795a5611523023410, (packedPaletteRows 14 0x2780134409a044480aa209508428223404ad8814c08360142a0254808a02)) [(0x037a965893b1427b847590b287628059b8b964535611623023410, (packedPaletteRows 15 0x56800ea017408a98054a006481520268880c121e028f012462053021d8048a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x473b58338425199107b691588a6b732796b4556016482023410, exclude, exclude, exclude, exclude, color 0x3a750b41988041754b78aa265b64a7208b36556213523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x125a6679827564b495b34a7482307b59838451769a01321031520, (packedPaletteRows 15 0x5e040a881530089401c809a240d10868824430020297012b6045b00995010a02)) [(0x4b75829496a15988a50276791a4a1857935276a86304612012540, (packedPaletteRows 13 0x17c004c105d402e88174083a011c808e2043042080a1c04995016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x935b169a367574bb6796284307596a5147ab24a201231021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b084a6056ba3742939b143095871075468649b57b12172a15630, (packedPaletteRows 14 0xb041340889802ca0224809120488454302a0a15048a82254108d880ac08)) [(0x24a5ab37354039657896904174b9a17068a6724bb612532012530, (packedPaletteRows 9 0x118206a0154c0222415102980a3404a1a010c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x046136537467055a842797839b85b6409548bb9211732021630, color 0x2a68756430956185a07547984a9307814327aa4112632032650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a80254a438319779654809a57617058681953a7b022314714320, (packedPaletteRows 9 0xdc006c4036008a240510858285b40218116c02)) [(0x94003a65b87751a16b847051b82270586a2764b56531324824310, (packedPaletteRows 18 0x2780139009c404e082702138089c024e00aa8057280a9011c40ae108f048880953402d8104c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6085443835671a954808b71a270586a2653b7b0711324a24310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83251086903974a4956a92b463575a6802654718a717132026130, (packedPaletteRows 10 0x230411808ba045c42261097048b6805b10118116c02)) [(0x692583b6a0b3716b87209435748740ba617645284915132025130, (packedPaletteRows 13 0xd8206c0445402688134089a0144c022208f084780a5340298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x089634438126a57ba954707b5a9270586a5296389611324024310 (packedPaletteRows 9 0x11c008a803d022a804d280b8900c122a0256c08) [color 0x45a277a41968036890b658745a904b783b824b51323120143a0, exclude, color 0x2a396586781217b4306842a9067458615a437b9051321734520, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x019346876293a2b84702b98a17058643ab619b97a2314814320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2514706343636794a98a09186a4b18b9104b825aa7123b2082360 (packedPaletteRows 9 0xb5005a043cc01e240f11078843c411e2047042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x84710735264863a690b5779b2535b709658b49a231421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x097a68a4a351278b4b72357025684075a4b563a85612613013420 (packedPaletteRows 8 0x9a804d1012804f20268884421060883042) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8907438a2b33865165610775629b476055a76b18a024321514320 (packedPaletteRows 12 0x8c4046082301118049a804d0092600910848815c110e0857014) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xba461353889b50267805762489a90563831596747821421041320 (packedPaletteRows 12 0xbd005e202f0417810bc045e012f004740249204c21220853014) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3547240976a13728998a816a528706a185965347a902403156421,
    color 0x782a3148435543906965827aa769267851953a766501241021340,
    color 0x34a578535a9627804496809164503a796978123a261217201a350,
    color 0x896a3265a59914307749484758a18a65923a87655602312012340,
    color 0x564a80299370213785376a297a6684a957486351a514321014820,
    color 0x499618637a23528a3957466257985034a3184a792401781051360,
    color 0x587a03a4582961464590672768a457608367295aa913213023510,
    color 0x83326596461572375948305748a14758a2a18496a907216014230,
    share 0x95a1b5348162a375a849702b89572058667a3498b801324724310 (packedPaletteRows 0 0x0),
    color 0xa284973a823140617201397846a6054789683a574952361018520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1168] treecertify1060_1168 (by decide +kernel)

private def treecertify1060_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    reject 17,
    reject 17,
    shareMany (0x795a836748a513904980854662498502647b63a52412321017390, (packedPaletteRows 22 0x1f400f8807c044d042e8055240b9015c40a21097042b6802b02196016a80b5205a50192416908b48252212d0916844)) [(0x9b2758a632681042a3b075465b97a37059868a954813126017320, (packedPaletteRows 21 0x13a009c404e082e820b408ba013ca006480f20288a0444822210304846801302114808920448422411d1096848)), (0x537762498b9513906ba085464267890b64784b65a812521017320, (packedPaletteRows 16 0x5c041d400e804f28079015c24260294c08458052a00d480694044905221290906844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2135449837895a0a7b065478672907b895ba4ba312421018320, exclude, color 0x9b827329b5433871a55478b7a5450968a458976012391014320, exclude, exclude, exclude, color 0x73846495958139059707645b24870748857366a212621018390, exclude, color 0x1435a56738b60287b47592651784b756b8634a7021213023410, exclude, exclude, exclude, exclude, exclude, color 0x0659299741387ba657460264a5a40569486597b312321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8796734814580249a1bb3a769b5681765236b5785601253023140, (packedPaletteRows 18 0x2304174107a041480822809090b828140491a014c08960152a0094814a0244902242090914842)) [(0x37b47546b98a0269a9789365265171a48613284aba01213023490, (packedPaletteRows 16 0x5c801e201e820f40259804ca002280b12058822c4091a00ac08b6012aa0154048920)), (0x76ba138a4895026945b985a4ba768176523581765601273023140, (packedPaletteRows 18 0x1f10098203a804d042a480520208a01c44221097048280923020d8048b0095401290212404848))] [exclude, exclude, color 0x3827407aa911b68b562a94067435947a4582756183132024130, exclude, exclude, color 0xb54714baa93629752715916a370674326475885031265023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x97b81521436756068a49357b789426483457ba4102523083190, color 0x1782340a93ab487a6183b79b94823897216ba6502194a023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x057783a44933150ab9298baab997ab824ab7565148312024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75aa562384360758649480761867420958a392a5b912713013260, (packedPaletteRows 18 0x68109280a9204c2412109305038095b40118214c08b5805aa0092416910b4845a410d1216884)) [(0x23445a7685ba07576b108396ba7246307848b6479812521013520, (packedPaletteRows 21 0x155001a081d020e8049280a8a054482a2215104a88134212e0912d0096044ac02d501292094844a41251206884)), (0x47386326958b075ab8278046691b410478994573ba12512013560, (packedPaletteRows 14 0x13400b8804c103d02268047300890154480e210710428091b02195004920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x3a42640835747575a8a79b6681742134b58231b012615063270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4371ab2439865972650159a8839a6a87679826136502145013240, (packedPaletteRows 21 0x179004c4026022ea01730079015c502e2401110b8845c412e205308458213c049d820ec08b60142a0294056890)) [(0x497ba024338917b25661a75883694a86b79b85635602145013240, (packedPaletteRows 17 0x17a004c404d04228117280192004442a208708418240c108d8116c02258052a0294044902)), (0x385240175728462ab9674a98b9645986b18b76935601213037240, (packedPaletteRows 16 0x3e001e0822810520208885c421e109704856084b02158048a80a5015a48292202908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a574018b982365034695746b16a57895673ab5107213934210, reject 0, reject 0, reject 0, exclude, color 0x23a7804ba694b5a5837651b57a9278871236b56402613013240, exclude, color 0x568792ba845461b672508a3b69356781349b697102431035420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x357287696b3ab358b067498b14a921859a2539a102316056270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x953123864a47085269704296b7a4a057185197436712853013820, (packedPaletteRows 18 0x2780138045a0454a02e2115090b6805b042d8056b00b5405a80ad2416910b4825a40ad1216884)) [(0x6105932a0451085a467384962789a16708736b41b812523473520, (packedPaletteRows 12 0x6e002c80a6208908498225b04256016a8075015a408d1214884)), (0x3702a9b4057b07542aa9b236b9616798065193478412513613520, (packedPaletteRows 22 0xf80154107a042ca0262813120a84854142a029501286804304218050b0085402a80a12410910b4824240a1120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x437291a4b688a97a812b6a798ba079148476965030236124031, exclude, exclude, color 0x297460435810856973a97a328497603a5784675112125063820, exclude, exclude, exclude, color 0x43879274a6357b813504624a6a387b85b164a50012125613720, exclude, color 0x26560787b0864a97348a59b2b936703897541ab112124043620, color 0xb3622084475085a8934a7b687a156870673487a512413013520, exclude, exclude, color 0x9b36ab85a07568927a036436703684b375249a2112512073510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5182349728ab9267a7a69938b606547819768ab4b03231018230, (packedPaletteRows 21 0xbc00ac04560116820b4085a015c9002208f090b8220c10860248d0045802aa009404892044842a4111204c884)) [(0x293453069b7886464a07591652779850ba8417565a12123013420, (packedPaletteRows 19 0x5e20268113402494054808e220710288245410aa0256d00b6041b00ad600ea80b5015a482d2116902)), (0x3586b24977a8a4691a4139826b3065478174a8b6b502321018720, (packedPaletteRows 19 0x1e800f10138203c012d0416810b402694004412a091504418214b401d8056a809501224811210c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x79201347889a40561206a635a105674a8592185193432a27430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82a7165804606825b9376459b35a71750a4791389021324b34160, (packedPaletteRows 18 0x2304118082a0415009e5015202689034422e0915042a8095304258108c0255804a80a5240a902)) [(0x362ba471985983024670a592a59b60a78598731b1614312025340, (packedPaletteRows 19 0x5e801a820b402498044a02e480911048843c242a091304476802b02098050a40a50142501d240e908))] [exclude, exclude, color 0x690b5382430374587756827496809b1a78652a9121341652340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x17234a58469674a9b23675858b30861bb852a67003402125431, color 0x137b5329a6207664b4a57b979145b6986251356024913013240, exclude, exclude, exclude, color 0xa628185a5657b463087467634821a917a43254b031725023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x82a9459b2043ba96b80595697806574756a1275117412026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b9185489450a6ba266527971a87506382b6a7498612432035410, (packedPaletteRows 18 0xf80018403c041e00ae8217408198024a006480b10858813c21020a13048760422c0214040904)) [(0x2a63490174513955ab75606972b054678b796a438b12321036420, (packedPaletteRows 19 0x55042a8117402b9014c4826221310418215c04a1a010c08860142c0214810a0284a04248212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x15678a7946b5a952946b731930657895ab38764031214023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8693254a2073a970865b72466405873b769147a119321084320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097843baab11276b872964706348a7a098b429ba5613132024130, (packedPaletteRows 8 0x9a804d0222501120256082b0211500aa40)) [(0x07594346a9818a0b27276a49638578a9760497255613132024130, (packedPaletteRows 10 0x2f040541019205c48222091014b6085b022d5016a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05495781647315a74b8305998b82690439b474a212123038150, color 0x284377518460b4798316795b284a9758b689556012321031420, exclude, color 0x48325b912871b96609472387569a86357469856015134034120, exclude, exclude, exclude, color 0x37ba597b1970a23042653259ba8094ba6a25b56416196024130, color 0x3445537a9880367a9189037967420284a665467211521024530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x309968b0475542715aa286307a648b6a7283196b6011243723140, (packedPaletteRows 18 0x2a821130099404c90162811120a8485c21160a0b04858222c10aa0252c1096045aa02d4810a02)) [(0x08429973a3b4768156785a90b264537966ab1523561124a023140, (packedPaletteRows 13 0x178089a80450222805312098844c40ae090f012a6015aa01d4812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x138825995420645469738a3617489676438526a071215023410, exclude, exclude, color 0x30a8830475542775ab265392b49896b898b67a0111243923140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06827473a4b136b3a6b249508b595067a7935a265619214024310, (packedPaletteRows 11 0x5e041a8115280488144122e028f012860843009d5012a02)) [(0x7249585b59432806840b7a89465107b64a387942b611312027350, (packedPaletteRows 14 0x1f1015802aa011c902a404714068904441161215042b60852a0294806a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x235747b895b8a59ba3674549a09b7847893256a011213043210, exclude, exclude, exclude, exclude, exclude, color 0x7943aa842075456623978b768a4690368974559011215623410, exclude, exclude, color 0x09b5a5874313608a3278a96237b680283a45b5641b214024310, color 0x3a58729316937b8a58260465976b81823697b60014542152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13ab6ab7548025445628b7937586817937b4236a8901214023650, (packedPaletteRows 14 0x701038029a0454c02e4815140a8904c422a208b090684204111d810ca80)) [(0xa3763158b8502944562a97918a656978379623588b01214023510, (packedPaletteRows 16 0xad0056202b0809820ac0256008e810d28079013c40ae121708408223b02118046a80))] [color 0x14375896ba0264a763789265178974a69638aba401213023410, color 0x98410563a5475897a80b5748a01759213786567231243023140, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314a7875496958050a6457685932068a9b6892137212324034150, (packedPaletteRows 17 0x7a00bc015d00aa6015280a90144442e204d048b8215c04a98216c0846013aa02d480ea02)) [(0x42996374657085b517803aab6578064957a53964b3113210a4920, (packedPaletteRows 15 0x17001301055002a044ca00e280710888823424221083012b6045300a14814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x63925a8479a4a28703574596107586938162a85011243623140, exclude, exclude, exclude, exclude, color 0x457a6489355840809a71275606749827893a5a9311a23023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a6883aa790331649b051b4629704b6a13459a65652521014320, (packedPaletteRows 17 0x178088a800d009a5011120888844421e209110248485c121e088f014b60853021d5010a02)) [(0x6a4432ba39b17ba78104597289a05648797183b65802321916320, (packedPaletteRows 15 0x37001b400d880bc1036022a820f408aa01249012405111088482302118056a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x397865a227468095374814a9a479687234986651012a3043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1439347687450a86897960522651705ab48a85b3ba21213023490, (packedPaletteRows 9 0x38044a0144a016480f01478095b40258216c08)) [(0x2ab57a36374107448903486bb982664058186b39961272301a720, (packedPaletteRows 10 0x2a8215408aa012cc016480f10218242b4015820ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a537654276079b34961a462ab824710a795b9b113523024560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a2b374a958704a60851362968580562963b59875641723023410 (packedPaletteRows 13 0x38201c041d402a8215408aa015cc026500d20278244304258104c02) [exclude, exclude, exclude, color 0x80b31476705a8208536a576461a587136875996421243523140, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa70b12894934084a286751693575746b035476890b12932536410, (packedPaletteRows 14 0x2b8015840ac0836022b00958021a805cc02e404312018842c110a024cc10)) [(0x1a3b057a450726b994b6537a9162746803625b978921513034210, (packedPaletteRows 10 0x2a8215402b9204c241609130148680230421810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x659108a404692b68a6251857537680a29543bb9312432035410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79328a6a54560b96067392a469710748532574985811243023160 (packedPaletteRows 9 0xf8807c104540222411108a8245b04118116c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, color 0x05b7687a984046a2974363148a6a241028b3aa4132317017b90, color 0x255b637990b8a8506724aa95740a196147a3889132316016320, color 0x0a81548a6950a781b97957a272954a23976a556341b23023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x95362764b35058348a14709aa2456708695679488b12321017320 (packedPaletteRows 10 0x2740138209c0455022e5007202b8483c21060a0d012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x26398baa95079316546814a62585046b3b48ab0512321814320, color 0x3869491ba03b6252b9a8545761580a94b93260a146312524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x256b936734a0538874407196b2a190748a849b757612325051320 (packedPaletteRows 12 0xac014d402a804d28069014c50262413108a8810c212e0915012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, color 0x09832b454781a07a967a5267a753404975a6365132621013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07b428a3a594a656799061126b989430a319a6b55632125013420 (packedPaletteRows 9 0x17a007a803d021e805728088424411120851014) [reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a08164759627758820b356a8945106b92931a86b041243923140 (packedPaletteRows 7 0x55041a810124018902c41221211014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8368257a34906185a947908392145706a9167345a912423017620,
    color 0x3719a39756428644a87480398246a175691685726501253023140,
    color 0x476a30292810478a968251a96457359a09583a175613142072340,
    color 0x382a7346547869a479756262517190a589165843a501213023470,
    color 0x0573926459680535687041264a94a78693419875a712321814320,
    color 0x0420593a8a74097643a795a584772856036792816812183513240,
    color 0x344327856097a854601943a29689a056856a81477812721031520,
    color 0x234156a29590384917423a759819647206a827493806153a17650,
    color 0x7834a743a25609a5806159a23670796a3692384a5611425023410,
    color 0x2904714758209658a805367a86491a65716983a25031243623140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1216 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1216] treecertify1060_1216 (by decide +kernel)

private def treecertify1060_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013b4a586785296a03867753243a7985269704659812491041630, (packedPaletteRows 22 0x2f4003480b9805ca00a4817202a89054442a2085048b6404b1029810ea80b4a02a48152116904b4605a212d0916844)) [(0xa3415987b2988764036b527a697386a0947184655612a32012430, (packedPaletteRows 18 0x2b40158800c025d2026601728098904c422e1817090b8424410820288c8055400250212406908)), (0x58327095326810a37496ab73a87a469a847b64656412541012530, (packedPaletteRows 16 0x5c400d102e8211408088804412e1216c8036044ac02d5016920b4844241091080844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x15873b583a1236995ab074a69b47a405b146507021732421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x893a75087965613481b328b3732b7959b646564012741012530, exclude, color 0x137260b5a94709435456a41b46a25376809866a721231021540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a7b5363a47123b2984059614b7a90417a5498b021312924360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x194630ab7b6929384a3568b317b7596a58b427565601721021430, (packedPaletteRows 16 0x2a204504124041140888814120a089101246404302296006a80852042481d2112842)) [(0x7931b3a864a920837ba84b207989b6a0984427655611762021430, (packedPaletteRows 21 0xf8086a400ca012404712038881c421a109701236402b100d810ab0045402a902d404a94054902a4215180a848)), (0x193350876a7b27a84974b85316b9253a94b426575601621021430, (packedPaletteRows 15 0x5e022282174083940248082281510488481411220246c805540424821210e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x238b19585769347028a6a938669a487ab946546102145015230, exclude, exclude, color 0xa9b54039b94a1384618b65136a896a5b426578520123102a430, exclude, exclude, color 0x04837a1647b2b892a8b60977694a9b608916265133142023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b26a3b574a95039848371a3a96b75b22476565401a21021430, exclude, color 0x038b917938425367569605723759a780627b856411426021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57827834326503859b691097469a56469b728465a412431017230, (packedPaletteRows 16 0x5c102e0106820f40808a0444822210104486405b04218116a8004881a422d2096890)) [(0x08678659b23437a49a981397805ba329a07864652712421016430, (packedPaletteRows 20 0xba400d0416811728039203c80aa240d108b8605c242e108b04866403302156008a8054905a42152084884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x564a23872a76384597a38548619710682745679012514016230, exclude, exclude, exclude, color 0x3a724857a6990a43829109648653a7652746559012431816230, exclude, color 0x38568641b9757934a95412a723962a8509456970126310a2530, exclude, exclude, exclude, exclude, exclude, color 0x58427386a907327a9109a76a63152961a84656b012534154230, exclude, exclude, color 0x35546901237834ba88697b278b1997b85146520012432156430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284a83049371062951564795ba79ba3b7406a9b25611235024130, (packedPaletteRows 18 0xb01114808a20450422811528069015c4126108f04848091b20118110b0085404280ad2416890)) [(0x23904937b85168a03165a504728746b784b4a2565011235624130, (packedPaletteRows 24 0xbc4016022e90154103a044cc02e501314098904c44262113104686054242a0292c8096083b022d6010a80b5015a480d2110890))] [exclude, exclude, color 0x165a70838b429137895985bb347849177295a56401235024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x14352a8674688b3a85b750139756b7566a75896201231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74b23499375a6b6152650a759372a81bba75405101234624130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02538a4b53467893b8a762708546516870bb97249711312024350, (packedPaletteRows 14 0x2f005530059401c80aa280d110a884544106108d050680922c0214048904)) [(0x024b9786368a6784953a1259704659a0b38871a6ab13142012340, (packedPaletteRows 18 0x17040548079801ca02e481720278903c421e208d04446402b0415500aa028490124409120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x048739416785290339656878952a796062584a7113524024310, color 0x97523014839685b488693404b6309672671455a122175073180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a214837544a0688a95307625760a586b57ab5213413623410, color 0x72961b0547a35ba9236a9b2465807361a974668013452127350, color 0x723a18bb94754623a85701946590783bab68256013542127340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1344b837b795059466a9a701256b390647b792b65621231021430, (packedPaletteRows 20 0x8c801d202a821130049014450222411110888444412a1213014a8094320218110a8085015248152110884)) [(0x1437b38ab5a426843645ab619257b0ab658876a25601231021430, (packedPaletteRows 16 0x9c044d021e500524038840441260912c8036044ac0155012a0284904242252092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3025687a8ab28037496a506654b105677a39bb1141312725340, exclude, color 0x053983149ab2a946a86b3ab4687208ba2a16965148123023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2671b9443796785461b828a93108a647978b665302132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9728630958728a3466484a95b0a75610756b35971511312027340, (packedPaletteRows 19 0x4e082701178024a084480aa210909028281410ad8804c10b6045ac02d480ca02b4a05a48292216908)) [(0x23893a57874072b657a4104893b69384097598426411562021530, (packedPaletteRows 16 0x2c105e020e901740899802c80aa2815110a88454412d820cc0855805a902d2416910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x024a74b8655732815b85640538a9608a9ab6376121324034150, exclude, exclude, exclude, color 0x7463895a59142b035507a28ba8490756827ab93211342087140, exclude, exclude, color 0x437893464a26ab156b6a05929b73ab575a27470011236924130, color 0x69307596125a045b8890a53b7238067b2a697a8311a25726130, exclude, exclude, exclude, color 0x08156384672905a97247a968a95779a097a8556311236024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a55497369a263704b9507657284a30a298136844a12621081370, (packedPaletteRows 19 0x468023041541099802ca016405712098884c420e1096c4056045ac02d4816a02b4a03a482d2116904)) [(0x01238457a49b37a1876a5680278959b03276a5948913524024310, (packedPaletteRows 16 0x4c8055202e8803408b9203480ae28170c0a8425c142e090d042980a4280992416904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8b9630558b74683245b0765ab2897608327a496211321071350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0847a1954b92946b873b54806528b920587a78595613123023140, (packedPaletteRows 14 0xf020d40819803ca01e481712038481410aa0248c08a5804a482d2212908)) [(0x074951b44a62b80ba5386ab46728a826750a91655613123023140, (packedPaletteRows 15 0x1e041e880f41099804ca0264815202384844210a0850c1046045ac01d2116904))] [exclude, exclude, exclude, exclude, color 0x047396aa64759054365a4322395a187930849b9211276026150, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x24918469b273a8a753079a685a74a79b6375256011643032140, color 0x382949a46707366ab20a79b89a7b0a46a769356114312032410, color 0x06b124b8574897a8557b67a38297a308235b956311246023140, exclude, color 0x4357238a458689a20693a67a541a6758b8a2756011243023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9608b27570964a95081433b9a2a506b763ba917215321a35620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237794313a5049b57a67b159839a2b68b2a5b4a76501421021430, (packedPaletteRows 11 0x1600ae8207408a8900414220890c4076044aa0214810a02)) [(0x1297a6b3458827546b8a03487947a91a9b5952a65603613013240, (packedPaletteRows 18 0x780178201c01152022880d300790134422a108105088244411220855014b6405b042d8108a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa6425419a6928a734381520873a6574676859b8301271051430, exclude, color 0x67943727a68b51546028b969b5a785a71589aa1302312082360, exclude, color 0x39788a748b139a16502549859a36a5b74a95b65201234024130, color 0x243597ba01268537a6a83948492a549b76435a910162306b120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2144b08b97a83a75457430562968b9871047a918a5123120327b0, (packedPaletteRows 13 0x174806a042480a620910c0b84834120e024cc80662032a00d480ca02)) [(0x753950812768a6759b64209651a8b39780a6ba384812132032750, (packedPaletteRows 13 0xf8207c012d0226600328099015c48119008c40460822a0114808a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25b1a7a79573045198497b843b30689584ba1b5012132832a70, exclude, color 0x218576769897318a4306524945647589439b8b5012312032710, exclude, color 0x58370874699751b64125680294307284481399a612135032760, exclude, exclude, exclude, color 0x6998572ba6736a088a40851a59056729175bab2312123035780, color 0xb9302857a44639a6992b417465150ba66371a7a015352162340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b5a07a69474a95b456365067583b0472993b678912321031450, (packedPaletteRows 14 0xb10058081a403d102e2095090a8425c05219008c40760432a0214806a02)) [(0xa188405b6a7230945456974b3b487527980693a87012321b31540, (packedPaletteRows 16 0xad0056082b01158041a404d04026011280690114302e10850486821340499900ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x278b3787640196525459b962b3546b87398766a104321034820, color 0x743864517a8592945169a62874058467a95742a301231061530, exclude, color 0x108a5837463ab89b42517753a284750662b58a6401231721430, exclude, exclude, color 0x2b9a38439706a37b54667248a987961a71689a9102312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b8740832a5a529679871b402a75840783669b155634521014320, (packedPaletteRows 14 0x2f8007480ba205d020e5015240690154500a2115050a8225410a20256a02)) [(0x6479a07245b793156835b6905294b108724b34a7ab12623034150, (packedPaletteRows 14 0x1b400d8086c014cc026404308478244320218810c10760442a0214810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87459724b301a625606a772659a9073436ab55a134521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa483406529796582b580596265ab11984bab18a47632312014350, (packedPaletteRows 14 0x2b4015880ac1025020e501324039010441260913042b8093b041d810ea80)) [(0x03b82405a417098165245876b8a656179a09572aa931234624130, (packedPaletteRows 14 0xe900f4403a042ca022405710858423c12260256c80b6083b0229500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x167423b68951b6a0258979816a75986b5a736a9302312052310, exclude, color 0x4a9530268389a7ab70456782946784095183709126321715320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58363977842269a03b28047591176a89a6578456a012134514230, (packedPaletteRows 12 0x5c102e0202820d280b8901c420a0881014b6405b102d8206c08)) [(0x5189867326b04b6377a5275091b379860b598456a912432012430, (packedPaletteRows 8 0x5c041d20068111300889043202d8806c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03a5387543980ab1a2497838759298b170456ab121254024130, exclude, exclude, exclude, exclude, color 0x69253874a62908856078491186a7a072564659a312134014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9742b3841353a975ba185092a5b7807584682b576a01231921430, (packedPaletteRows 12 0x9c104e0227009380249405c502e22171043824332021820cc08)) [(0xa3054807149093616524b9856357b8b651095b86b921234824130, (packedPaletteRows 16 0xae0056401f1015820ac0856022b00958023a4035021e500f0c078483c210a024ec10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x34a8953a80317152497b5a789b19b8705b7a860021234524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b55067642076188b93985749a685724ba0184b6a713123023150, (packedPaletteRows 12 0x4c101e04130105440ba084d020e120d08428241410a58214c08)) [(0xa8253879703965bb7a20a96179b6a160a78654274b11532028530, (packedPaletteRows 9 0x158028a4045022e240710898421b10118208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09451682a765a737150933a794497a066859456231281041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9476831a57a9b34b5a180592235b804985652467ab01231821430, (packedPaletteRows 13 0x138209c044e008e900d28079203c5022240f0c078240411199006c08)) [(0x17a63894b039475456b2851aab3825847b9249679701231521430, (packedPaletteRows 14 0x288174107a0434a00a4057110a8844430020a01044b809332019820cc08))] [exclude, exclude, color 0x596017383a96b4a28a750a37687084568a71949215132027130, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x059a87332a5149806b6a2864974656357a07b635a512812012340 (packedPaletteRows 8 0x9d001d2026600f202b8904442060883042) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x078974a48531a9074b8ab2525682ab4059ab765132531012430, color 0x925407a2b94a633b90a6375b577185026749b56132416012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b41a86693b03694a857907b3a9b71094862475a5621a32021430, (packedPaletteRows 7 0x3e012a600710818421410860293012)) [(0x4719608386aa29345b530596812a727910a9a4875631425021430, (packedPaletteRows 9 0x9880bc103d202a8811408698034481a210d104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a7b17331585a879652ab04645791846a0768935b924312024310 (packedPaletteRows 7 0x1e202a810b24069012c11220285012) [exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, color 0x48371a97628a3565240892a651a795369865706103214524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x748460aa6135982b870264973675495b708597a32a12352036140 (packedPaletteRows 10 0x2f04112801920448086280d104a8485421060883042) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x304856072a5651378934298a308743a0a8697645a412512712630,
    color 0x9518a3739a44273866798126707a35941a92495a5601852021430,
    color 0x746549832810a2369a7220516865493057a5891786131420a5340,
    color 0x39675a2845912a806a67647395764718295235784801413035260,
    color 0x984387954a8027546565307176539a06289397a82a12421013450,
    share 0x53a2768618b7635b751860a224ba885b7434b7953a01a41041760 (packedPaletteRows 0 0x0),
    color 0x70923a067049863689a7854225a47468510596a38311213425670,
    color 0x48a97817560534954635a028769510a8479938a71721312032450,
    color 0x90480354a51a83716504796263579a768057956a8a21234624130,
    color 0xa473618496275438594195709628a2705863a7985901321821340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1282] treecertify1060_1282 (by decide +kernel)

private def treecertify1060_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3a016b936b5a72904357a076454ab2401688295a9811325421370, (packedPaletteRows 21 0xb8206a405504228057300792044809e2817120b8885c4122204f0c078244410959016a8074904a412d1084848)) [(0x46813354ab588a2b0776807645b26207148547939711325021360, (packedPaletteRows 18 0x1304098086a4054a02a121508488244410a59012c4035404a9029280a92094604a21250912844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x283b378b31a09b2ab407845647409536957a459512128418320, exclude, exclude, color 0x634988957a6b1384024ba764557a278929ab6a5012126017340, exclude, color 0x64213358975696408749076458a7071858743a8211325021360, exclude, color 0x35489487156b685399a67542b77208166239ba7011324024350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x253743a8a750892a48086457b65609479a47369112321017320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a8b3906643807943b3a78b4a1456789a291ab875622691012340, (packedPaletteRows 15 0x5e8007040520268483c21020a0104446403b101d4806a02a4905a409d180a848)) [(0x863ab3457a8902a79427b1b8654569ab8b1986325601542021340, (packedPaletteRows 19 0x460823010f4803980548082280712038820c241e109704236401310258052a80b5200a80a5280e920)), (0x94a833467b812095b3a8502a48654b05a12ba86556113b2021340, (packedPaletteRows 23 0x4e8027200f8809c104e0227004f48079401c409e180f090784253201d880ec0245803a900d404e94044903a409d090e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x2a857046761934b859a535729589b7493216861102613032450, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a2876414394053987938675a2987a287156965011426021430, exclude, exclude, exclude, color 0x089776ba26431959a554a70146409a38a147965212365014320, exclude, exclude, color 0x764a51b2547325106a48b7418839678ab3a4598102325037620, color 0x0839935a7484137057b8a696488b3a259a76856122541012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08495374625b267b4ba919b075a397b5803473a65612126013420, (packedPaletteRows 13 0x11c008a20450422805328099015412258210b0074904244251210884)) [(0x0948338962752a458ba41730a9a9775a30848a755612621013420, (packedPaletteRows 18 0x2f04134801a084d009a5017120388134301a1208c80b6085ac02d5010920b4885a412d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x415a220987239874b8a3a859279a38a79a74b56013415013420, exclude, color 0x41573209982aa845b2779aba973a5798834b656018451013420, color 0x0837a3467b464ba3a9812a7809b8809b472b656212631012430, exclude, exclude, exclude, color 0x279843768323a584976108a76a59a97246a9556012136012430, color 0x2843ba653b947098a6b92a31566084577942b98013182512430, exclude, color 0x27a6938342ab47987108ab9a728b49a7457b356019123013420, exclude, color 0x07292786597892a4b1360b798b8b430934b6856413126013420, exclude, color 0x0749a628426b5aa541836b09388b054a498b556312126013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83917069a16b27a537ba62ab59456b3979a257b15401582021360, (packedPaletteRows 13 0x7c008c8046202301118023a0104442a108904865803aa00d404c920)) [(0x28b73384675a93b52ba7057a81416ab3414a867b5602125014320, (packedPaletteRows 25 0xd4808a2034a026480320298a01c48022207102986034241a109305098244c10a59012c1046014ac0255006a0284904a44252052890)), (0x13967a487369243b8ba902a7b94568316982b6715601742021340, (packedPaletteRows 12 0x1d005e080e8055300a8a004442a2095102880a4300ad4056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a4603579834709a28ab13b9785490b5ab7918450612123513420, (packedPaletteRows 18 0x2f00554807a2055009a600d2806920348092208710278225c10a19016c10760142a0152410884)) [(0x3874206594672968ab59a053b751875066ab84597912413013420, (packedPaletteRows 23 0x1f000f10178203c01452022821328049205c482a22050c0984214142a028ec02b58012a029404c920b4825240ad1210884))] [exclude, exclude, exclude, exclude, color 0x31745877892639a4b91a8125025687945867326012463035410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8739706149825a37397a2865409587a28659465114652024310, exclude, exclude, exclude, exclude, exclude, color 0x428ab7493a8b3476b3056285158b6a8216a5b6a013412012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138240399ba876a81a5b69a4425ba4398894362b5601216024310, (packedPaletteRows 18 0xe880f24078a004411e180d09078243c111e084ec8076013ac01d500ea0234903a411d204e884)) [(0x234976a8567208b49135850a456a07b5278163abb912641012340, (packedPaletteRows 15 0x16008e900744099802ca026404d11088483c10a2028f012464052c0292416884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x183250789546734a4a39a67a482918781659256302617012340, exclude, exclude, color 0x8079a20734551349456a67816a218a799a68464305314812350, exclude, exclude, color 0x5b20706734a20956947899486a78303865472a6113532824510, exclude, exclude, exclude, exclude, exclude, color 0x36488297b9653764b439845a191703869351765207512012340, color 0x29370a9748b4b57a5b685986a359878154b93651034a1013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x492130988a4386a45b73203a6b759ab086a8b5215611452021430, (packedPaletteRows 14 0x2f04098029a404d0426804d20268811c300e0912b00b5013a48252212902)) [(0x42883a013b76734b59a802196a758b507195b4285616452021430, (packedPaletteRows 14 0x2a6011280692054412a204709068223410ae028ec4096011ac025404e940)), (0x49883b013670734582a6a213b665a78b019564285617452021430, (packedPaletteRows 16 0xbc804d20268813410b9805c482a2217102a8483c052a0244c10b6014a80a92412902))] [exclude, exclude, exclude, exclude, exclude, color 0x7b9308a647a275123207b1645b850a9a5b63856131652024310, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4829396a588a43673103a6235bb5682a61b5956011452021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75a4630829b194378b590765a8b64270883b75a49b11325046310, (packedPaletteRows 13 0xf8207c041520228043240b89014301a1084c4026014a90194044904)) [(0x29a04839b4a36017915657a8485a7452979235a46011326524310, (packedPaletteRows 19 0x16022e9001300b9403c80a2241110488811c302e108cc40b6015ac02d4816a02b4a05a482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x243945659b1b837279165876384607b6153946a012521084320, exclude, color 0x568940749874121a807658292647087356984a9311325056310, exclude, exclude, exclude, exclude, exclude, color 0x9a0754837680213515697b866209b826837957b411324524310, color 0x8b64198245230947308565643048579317684a5712921071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0829b7434a82648a7613506bb57385b076a37b585611426023410, (packedPaletteRows 17 0x13a0099804ca0264813202a8901c210a090504428214b04098054a0294904a44252088902)) [(0x0928514a47b2b48a8573ab50ba7370a5869537a25613412023410, (packedPaletteRows 14 0x2f01134809a204d041a8051280690134408e108d04268094a80ad2208902)), (0x0988374b439264ab7819a650a273a089b6b279835611426023410, (packedPaletteRows 10 0x1e220710428224304158046b0055012a48152088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4958235a872a18a30a7597962a9678673485256011463023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354450796b8208653874129647b8a698540a62987b13231021530, (packedPaletteRows 10 0x6820b40299402480861205048a8095320298214a80)) [(0xab92407567963ab519741256a07b430827483a974512135032960, (packedPaletteRows 18 0x2b0415808ac025d201a88174108a0134900a405312068244410a2024cc8086204304115010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x327ab719b3628157764b8964094aa8438649a45013126023170, color 0x91746762a5206359a54ab14b38546ba9359768b012321031520, exclude, color 0x2b9476a31847599a510896a65208a765769b256813231021430, exclude, exclude, exclude, color 0x924718920a39843b9801b72726a30679678b35641a8a1031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa786b38b42781ba4597a0247894961a352519b765605612012340, (packedPaletteRows 18 0x2b8015810ac0456008e600d28038901440ae12170840828441222089104236401b008d5006a02)) [(0x27139186b82085b71456b76a9393a87925ab7968a602316032510, (packedPaletteRows 15 0x26080b004720248905c44162041050b80a2320118808c10460122a0114808a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x18a97579538341a48209a866574a95324895756031712042310, exclude, color 0x27564734683489a859106726a51a65892537a5b001342921340, exclude, exclude, color 0x56ab387a42415673b4a92748087a2b963968b68102314012370, color 0x07a87943b68b3407ba8468a6153a10128736556254612012340, color 0x439226b9741b5a6b757a934a6915763517b287a004213513240, color 0x0a244569a36785379794a809848792527861365112563032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3647829178b092a864569143a24b6a97881964b75b07321031620, (packedPaletteRows 9 0x7a003c041e00ae2081044b80a5320298054a40)) [(0xa92755b617a17a0298b43624438067458b458a372801312436510, (packedPaletteRows 13 0x13c00ac1056022b00934109a0134a0162417042b8091300955012a02)), (0x7a3523619689104a548968328b7058467267a489ba01213923510, (packedPaletteRows 12 0x7d003e20130415480aa082cc016404710298244c110d8048a40))] [exclude, exclude, exclude, exclude, color 0x8a342519564018ba661a953a057468967843571208321935420, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5421a08b86724ab5398016a7ab163740b37854627613532028510, (packedPaletteRows 12 0x5c405d20128203280880a4b20258812c1076014aa0114812a02)) [(0x425a9b89a1608a427537608962570a365839541a1613421053420, (packedPaletteRows 16 0x4c401520228057300b8a05c441e209710298425b2021880ec10b6015aa02d4806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0279477b5851342aa3840968a96584074958a961361b3017520, color 0x467008381b3469b92054776815760859874168a213234925130, exclude, exclude, exclude, exclude, color 0x2430a86a573652546b7818797b018518a547395012324134a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b996673b68a3217a4240358589058467827ba494301213a2b610, (packedPaletteRows 15 0x3e082e821140299804ca01a240d102a8605414160915044964023041d804ca02)) [(0x62b3486a18515ab795920364583057468ba689254301312928a10, (packedPaletteRows 16 0x6c1036022a900728039015c40a6121508498284c052e024ec8076083b009d5008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x734548895b869b501a64b682a2b35923b69a556101624024310, exclude, exclude, exclude, exclude, color 0x103997862501b782490736a8056478438b5967b521312634510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379546765a410465794b0a69b3a82270184b23978b1152302a560, (packedPaletteRows 9 0x7c003c401e080b009740248810c142e0852c80)) [(0x035519772a42746056349a1683b6aa4218b82a944818723031760, (packedPaletteRows 12 0xc085e020300934103a012cc0261205048980a5b202d880ac10)), (0xb42536783a41086457580a35b9a9228017469a38941162302a650, (packedPaletteRows 12 0xbe005e402f080f820bc045e0112805128038900c141d900ec10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x69a4565964423778aa37016879127a592398530011423521460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a38653798429853a717406a426b4930898264355611625024310 (packedPaletteRows 15 0x5e011e901540279404c80ae208f0c018483c210a089701498095b201d8216c02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x23b0945a79a8a598145206710a8b69196835a56432165014320, exclude, color 0x247a0948ab0582ba7957b15797b54883b549156312123013420, color 0x9b74062358b6a7868a940ba905378184935ab56322654014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x62953879b04a6237354089a782b1a089bab74681b711623041620 (packedPaletteRows 10 0xa900941059202c808e2207102480a231015820ac02) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x623aa45206878b737a5b474b1845a0957463140011623531620, color 0x36874394015a97258a076825a8480a6575a3969122317014320, exclude, color 0xa65097654639956309478427785a01137485687211423021590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082ab435928970a67239752171b1a9850953184a564a483013420, (packedPaletteRows 9 0x524068901c442e209710228245b202d8216c02)) [(0x953a3164b81a5b74562807a4ba26758037283a6b0401214623510, (packedPaletteRows 17 0x13c009c404e102704138109c044e0127004b4805a0144901e4051140489044121a0286c80))] [exclude, exclude, color 0x897052b93a4845629a745b411b8a70a1725b867032315812340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x45860856a47106a79756327984a7b29a5809245ab312314012670 (packedPaletteRows 10 0x13040b41089011c440e120508438280c12060887012) [exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x284075a68296847ab10ba75537486b02b74a865312531012430, color 0x65180a3b3458792560a6952b9aa7180b79b619b123432021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214a70b34896193a7b738620a5b09568798624515632451012430, (packedPaletteRows 8 0xbc1016011e600924088883c409a0913012)) [(0x2b18a35498687a3027a9065191560839a35974685642124014320, (packedPaletteRows 8 0xba405d100e805530019013c482a2051048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1934489675a85317265a60b2b6a05746823a65b4ab01312824310 (packedPaletteRows 7 0x4d2026820540239404430220911042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2615908547ab912b3a087493a74897a05349758a4612423035120 (packedPaletteRows 8 0xbc1035101a820740219014c481e1811084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x788a693275692450aa3705a89146830a876675345412129016720,
    color 0x7428439a96331a705178925678654526a8a357915602941012340,
    color 0x08974082415a2746963579516355a9708359178a8612423a31420,
    color 0xa389654284532910a7a3689714547938a9183a645602126014320,
    color 0x70a32843425426897557169085a690a589a867130613421913420,
    color 0x9249763643a4827239176a833598a01595187462a801756051430,
    color 0xa657453560842933482076457366907a8923871a8a11214027950,
    color 0x5842736a5194a38a48659427875215708731962a9a02316016340,
    color 0x5940583a70286793a9a6485124597a43078236a96511628024310,
    color 0x83269789609471a958472053a4860745832754695a15312032610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1288] treecertify1060_1288 (by decide +kernel)

private def treecertify1060_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06334298479a1826a3b57a67827497a3804987655615125014320, (packedPaletteRows 22 0x320178204a403502064807202b8900c122d9016c40b6044ac02d5016a40b4a04a482d2112904b4605a212d0916844)) [(0x0731429a8749b8a732658960a29414a0357385695615128014320, (packedPaletteRows 22 0x2f08174407a043d00ae4807202b8a05c30221217050b8245c112e0849014b64013022d6016a8094905a42252094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x543142a328506ab877b9645971b2014786a53a8310526761320, exclude, exclude, color 0x8315b37a56867805126b47ab47a30a8b2656470120431249830, color 0x4276a891b57053ba8a375469682702478934272310621461350, color 0x8372306691b9457b275305624a4a830bb895356112645041320, exclude, exclude, exclude, exclude, color 0x7129684a70356a2952a57246588074b648b395631b381014320, color 0x21837396880b132b5a0a66a4299405a8a96855641532b014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a7210344b3534679a6a87688295bb721184a65b5602536012430, (packedPaletteRows 21 0x13a009c404e082700514081a011480822817104784824210e090301276403b021d804aa80850152480d210a842)) [(0x8612903445b7347896ba878a1235b9721a7416595602536012430, (packedPaletteRows 18 0x2380178208c044600aa804520208a05c482a20470c048425b202d600aa80b50152482d2056848)), (0x1b5a703448323486977b889a6215b97612a7b6515602438012430, (packedPaletteRows 18 0x74003820ba4035022a601528008a01c1222024ac8096044b00a54052940b4901a42292048842))] [exclude, exclude, color 0x28a79146493075bb7a9b2ab1763579632b94756103412023410, exclude, exclude, exclude, exclude, exclude, color 0x4926b5a2857078a796865a71293796136894a56103a25013420, exclude, exclude, exclude, exclude, color 0x2631047a5b994878961367893ab96547a651956302752012430, exclude, reject 0, color 0x0b748329263b396479a87808917ba098487ba65116432012430, color 0x3827b4096ab247a35a9727697321b91546ab856015635012430, exclude, color 0x728a2394963847125ba721b6a95076431568a65015463013420, exclude, exclude, exclude, exclude, exclude, color 0x5399a3784530872517b947a28ba8932748a9b60110254124350, exclude, exclude, exclude, color 0x03878a442a9350679697a56938a957241a79665112452012430, exclude, exclude, exclude, exclude, color 0x394b0a572a31946a8b19865b2a968b841a95656203421013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072892356a3434698b741890a58679407a249286561a631012430, (packedPaletteRows 14 0x2f040f402b89014420e0904c8026045ac029500e92034845a412d1216884)) [(0x01a7b34968942b60ab9783b5a28b9975380435895616421013420, (packedPaletteRows 15 0x15100e600f28079203c808a280710828603421159004c088540124215208e884)), (0x0941b27468233b704ba98279a37b6796b804698b5613162012430, (packedPaletteRows 14 0x269013408a8841440aa090ac8056042ac015500a92054842a4115120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x4126530a8762a4597922a389836238a5a584656017417013420, exclude, color 0x2144770b382985466983bb53299a34788b35656019521013420, exclude, color 0x073152476984b685a7b906289aba04788a43798316123013420, exclude, exclude, color 0x01298756984b4a0334b25a983b95a580a5b2856413912012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x815a704363784317b7a9395821689b62192b45675602865012430, (packedPaletteRows 16 0x8c012510068055300a940549026405710448605c052d8056b00250122482d2112890)) [(0x37997628842aa125648b0537ba379137821539865604615013240, (packedPaletteRows 20 0xbc0445202a88174087a0134c0265015140688454142e0915042964053022d8048a807501124829210a890)), (0xa29b36279438489528ba056738a961378715a8b35604615013240, (packedPaletteRows 18 0x2b10158107c0115009a601728049203440a6121308448243b02058044b004540124809204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x021437b5b418570a8a2713a85b983076a842b65143752023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024b6734678a358941865a12465a5890692731688910392127340, (packedPaletteRows 20 0xd004d009e6017280b9205c809e210f10438602c242a088b012b6405b009d5016920b4825a409d120a884)) [(0x58b06123389a9a8657a929b4465a781066429731b010452142350, (packedPaletteRows 18 0x1780078803a404502228043120a88214240e1093044a80a5b008d600ca804501524821120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x27b15609849b5743a378646539856b978632156012142018340, exclude, exclude, exclude, color 0x3ba0467152365839a7852874658b17048754b70210362142360, exclude, exclude, exclude, color 0x675938482379a63a7a05846557a43919a532724012162015360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x273b63096857b485918a5465507394a45183b79012162412360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298b7435846961872a96357ab950187461534a975602513013420, (packedPaletteRows 20 0x2d0016080b010f408b9805ca01a4817202489004410e120d04868212320218110c02b4905a412d2056884)) [(0x2ba57a366873342059627b8b249057468146ab734915341018620, (packedPaletteRows 16 0x2c4006012e88114081a012c80aa2813120888454410e090101486405302215006908)), (0x172309b5b9672861a87445645290564785698741a830321435720, (packedPaletteRows 24 0x1e000e2007041748099805ca00e4051120988214302e121708408221320298114c02a5804aa0294054920a4845241292052884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072174385b69a3467265a5803459b805b6ba9724b911432021630, (packedPaletteRows 18 0x26880f4086a012ca00640530c0a8484c1422089501486204302218050b00a5205a80a92816902)) [(0x073944973bab8253987b2a5065a87a04b128b5a75611532021430, (packedPaletteRows 15 0x5e101e900d408190124481a2115104488134120d8110a4045014a48252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x796b83a5b797468a94083345b807562b196a565112412042730, exclude, color 0x0a4368583b920ab732a533567b7b80128645b56411582021430, exclude, color 0x934b32a5b257a98a54086759b356071689245a7011234641230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51429638873a0367437972486a99a568bb28a1560610241521340, (packedPaletteRows 25 0xb8205c045e00aa8817402b9013448122117102a8604c212a0a17042780a3c04ad8816c08b5800290254056940b4905a420d2086902)) [(0x3a47997647b802135b5169129b62a597858634b70610324524310, (packedPaletteRows 20 0xbc105520228803408aa0144902228131209881443022090d01458094300814810a0274903a42292090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8132a5659bb07843a489242875b89a79b31a806310251421350, exclude, exclude, exclude, exclude, exclude, color 0x741b59650367b49688a348a9201687687a253a5120345231640, color 0x5a87374b3420ba897952ab97b0a987127a59b06410321521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0827419549b24a0b5a97a5a317b3ab5706b734925613612023410 (packedPaletteRows 19 0x47002290114408a0445009e500d20268811c211a085301468095b00a16010a0284904242212090902) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b3790a6590246287a279157893a5075964a356311452023410, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x02372853499a40849697515872a580a758362564117a3023410, color 0x78443a79760598a8660535972904a7326594856112318032410, color 0x38429b4b9a05865705962b8a9a06b8a86b94256113263023410, color 0x4921539856b2b967036687ba2a8b75378b45a56011483023410, exclude, color 0x037a8496a8b619a9b7878932a209732387b9656411426023410, exclude, color 0x073288469675a493950159726a0947275938656411283023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01932a9648b8547039a428ab73a5647b5a0b5a275613251021430, (packedPaletteRows 16 0x1a403d022e804d280892044501e210d0906842441222089104296404b10258108a80)) [(0x019874964a3352a08ba7281793856726590a52465613451021430, (packedPaletteRows 13 0x178206a4024c01a5011202b8903c212a0252c80b6205b02115016a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4b8675731450234639716b88256758b7268959a013421021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x086735149331057a985a9a937892a8704596756214124024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483293761ba0b96a5a5bb2971756398257a21546560163b021430, (packedPaletteRows 14 0x138009a004c4026082288114087a0104142e0246c8076045300a14810a02)) [(0xab9475b32599143a685606476ba981758231a8b57402312012360, (packedPaletteRows 15 0x5620230415810ba4035021260092025884041426089304286404b00a1500ea02))] [exclude, exclude, exclude, exclude, exclude, color 0x3a754bb1935a979b70756697ab264816b953484201321021370, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4512a639410268458a78996a878a1573859a265103243023140, color 0x94875913241638b46065762589364857963a48b201721075320, exclude, color 0x0738895284940b4a79b7517b38a910219ab7865342512012430, color 0x5626377b91a54829b84204876ba4677354826ba101832097510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58a109a3918b82375274a2b945a74ba0863b98410610352421350, (packedPaletteRows 15 0x5e1022810d402b9203480a6241310468813c212e090d042780a3404a59014c02)) [(0x315a753b4816028939278b7446509867128764a97610352421350, (packedPaletteRows 13 0x15a003c015d20068055300a94034502e181708468281404959000a40))] [color 0x3b489065911709ba59aa0b22860874567a64846213243723910, exclude, color 0x0a35678514860a3989547749ba4950289453646212613032a10, exclude, color 0xa569b31578809396a28464650486a13b1a64970210352421350, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65a09b537189367941b4746507a94634167a98a210352421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a21498856a285704b7a91637593967a04793a625613452023410, (packedPaletteRows 14 0x22901540899800ca012205109038425b20218816c08b6015aa02d4816a02)) [(0x2913889a73405ba72b69517a85940a8371475b8a5634521014320, (packedPaletteRows 13 0x5c002c044d2026804720208a03424020a0d01468095b1029810ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x072468a5898574929108315a3a07984793a25561134a2023410, exclude, exclude, exclude, exclude, color 0x4b7584938a7801a507912756089b5a3a59748b9213423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x186306528964187b48735aa7b4905746859a7b349b20321435620, (packedPaletteRows 16 0x1c400e080702158081c01152022810b402689054421a204104476043300a95012a02)) [(0x1a86b592a984705b97341973248058467965a1388720321431520, (packedPaletteRows 11 0xf00030095440aa042cc01a500b12048213300ad5016a02))] [exclude, exclude, exclude, exclude, color 0x60a48736275419348739a846b295107328a9557106423928160, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x753425a3b95604b9794b1263a97410674588b6a4ba10172612530, (packedPaletteRows 9 0x154085a011ca00a204d04888214320218806c08)) [(0x25b68457963309b6aa5b13244a891067458b2a759810172412630, (packedPaletteRows 13 0x59007c402d200e880b40889801c5022241110238245c04ad900ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x12a8073285563764598607912a079a15a568256434316012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0649385a234290687b19b575b2a4a69b0b38a946561a123013420, (packedPaletteRows 10 0x2f00454406a045c809e210910478240c0489900ac08)) [(0x043ba738279286598b19a7316596a430575a89135642167013420, (packedPaletteRows 16 0xc800604129009402a9805ca02e4055140a890544222120d08428245b202d810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x658289337102a7492b74654b159074582a5b7639ba10386426310, (packedPaletteRows 10 0x1b801540229010c5022211110218285404a18110c02)) [(0x687754635206a744a3927319a85039681b842195a510284321670, (packedPaletteRows 16 0x6c103600a29003408ba012cc02e404b12058825c40a61205048b8215c04ad880ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x82656037379479a2a6894685a7456015a372940011342521380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x879b0453710486a974318762b53a49b502b547965632651012430, (packedPaletteRows 15 0x47002304118088c02460086880f408b9201480aa2083042a80a4b20258114c02)) [(0x0a3632675958a0348b7a8181ba75984b0126b745b742132012430, (packedPaletteRows 15 0x552026881540269200c80a6280710858824c30260a1304898213c05158806c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2768a931652309a2894853944a856076458b54768510271471230 (packedPaletteRows 11 0x1d101e8117202a89054412a20470c018481c122e0857012) [exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x07983aa4467359986518064572270586361a7a5124321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9b738541875608a125a94263a690674583758a492410312637510 (packedPaletteRows 9 0x13a009c404e012e9017440ba01444822210d042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9537286638910474a5a159847930574687698354b020321418620 (packedPaletteRows 10 0x2704138046a402d020a2115090a8280c10aa028f012) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x590347935b65a34a8b14678b6a22057987a2b1856910321721340 (packedPaletteRows 13 0xb8205c0416012e88114089a0124c002480912048845c302e0a17044) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa796327439a2058676985489852a10896a1654377a10324154320,
    color 0x1394528a8734a873987a265079a65761831259676504512012340,
    color 0x4758743358793206aa69829165409a1752a591876010342125340,
    color 0x35286a793a4174592a94768215a41850374693855602716013420,
    color 0x877826462955360a4545a99a318a0917639267180410432132750,
    color 0xa6426371729852478a59a68a749350874215a9389401931051260,
    color 0xa894735570526a36a9294137984501687427a6988610432127530,
    color 0x2a73aa18587569356465943965a42760814796239801321021750,
    color 0x6590532787149268a40798298a5a8740513978a65643123013420,
    color 0x94375a8162357946a815704986a7205865193a688604321a21340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1296] treecertify1060_1296 (by decide +kernel)

private def treecertify1060_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x796832543825126949a08645ab4975086476b973b410321718320, (packedPaletteRows 19 0x3e201f04158089a085502224045108a8245320198106b00a540529015240a908a4605221090914844)) [(0x61854b737328357a9b8075468954240269824968a210321614370, (packedPaletteRows 18 0x1b040d808b9802ca0164053120b8885c422e209710238214b0229600e9207484524115180a844)), (0x4b96553a1a53724687b076459ba7820973832b4aa611621029350, (packedPaletteRows 22 0x1380098204c0426012e90174103a013c901a404b12008882c42020a0f042864042c021500692004825221090900844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b210273736934824a976458b9a194a6a36b998010127417320, exclude, color 0x812706b82359536a470654757a4b6a783762aba410321418350, exclude, exclude, color 0x58264789b58407937b076452914b3028a435896113625021370, color 0x09a24318359b567569750693ba47083681b6978124231021450, color 0x816539a4b2a28b960854664ab54026972493aa5310321b14380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17a270383b24b89689b9ba82a26974675648b7135604163013420, (packedPaletteRows 19 0xe800701074807a0814c0261215048b8224c0495900ac0856012ac015500aa0254901242152050848)) [(0x4982b6a9a738016279281365b3a7938971273b895604b41013240, (packedPaletteRows 21 0x98804c0454a01a240d10868823440aa1815090a8425c1215900ac0826012ac0155016a4055012a4815210a902)), (0x263a7498985b0154b57193763a7598b6774196855602421013420, (packedPaletteRows 18 0xb10178202c043502126015280a9205480a61086c80a6041b00ad5008a0294905242290916842))] [exclude, exclude, color 0x2437967485b5698a12867359b8b194a47892b06100652123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x0a74832626ba3977a99208b893a6b7484978a65114632012430, exclude, exclude, color 0x2a9133044862487b698699a37178398719b6365012476013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89317a5342802a6758a5ba167846756b8437156204163013420, exclude, exclude, exclude, exclude, exclude, color 0x8ba69285763415265a3748924873754697386b3100321417520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0928b3496a84257b8515309aa352979a3084b3875616421013420, (packedPaletteRows 18 0x1f0083410aa044d009a5011240b8903c410a180d090684213201d810eb00a5403a481d210a890)) [(0x08a943b8629b2a4b591935a0a35287803964b5a85616421013420, (packedPaletteRows 22 0x1f00914801a081cc01a501320278821c409e108f044780a13201d820ec0845803aa01d240e91074845a411d1210884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x53760b841395748b9068325a1592186b4687979210413263450, color 0x23714a067892a4894329a95a284a8b96b69385601b1b3013420, exclude, exclude, exclude, exclude, exclude, color 0x038947a6b27428a988210353b71a39077a3b956216468013420, color 0x52b142638650726a70379798a6a6048545836b7814123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x129a54077382b856a238469087b590967941b8755623514014230, (packedPaletteRows 15 0xe021e9005402a98054a02a4813202b8605c141d8106a80b50152482d2216890)) [(0x4738738b1a85963296024965a1657ba4865b34875601512024310, (packedPaletteRows 21 0x9a004c043d202a8113240389004440e20930c0b8424c12260857014a64013042d804eb0075404248212114890))] [exclude, color 0x415870498a3ab62a53297587b8626814b625a56103765024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x92451438b670636890578a6b577056b79365485121324024310, exclude, color 0x2974a48a14356936503875a78a928a699578465103125024130, exclude, color 0x279b054314a9158a3672a98456a9b04867b2106130152827350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3219043283778ba197ba95b7828a959a8573165405b24014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85276173357b2a9b960b89164659086b7a348b726a10352128350, (packedPaletteRows 18 0x2310154021890244206208310238605404ad8208c02458022a019404892044882241111208884)) [(0x724563a88379a75b5290516246508719a12839476910342148350, (packedPaletteRows 20 0x7c101520268215240b8905430221215042b6405b042d804cb00b5403280a92416910b4825240ad1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2175630885a974987a54646564a79873846a2a9012312016350, color 0x7240583aa875399b2a0572846589ab3278149b9110342147350, exclude, exclude, exclude, exclude, exclude, color 0x254173a7985384a6b87264658b7a056539871ba012142015340, exclude, color 0x69453967284073a748a305427850a6873a7694b112123015620, exclude, color 0x02541977a7a9534829a15465963b406a49237ab310762162350, color 0x250a41679375ab69387a046578a294873294669012153438250, exclude, color 0x35806241b469725490673a85a7154b4865731ba210823186420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x794b8837a2851a346a5a492a598056478317956b6902321015320, (packedPaletteRows 21 0x17a007c403e081f0117300b9405c900e405112008824440aa1096c8046040b008d6010a02b4905a422d2096884)) [(0x49a35b3772581a6a18689427465084a35891457a5602721014320, (packedPaletteRows 24 0xbc804d201a8213408b9801ca00e4055120b8885c42022097102784844109a028d012b64053022d8056a8095011a480d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x49580713a854a653796631a709635a28a94655b120412623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x239635a87a572b4170b866a543506487b826aa8140231715230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x459a53046892835ba692a840876a4076573285961611312027340, (packedPaletteRows 20 0x4e00260816810f402694054901e405712098884c051e0256c1076045b00ad6016a40b5015a442d2116902)) [(0x4628953aa7b30487ab268049b8475067595b38271711312026340, (packedPaletteRows 16 0x4c8026082f010d4806a04350096600b12098811c302a121704856014ac0154056920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x462753a9a830978972a9865a87926717826a456011534024130, color 0x084792b278183ba713a9046b29670b93b46785641a32a034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38a5147ba4076826508628a16590a77268a4b69513432021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a21798339a895b75bb8a064b5a4a0527235b4795611329024310, (packedPaletteRows 18 0x1a811540289203c481a21070c048423412220891042480a13021d6016a0284904242212090902)) [(0x3ab8927394b7842b490765528ab6047381537864461152105a320, (packedPaletteRows 19 0x57000f0413480aa085500a2501712008884c301a1081050782413022d8052a4055013a481d2100904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x489210494853b17b50586a2368367b098b69465172135034120, color 0x315b7986a546385a407657485a0478a8b612482210321471350, exclude, exclude, exclude, color 0x3a2908b9472735b5987501487a70489ba538956411325024310, exclude, exclude, color 0x57a9439bb074ab306752649143069898531a417612125056320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524933b8a8746b758071627934818735962a59730610642123540, (packedPaletteRows 15 0x2f00265013240688154242a109101296045300a96014920a4885242292096902)) [(0x4783ab348595762aa0917295378198a6327a894b0610452123450, (packedPaletteRows 15 0x5e400a805730039401c809a2417108b88244242a0a1304886085b02152106902)), (0x5a38a3747894564b90b86ab2697291a871827a930610523123540, (packedPaletteRows 14 0x1720178085c013d202682154086890241412090504418095b042d404e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5876934b457b48b0374246891a692832b756106910523123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384970478611265ab5459730b92682084766789b5613125024130, (packedPaletteRows 16 0x3d001e080f0111410ba044cc0265015120b8845c12120254c8056082302295014a40)) [(0x02bba87a463126763535409b9756a79a5064759a5613124024130, (packedPaletteRows 18 0x2a90054082a0144c02e5003240b901444822221110888820c301e0290c8086084302215010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b85a7789a0236235b9864a94a8b4b976a594825601612024310, (packedPaletteRows 15 0xe200701074803a013480aa241711098843c30020a1701246043b0095500aa40)) [(0xab9433a25a6648398b0248798169a1b757b852165605312012340, (packedPaletteRows 18 0x2b04158107c0115202e82174087a0124c012500f202388104141a0892c8026080b02258046a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x497179328685ba5835b4019b675761a6452196520327a014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75298833574246ab69094718465104896a3876126a10352127350, (packedPaletteRows 15 0x5e081f009540299404c80a2241510238605404ad9012c10b6015aa02d4816a02)) [(0x719a24694a50b91635208ab58b2b503a93a5b9645613214024310, (packedPaletteRows 17 0xfc007d003e201f080f8207c083e011f0047202b88244120a0248c80860842a0214804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x21963776493048a4978a64655a43918531a7298012752051360, exclude, exclude, color 0x7a488b19740a635029ab548b9503843ab54985621321a024310, exclude, color 0x52083b7a84b1ba8768a904659376a5a24357117013142542380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89b604b56371328b163597a745905746879658412420241815630, (packedPaletteRows 13 0x118208c0455021e8055108a824040529900ec08a60152a00d4812a02)) [(0x7a6599b327613086b4415924ba7057468b19a6478a02321415320, (packedPaletteRows 17 0xfa007c1055202a820b30039402c80a6241310898825c10ae024cc0886014aa00d4810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x89ab39a9b83664a10574536b5074862165849b6025132412830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36489b628757129a05a7464a8959046a8172a5895623531014230, (packedPaletteRows 22 0xf10078086a040d00a2600f24008885c422e2097102284204141e090f04418095b202d8216c0846015aa02d480ea02)) [(0x36729a44825017ab1580797a465807924941b56a5623531014230, (packedPaletteRows 16 0x3c401e021a900d4109a0154c00a4051104988144112d9016c10a6043b00a15016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x463507788a647529460b85693085172914538ab112432035160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b556872694106349a9a608482159049581a8b753b12723015720, (packedPaletteRows 12 0x7c405d202e8217408aa0124481a210d10468815410a60246c10)) [(0x0a9538696b42473879426058b38461b780962b977a11432025130, (packedPaletteRows 10 0x2a9015410aa04550096601328018425c12120246c08))] [exclude, exclude, color 0x05295ab846b574b87a63113b8a382a90a842b69213156018250, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x230146961458b398947564b78958a7107853b67012623534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a965423861587901b74a3b486a907b8b86a2755623235014230, (packedPaletteRows 18 0x302098044c013d02265013202689034441a2097102a842041406090304418215320058214c08)) [(0x03a6794829ab5a5894536018ba6210487471259a5632615014230, (packedPaletteRows 18 0xe90074084a0134c022500d20278903c422e1811090b8280c122e0897042980a230421810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8ab60543980537954719182619768074638b956223564014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73850472b106a8a963a54bb24854b6570a6541379512123034120, (packedPaletteRows 11 0x3f001f040f8086a085480ae21151026848430425810cc02)) [(0x9b345793615848b4089657245b66087247286a93a610123723150, (packedPaletteRows 14 0x2704138089c025d202e8205408ba012cc012404b12018215304118104c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7180b945a3158265a974628b96745976b62487955030312624310 (packedPaletteRows 18 0x1f04158101a405504068113280b8905444222117102386054140e0855014a8094304298104c02) [exclude, exclude, exclude, color 0x9681493672a74047385754915083492834596b3120216568210, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x489a837b3b2a21402a9617ab2460845797b84b5160381416320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3659a2795a6243b87610947aba7960854764a3957610321415320 (packedPaletteRows 10 0xf1017808ba0444482e211510428604c21060a05048) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3744089a7201b55b69a87a7b58267490859ab65123a31014230, color 0x2833849b07931659506716ab7574086b57984b0412321614320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b79275387a8012456a3605b69a048b579a843715624123013420 (packedPaletteRows 10 0xe90154109a0144902a221105068244c10aa0293012) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4698a0425ba7126b39079a1a52989530437a165b5623156014320 (packedPaletteRows 13 0x9880bc10260213004f2403901544822208f0c088423c121e0891014) [reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x7688473502942b9517645b37310684a981b329a105732421850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x46088753659747a6137456a58b226378092a4138b010421321950 (packedPaletteRows 8 0x4c0435021a805320288905442262055048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3880275526749386a905a6417621a938a6776453a410524137920,
    color 0xa532637893a14957a4917a404768a926828915735602165013240,
    color 0x273073846a784695a965928164509617a92851a7a810342152340,
    color 0x476495a3652028a7a86074a387550647828174958913231016230,
    color 0x94804635a676753503584a2579172a18939a6127a810324124650,
    color 0x977143a248695a9738a6918659a5287601a625746502154014230,
    color 0x28396577657849a470493182639061528a4958364310324126570,
    color 0x42563631831479a5a79852148798594062879a547906312028310,
    color 0x97a05438a36157a8816790594380842a5145867a6522136014230,
    color 0x0a9376984325126545987678419a74580842367a5010312624310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1344 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 1344] treecertify1060_1344 (by decide +kernel)

private def treecertify1060_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7941b23b7453a68347ba602865a27913a978a6595601145012340, (packedPaletteRows 15 0x4f001f040d4409a0814c0224041110288214409a090ac80460442a00d2412908)) [(0x725801349a9166038596a065475a869407839574b821321721360, (packedPaletteRows 17 0xf8207c0455200a810540289404480aa1815090a84223402d9014c08b5805aa02d2416908)), (0x895a9462332a52410774a07546178955798b37896a31124018320, (packedPaletteRows 17 0x11a008c404d042e8055240a90124408a0917042080a33402d9016c0865805aa019240c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93a43207884251647a76539619a379681675856052412012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78aa66b9435711593a547065479b1230648b23a84921125026370, (packedPaletteRows 14 0x23800fa008a801d2022811720268843440820a17042858042a0212400904)) [(0x02539a436137a59806768b41974658a94309847a6712152024350, (packedPaletteRows 21 0x11804aa8015102e8203280390154482a221510858605c24221097050880a5b40159016b00b54042482d2096884)), (0x074123854a73949a06b599b7258a229b470627ab5631135012430, (packedPaletteRows 15 0x56202f040f4086a010c901a404d102a8485421120850d0085805aa0212410904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b543692726a5314b9a55604717b437834ba5ab021126016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b31534927462968739ba570b4675b185064276aa621134015230, (packedPaletteRows 11 0x5d102e804710888822c24220290d0036044290112410908)) [(0x09324b9483a718b50487aa23577582347a067a5956215b1012430, (packedPaletteRows 16 0xbc804d200688134109a0435008e5005202b8845c411a204d042b6204ac0252412908)), (0x473a920536871a28699583a450b86930759892a75621164014230, (packedPaletteRows 16 0x4e005e021e820f408a9400c900a241710838480c122da016c40b5805a902d2816920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x023643849a659180317595a86b592ab08a26556421831012430, exclude, color 0x4132530615a664873b8459497852a896697a18a012234025130, exclude, color 0x025648a19458974975537603186570a847836a6132612023410, exclude, exclude, exclude, color 0x4295684995310627873bb49a786305b787b2565321184014230, exclude, color 0x52148347865756a9a678ab369758a9101a38436042312012450, exclude, exclude, exclude, color 0x459a3873810237598a340a6a769806a78a74965221154014230, exclude, exclude, exclude, exclude, exclude, color 0x217843b6a35b427679a758616a78861b9358a59030510210372, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02617753a9ab543634949860835ba680793a761bb912152027150, (packedPaletteRows 12 0x2a20450226500911078842424220909014660452c0112416908)) [(0x036284516b8765489437a04b53b72a7b60887ba31912251027650, (packedPaletteRows 13 0x158044a801d200e821312048842441122055084a8223410ad8116904)), (0x0a618752328ab54694b64130537a94706393b68a8912152042b50, (packedPaletteRows 14 0x2b80154103a013cc02e480320278a03c481e220f102b8221b022d2414908))] [exclude, exclude, exclude, exclude, exclude, color 0x641729b250685a3787139981a43b647059b4374012842382610, exclude, exclude, exclude, exclude, color 0x536286013b8a57a14bb7443a828743baa7b5479012261028560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x798631598b17420a76b530764556b48253832b89a901621421370, (packedPaletteRows 16 0x4c203e081f01134809a084d020e805128069015c48120889042a64053020d5014a40)) [(0xa4b97826b89330149214b06745698a726a873b465231721018390, (packedPaletteRows 17 0x15c00ad0056202b040d8084a0444c0022211102b8605c242e108101456405b1015810aa80)), (0xa9485654387a43170217a067455b28a756828639b621321018340, (packedPaletteRows 13 0x13c009a804d20268213408394034481a2109048080a2302255006a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324950637982481675165698b0b7a804692a579357213410123b0, (packedPaletteRows 14 0xf10174082a015480aa20490c078483c2112090904246405b10295010a40)) [(0x4a3593b82896102b65765840b998a079386b6a436521124014320, (packedPaletteRows 11 0x5700131015500aa4055040e600324059011c48060916a40)), (0x0875394634ab451937165b689079a290687ab8766821341012340, (packedPaletteRows 14 0x22901140859402c80a62417110988114212e0a09048280a5320158816a80))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x01447596a3798b3017688a4b99259a47385b765212318024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a54672873132905b730584678a0a8784a57ab421126014320, exclude, exclude, color 0x6172835796434713b8ab4389a2846b90b867a5a012213026710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3429a3548a603718697569bb6a07b35a5ba4665912214024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79825641b637a926015068471a5983072b54b8358321134054260, (packedPaletteRows 20 0x7e005e201f0113480aa204d04268057280a9201480aa280d108a8605c242a0a07044a8214320298112a40)) [(0x7a325641968718960b50694739785b07a354583a8a21134054260, (packedPaletteRows 15 0x5e012aa015410aa0414a00a480520268845c4106181308418245c050d9016c08))] [exclude, color 0x04691ba79652b8aa5736084569270548b859338321341041260, exclude, color 0x0b753546739980a5a98b62467b1865704769586123413013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b759566a17852a092a98b67b641917530a3b38132812027560, exclude, exclude, color 0x4201665a5b9739a1654758753b387206632a8b9021134784250, exclude, exclude, exclude, exclude, color 0x4b794a59890825b50ab47365712306a982a9378121134034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3ab4784379261093ba906745289a464057897ab85021321816320, (packedPaletteRows 10 0x1b00954801a20550412405112068825b2015810ca80)) [(0xb2a38a747596149849b0654784b6a50326868b939721127015340, (packedPaletteRows 17 0x7a00bc405e010a8105402a9801ca0064815120088844422a209510208280c120d900aa80)), (0x968345098725710315405746a698440a6982483aba21321718350, (packedPaletteRows 13 0x7a009c404e081aa0154086a012c421e090f04478215b202d8116a80))] [exclude, exclude, exclude, color 0x243a587467281b6339b8254b456783b57635856001172012340, exclude, exclude, exclude, exclude, color 0x53991a0748b42072650195668b190657764bab7132432521430, color 0x263a532b6b3148a49874b87952046938b86a598501521016320, color 0x45197395634a289b2ba84a268b081965b816565103263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a6803b982a4823b2a06547765912b6508ab2495451934016230, (packedPaletteRows 15 0x4e200f01094407a0444c01a500d20288903c42222053090a8213b401d9014c08)) [(0x08546a32ab971782b279603b37a4529b507728965631156014230, (packedPaletteRows 14 0x2380114808a084502125009202689054302a121508498280c1215a008c80)), (0x519b67243685840294806547287a540b718a57397a31329016320, (packedPaletteRows 16 0x5c101602170083408aa0134c02e5015202989034421a208d10288211340259016c08))] [exclude, exclude, exclude, color 0x1257803947a664a5a9b863738751478996a4856032152012430, exclude, color 0x357b843a28954067b606547651b3a73848625a61212340182b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x480b681a96793021a79075465394a350748259781a21231435260, (packedPaletteRows 15 0x36401304114808a0434c01e48172026890344226121308478245b402d8816c08)) [(0x0b741586a4365a28847764b063ab798064a538ab2921231031870, (packedPaletteRows 9 0x17c001a802480a6208f09098421c11260294c08)), (0xa9642015b51b39485780764583b9a39760864ba27821231036250, (packedPaletteRows 12 0xae002e082b00934809a08450226804d20218605c242e108cc08))] [exclude, exclude, exclude, exclude, color 0x0b6231958754709987618b3748b25764805644a132241026530, exclude, exclude, color 0x7581623b270b89589a206b5a8106547896a72ab331152016730, exclude, exclude, exclude, color 0x426bb73399738067a504a816389b8067ab564a9112192042730, exclude, exclude, color 0x567961bb4203a451455674397b3897147a439a9012236026150, exclude, color 0x52193656b78b519a85791a87937083a6438b936042432012450, exclude, exclude, exclude, exclude, exclude, exclude, color 0x869370463302874907546a5487506948256b949121231815230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6725239786184a93a9506745435863a6508b98a28541137017240, (packedPaletteRows 16 0x6c103d00a6500324059011448022205104b8814c24261083048b82113202d8816c08)) [(0x347808682a9031ab256a974619ab7b49720769485621136014230, (packedPaletteRows 8 0x3c401e022f008940879014c302a0294c08))] [exclude, exclude, exclude, exclude, exclude, color 0x8947a257a9251066a70654713784042828a3945361135018260, exclude, color 0x3a798978434513945b35b1987ab04a872b4a756021185012430, exclude, exclude, exclude, exclude, exclude, color 0x023bba89336480549758ab92ab8731209758a65141526021340, exclude, exclude, color 0x87644a52143973ba0584627a65ba230768572521311280b8340, exclude, exclude, exclude, exclude, exclude, color 0x07823638919276aab9b7092a7b7a0439396a856441621014320, exclude, color 0x233574796024387a7b85a498b7a596806983508101241521340, color 0x84476351926586b456740957b43762b82b793a2031921817340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a952847498217360a64506ab573b809642b54695621b31012430, (packedPaletteRows 7 0x1e20068815402b9011440a20891014)) [(0x8363157ab71840a9867ab08645947240537ab7325b21621021380, (packedPaletteRows 12 0x6d0046080e9009440b94024901a4053108b8605c242e1089042)), (0x3a852749b95a186b0394509b8573a40829a682a45621b31012430, (packedPaletteRows 7 0x5e2006880d2022888344092108f048))] [exclude, exclude, exclude, exclude, color 0x289560ab476341852187938b29398576a549656031421013420, exclude, exclude, exclude, exclude, color 0x953837a6715764903a580864585a082726798ba121326021350, exclude, exclude, color 0x74a1873341920984550a9878a6690a139875a56132245023140, color 0x3485724249a8a73b9a7b981935108b4aa81b956012732012430, exclude, exclude, exclude, color 0x4a939286a103b2535a04b98b86870b9a9b64a56721124014320, exclude, color 0x0b834a2652741960a8968979b8279850a895b56132451012430, exclude, exclude, color 0x384b775b616793868958640a849013272534b47021425125380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a582a6b76918024976b5a72a8b97b946037b455641521013420, (packedPaletteRows 11 0x46402682054083a0154900e4051120888844410e20570c0)) [(0x098237b4a43b46a26b226580b52877a065b1596b5613413013420, (packedPaletteRows 12 0x8d004d402690134109a0454a0224811202a8483c2112084f014)), (0x615a7b293586470297607546b468a203758853a9a231421018360, (packedPaletteRows 9 0x13820ba04249022404914078843c40ae0909042))] [exclude, exclude, color 0x8163709a24a7b48b5235896476ba96b7a723956021841013240, exclude, color 0x4183905627a4a4965a67bb892539857aa793856021421013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2156268737b0239408546ab9858039175687947931526018320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0548256a67b675349418973073b9a370a94a39b81921862082560, (packedPaletteRows 10 0x2f080b40249805c9012404511028815c302e0a17044)) [(0x0728165357854609947b9843a329b374820639a74912b51021650, (packedPaletteRows 11 0x560222880f4107a043500862203102b8481c21220911042)), (0x0a5836212765b40394884ab7b364817b4a0483717912562052160, (packedPaletteRows 11 0x5e020ea015408aa012c808e240711038823430221211014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x825498678905736b6a470b15640749b834b786b112392052310, exclude, exclude, color 0x3a976534619435ba238757849a1a457081a26b9024612012630, exclude, exclude, color 0x0882594160b7554865a34437699704aba46b8b9721192a12850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a1987ba6363480256a07645251b940971835b4a9b21326017320, (packedPaletteRows 12 0x7c0426012e9015410aa042c48222107102b8605c242e108d042)) [(0x947aab87b3631902153086452b97a308947b76985621621017320, (packedPaletteRows 12 0x8c404e08128109402894054482a2215104a88134301a0917042)), (0x538a13681ba6b4834ba08645b2a59234507746929401621521380, (packedPaletteRows 9 0xb8203a013c80ae210f102a86054142a088f042))] [color 0x9867a3369a1348024b976452467aa4797a986b8021321017320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa173b3256698a4860874567294548706879a3b5201321417320, exclude, exclude, exclude, color 0x937a6792041a3749086451a6296302b752a37b2451125016340, exclude, exclude, exclude, color 0x38a19b813043a9640854625a8b6405874b5a9ab521321061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b386204a97244a7193396a86b749b883b5a8b766502172012340, (packedPaletteRows 12 0xbe000e0216a00b4805a042d0096600b28059012c4816210b102)) [(0xba058931415ba2453076a77546792ba2a3843b898701421921350, (packedPaletteRows 7 0x1e402f080d8203a011c901a2405042)), (0x274364a97b739105b68a93256998b2438a75a8b36501641012340, (packedPaletteRows 8 0x2d0016202301034407a043d009640510c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x029578a3136188437aa199765073a5645079a5646412642025130,
    color 0x54238169463899170574a075469a68403788357aa721521028360,
    color 0x3810a6807a64302839254459874657915a0976a55712312926380,
    color 0x21387a08448a3452979626527926a3a75685763865014a1013420,
    color 0x01847735a598842397a98570469a62164083496a6221325015370,
    color 0x731568a7485a904827a956056583a049367497132312231061450,
    color 0x08247317943569a47a891a8029568580927a68576513463023410,
    color 0x3614a548a789203596946097188673a5904765647812231021430,
    color 0x78235438a85723410659a0674516a2903784765a9a61124018320,
    color 0xa0530345862712968378a576407844905786387a9421621a15320,
    color 0x8237495637489081a2a58796126454a3678695735601129014320,
    shareSome 0x92673294b5a9173a564576408a5b440732864ba9a83112601b350 (packedPaletteRows 9 0x178809c0406010a90054082a013ca006480f202) [exclude, exclude, exclude, exclude, exclude, color 0x0776354592a1a9b03b76292ba68497503a96765421351014320, color 0x9327054a286832560489a54a798a9406469a765131251014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x3216579274a984134a89756aa9365804291164a75602537012430,
    color 0x798524a9a324304856896460916157a0a389738756121a2012340,
    color 0x2148692a863938029730654745789304718a93747a51526016320,
    color 0x4a798236a830159765704a689365a18096779a425621234014230,
    color 0x9a24357569681703468076455749a207148398a28a11326029350,
    color 0x6854892727a9436a0835a09647a173990561a6457a12412012530,
    color 0x6938274a8a364375027560854629a908517a67395411a24018320,
    color 0x0684329758461385a9a746709a357790248479866521531012430,
    color 0x72a36a9438695032495580469678a8025472a8790411321518360,
    color 0x451a0328972795a658967540a28419075387a3688631126014320,
    color 0x47792aa596631402164086459865a209387823795a31a21017360,
    color 0x98154913236837a0256a857046a42685148756a98601327471320,
    color 0x05a34019368757203a2466971865478a4909a1868912352421350,
    color 0x7442a83627531069489820a36597a0924579a8575631851012430,
    color 0x1384927a75699562694450a8572343654a724687a801821013690,
    share 0x5423061a74673829a83795304a8918076a4367459512215084610 (packedPaletteRows 0 0x0),
    color 0xa31423857632576a69a947285794146930a26a897801158014350,
    color 0x68032a2795103958a56758a69a7428973a43a8975641126014320,
    color 0x2a90243579735684a9783a60678390862a9467515612451012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2066] treecertify1060_2066 (by decide +kernel)

private def treecertify1060_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x21469082b359778436b7a856baab375942b4b2575610631012430, (packedPaletteRows 17 0x78802c043d100682154086901045026209109078224404919006c0885802aa0212410908)) [(0x217780a2334b5684b7b358a7639b36aa48545b825610612012430, (packedPaletteRows 16 0x2c404e0206810940269203c80822813108a8424c1225a008c8076044ac015500a920)), (0x21b67034938a279486b57862ba9a7b3a67b428a95610831012430, (packedPaletteRows 9 0x58083a400d041a404114078281b4025600a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x36754a5816985607a44395789274264894738b8120123023150, color 0x82b3a4356371a57047584698356a7896ab465b7120124026130, exclude, exclude, color 0x41265a37385207489a969769365a89a57a94556210431012430, color 0x21b783a93a240762898369aa78b9987464a5756410621013420, exclude, exclude, exclude, color 0x21a40b398967a4ba7872a6383b29962846279563104b1012430, color 0x4125a763890574aa86732588769398762a45956310412012430, exclude, exclude, exclude, exclude, exclude, color 0x4a1926638b09ab4a8576a289b18389a62b84956310432012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2157304754839682b5b989b267329a379879b6455610416013420, (packedPaletteRows 19 0x16200b040d4401a0124a0224041140a88254212a0891012a6805320298048b0085401a80a92414902)) [(0x208b06743a359328968917b0854659ab05b948721514362a24360, (packedPaletteRows 14 0x1b20158802c103d042e6017240590154301e120704276803ac01d2416902)), (0x98315027324a864ba3389794b8465b695ab2689157101a2012340, (packedPaletteRows 14 0x2740158028a0404502e208d0c0284834141e0254c80360122a0154056902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02b74a83654943b58a978703631694707569b56121625021430, exclude, color 0x94857a39719b31605a65268475678b8372495b4120214028310, color 0x3178b2937a2968ab3a98ab9465574098b6a2725016312067310, color 0x8245a79443a1067ab631b79ab89682728935a65110723023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b8a143749b2690b793ab78698a498aba3216795612143023140, (packedPaletteRows 17 0x11a004a403d0222500524089011c240a091504246802b0215804ab0055012a4815210a902)) [(0x3296514b346908b5b867a952ab1898a7692587465610412023410, (packedPaletteRows 13 0x7c003c041e009e820928008a044211e0a15048760422c029404e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x374a780316a45872944693a98254681592a6856012153023140, exclude, exclude, exclude, exclude, color 0x04b876343715290a972695b7a1539b672956765141532021430, color 0x83247396a790b5494b74a692ba568a651872356110623023140, color 0x962b74854363780a392a756a95837975436b856110514024310, color 0x079834654392879a28a509a13b306a6724a5956118462023410, color 0x2736769aa8b0684531897b94729b3a48a239b84110241023670, exclude, exclude, exclude, exclude, color 0x21473b79305a86979a6b4387a6a187856192356410289023140, color 0x34b5273a59808499144a8b18a7b3754692657ab120231017530, exclude, exclude, color 0x7a1804b663ab8a27253b6398a5958a836512a56410142023140, exclude, color 0x98340a4a787966b906b827293aa7602a3684956113218023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23967ba47a8108437ba468639a93182194642897561072b021430, (packedPaletteRows 12 0xba801d201a500d20208a05c482e220ac8056202b0215500aa40)) [(0x43965b677b8a02a345a388531b9a1561a682b47a561042b021430, (packedPaletteRows 15 0x26200e90074082a01348082281712098843c241e10930488809432009880ec08))] [exclude, exclude, exclude, exclude, exclude, reject 0, color 0x89725459b9a343702a1331786538696a484657a120241015230, color 0x4127a078836b843b937a9a316ab3679a694a856210b21021430, exclude, color 0x3476205874a583a769541b81a8358a1ba6b4756210237021430, exclude, exclude, color 0x083376a497546804252478aa8935983775a9356115162023140, color 0x6451834a3953a12649b55876024b891b86954b9012a36028130, exclude, exclude, exclude, exclude, exclude, color 0x07233a48745a503a862b8a665397976848a2556114172024130, exclude, color 0x01b53836b3927046a77961a975abab762765b56412431021430, exclude, exclude, color 0x2a68a9473410723599467b68513a1864467b2563107a2021430, color 0x2547038346139a78969458668792a4987965256110235024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23768b4a7b9103847aa49168424a993868a136b756102b7021340, (packedPaletteRows 13 0x5a002c015d400e900d28008a05c4115900ac4056012aa015480aa02)) [(0x4356bb73784a0a8243a95168592ab9a16831965a5610245021340, (packedPaletteRows 15 0x3e202ea00d280890104502e241711098825c409e180f090784242a009480ea02)), (0x43a69b8478430327aba59197642b693188b71692561068a021340, (packedPaletteRows 16 0x7c402608068207402b98004502e2417110b8823c21299004c4076014aa01d4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x0462798553788340679a827a9315a4274a96565121536012430, color 0x4329808a691357498a34147a679a37875163956210625021340, color 0x928ba36543977480274a53786568a98579431ab120123015420, color 0x7129806b638590734ba8941456a79534719855b210362421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3427783149b510a895a5b786b99487b879a325621031a024310, exclude, exclude, exclude, color 0x486a0472563913b87a3675b82583ba37b856456120714014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a87b3979b6081b4a497a26a186217896b9a8735620613013420, (packedPaletteRows 12 0x3c4004502e2217108b882232015880ac08460122a0154808a02)) [(0x3827507b145a2a618b563a79ab164b56797a63544610423023510, (packedPaletteRows 19 0x47000f10138028a40450422811140299010450262043090282414110a0852c8026041300915010a02)), (0x73481b69652a06b2a759a731ab94525491a7534649201430132b0, (packedPaletteRows 17 0x7c007d003e0222600d280892044808228171109848342126024ac808620430221804ca40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x325980b47436942784752a7891189581976b356620613013420, exclude, exclude, color 0x73a8209a86748655953a2a5b67684a237149846110243023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a8491596028b6a29ba71a81597b856b5384256410652023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31298485274a73b88920795165a39ba96a197b585604531014230, (packedPaletteRows 17 0x7880ac013502126005280488424408a180508478243c112a0855012b6405302098054a80)) [(0x7148336b42b9a913b85279549b5460765692587b5601362012340, (packedPaletteRows 21 0xfa007c403e081f01154401a040d0092501124028881c40aa1815050a82454112a0854c8056045300a95006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x02136851794985a5897a042671a05779a842565134329024310, exclude, exclude, color 0x42179b883421a3765707a95a859459973528156302841012340, exclude, exclude, color 0x34887745ba17b26493a45a625406712165ba765102563023140, color 0x2487a256b54316854b9a7257536903743742689101632017450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17b4283b8a430365ab64992674a7841b5273a7815620186012340, (packedPaletteRows 10 0x26820114028844c2422109305098092b2025880ac08)) [(0x267703b54a281b8947b8a8a296a94759853359ab5610142012340, (packedPaletteRows 11 0x26201aa00d4806a041d00822803050182444048da008c08)), (0x174423869b38096a7568b85924a7241ba73395865620179012340, (packedPaletteRows 8 0xac0455021e804928008a014412e0888c80))] [exclude, exclude, exclude, exclude, reject 0, color 0x483b0527a843b79a23785b37871a6329b45469a1201a5015230, exclude, exclude, exclude, exclude, exclude, color 0x3259047ba682a4848974395a7856865969a7256110162023140, color 0x84669853a17a53b0694707482239685ab7546b7121234021530, exclude, exclude, color 0x73b6257b5a41375682a987a9864b5360a482686014132014570, color 0x2479387a89406184545a937796528a19356a265110263023140, exclude, color 0x01a4298643a876ba977608197b3a8a9038b9a56213246013240, exclude, color 0x819263ab901783664794a2b27a84ab79729a656430316012340, exclude, exclude, exclude, color 0x7a9209384358b4265845ba03146a0ab5ab59856123218013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347908647b32b928a2928596692758b64145637b5610173013420, (packedPaletteRows 13 0x158204a405d10264041140a8903c212e0903012a680532029810ac02)) [(0x1a7892376589058249629b37382a1b4a973415a856401a5013420, (packedPaletteRows 13 0x15c006a4034a0022813108988134301a120d084b8223b201d8116c02)), (0x193b05a4382aa76474b8625929175497b674931a5620513013420, (packedPaletteRows 15 0x4d2022821728069010450222207090882854122a0891012a68043202d8116c02))] [exclude, exclude, exclude, exclude, reject 0, color 0x036843a7b7928b37962b0699812aa98027b8a65141436012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12897388a6237a96544a570a942631731a68956042915012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0934878291705296842b665b79a938476b53956321574014320, color 0x7a4263a85670492318a843154978654726b5798130251016230, color 0x43506797268902aa813a4989a46547279a8368a110273436210, exclude, exclude, exclude, color 0x1a782342a0b9869a26b51ab964859a921836a56430341012340, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x148293bb70a15646b77b528a8547986336ab156230a42012340,
    color 0xb68a42535089734958479611ba2675514976279320134012530,
    color 0x947279a355184834b80636b759037618b9627a4021254317250,
    color 0xa207936178a5495bb4a506b38986734356128580121357261a0,
    reject 0,
    color 0x832204897a54b684179126367539a597976b556130681012430,
    color 0x52667934353851494884067b7952b718726954a012138026130,
    color 0x028b3254767489585a4709b49698b0691573256131362012340,
    color 0x960a76b834324152a98a7b4a364068187249b8b012167927130,
    color 0x437902489b184a6a5386b4919b577578ab9355623017a012340,
    color 0x2798971656a3504583842a64583a674162897b41302a1021950,
    color 0x785626714325098b3ba57ba64845695137846ab120143036120,
    color 0x287336a4a942806ba7a1593783956857954a756110462021430,
    color 0x3948537452069a35981a4676729178a67215978012134024530,
    color 0x0783349b9423705a9b9267a4565a3b271a59b65161642021340,
    color 0x57928b345872a13a3947b1ba793560b489a519a012154024870,
    color 0x2367498b10182b55857a9a87545a4797413a2491302490231b0,
    color 0x975163a5446738b92976841829b875672851338020146012540,
    color 0x5318b7679236504a85981a769b48498aa4293b4120243031270,
    color 0x12884093467255a749561973a86379795b643b5020185613280,
    color 0x213977608a64956885132a785346879142a5665340291021430,
    color 0x275016474a438959653971b8a5364ba79ba26651302a1021430,
    color 0x594014926830a21968637542b676453b76592b4170213537910,
    color 0x8a6196035b62954254361948ba487053b2a84a0012183423560,
    color 0x6841b90362574894748539423ba57927b361953010126726140,
    color 0x29541596ab80478ab835985a613765963b82aab130412023410,
    color 0x29846466840533a89a75215897517a7612398a7010243521640,
    color 0x79b6b25350568749a443a6154a832379b39a2a7120176012b50,
    color 0x5370586b1a9457896a2a453b2681ab3a2491b6b120713032950,
    color 0xa6823749b653a045798a138297ba794a1968259120431012430,
    color 0x83b294735183417a4056775b8950769b756286a021234915230,
    color 0x24681963294757844798017568857aa51836256031352021340,
    color 0x9a54735561024789470681936a837924918736b021254813250],
    shareMany (0x1278b3a54b0357893979826a789a1658442a19675640152012430, (packedPaletteRows 16 0xac405d400a9015280890104502e2417110b88434412e205508476405b102d8114c02)) [(0x147b6923ba8039a595b0a57639271a09778512495642135012430, (packedPaletteRows 17 0xd5004a4045100a5011240790144501a240710868823440a21811050882444112d9010c02)), (0x319a2a824701b835457756949765ab9a76a73b925640312012340, (packedPaletteRows 14 0xf10055008a400d0206804d20208a0442422108d04226405b10218110c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b20a428914967a698275985b3a6b881749ba56330417012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147524389b6403ab976858b624b98a6a78136b895620912012340, (packedPaletteRows 7 0x3e8007010940899401c80822815084)) [(0x2a0b4379146369380596bb918237b8a567485ab478102a1421630, (packedPaletteRows 9 0x5a002c0455201a480912048842c412e120d042)), (0x1479273885a30876b46a99b42ab41a5a5933a6185620812012340, (packedPaletteRows 7 0x5e0226820f28079010450260a13012))] [reject 0, exclude, color 0x567804822a43239a7863397569356856b6954ab110214014230, color 0x748920346895573a493608926465a8793178556121572012340, exclude, exclude, exclude, color 0x298743b19845420a4673869b859667583657256110253023140, color 0x6525a303179039a86b754178298ab58957645ab120631821630, exclude, exclude, color 0x20ba5941463a8360596b4896358b567489a264b310251821a30, exclude, exclude, exclude, exclude, exclude, color 0x4097a168482370573595136257895674629a7a8310281621430, exclude, exclude, color 0x31a08b74b72594aa266a3578465b926175a6b56210543013240, exclude, color 0x08745b84645a30763728b5679ba1a83b1b68756321542012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1479235aa83b0a938464798b56395b42185146b25620a18012430, (packedPaletteRows 8 0x7d0014c01e500f24079010450261213012)) [(0x1743b8676ba2045193a542b35a3569a478a492b1562016b012430, (packedPaletteRows 9 0xf4807a083d00a24041140b8903421220851012)), (0x274804b6835bba3194a78127a63289a65698a57b5610437012430, (packedPaletteRows 14 0xb4005880bc2016009e900d402490104500e211109088425c122e0883012))] [reject 0, exclude, exclude, exclude, color 0x2167902874b357142b958698ab3768489b36756031425013420, exclude, exclude, color 0x3276078193a478942a5638aa52847698a265765110593023410, color 0x083896446b1543708a379753b7892a7675b2865121425021430, color 0x47a7329284310b87539b895a398a74b58249756012a15012430, exclude, color 0x658a52327b60345a8ab77a6b6718493264b18784103120123a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0654ab7843a8425a762a8703569067716b3a556123418013420, exclude, color 0x123a885ba0851673457a32ba739b6467842a556420165012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4271058b98b28a76b23649a21972ba67937984515630154014320, (packedPaletteRows 11 0x26202f040d41099401c8082281510488280c1222088d012)) [(0x2b1830a4a49347657a8862b09b2510b29651b78a5631456012430, (packedPaletteRows 13 0x5a007c104e020b0051410a9401c480e2207108a86044242a1089042)), (0x1a320524687b9873b387b62a295318a45478ab615640156012430, (packedPaletteRows 10 0x740178206a40550226480114098604c14260893042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x14842b2a90ab4a599578169b858a39279158b56330142012340, color 0x28403877859a3b449a9b428b749515b95b27a56310712012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa04379363558670497b1456324b8a8479657ba28b610521821730, (packedPaletteRows 9 0x15a00ac1016020a810920218884421160903012)) [(0x5a06843b35289704b96147634b79a9a7b72b91586a10521821540, (packedPaletteRows 12 0x5c803e008a8815410aa011ca022241110888821c210a0905044)), (0x7b05a439366897048a7146532385a487596741285910621a21730, (packedPaletteRows 12 0x2c045d402e88174102a045d008e5015110a88254409a0913012))] [reject 0, color 0x25a89785724630ab1a81357367254b689a76265130961012430, exclude, exclude, color 0x5429148a35a7864ab5576632b9807578a632b97012341021840, exclude, color 0x984321a65a56904b787b868392576336b857a7a120921031520, color 0x795604194368aba8a825781a652764487259665120513032910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5863937196b74a767015a9a748286048a953660014385425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1749b38a56089543a5838a766b19a962b246a7155620418012430, (packedPaletteRows 12 0x7a201d041e811730049401480822817120b8885c40a61085012)) [(0x294708342570814ba5685b96b96536a8918469525631b32012430, (packedPaletteRows 13 0x15820bc043d1006804f140088804411e180d08478283c121e088f042))] [reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2467a9a3804a3879378598974b7395389a62756110b41021340, exclude, exclude, exclude, color 0x92376437a7089a6685098525648095a25893656141a42021340, exclude, exclude, exclude, exclude, color 0x7842a92a554086a909736a1762356a496387156138129013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x386744529a0b3ba908a67a7b389675419286b6b102431721430, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x031788495462a753685a7a7350238a9907a9a4286512461012430,
    color 0x413892043528779a86a8937a959a6746376a25186501245013240,
    color 0x7423a9034897669875a350824a45658302819a366511672012340,
    color 0x8a23420397a4536159674963951a7478a197684256015a2012430,
    shareMany (0x23a53a71b67808594a9b3798538126b97498152a651042a021430, (packedPaletteRows 9 0x178204c015d040e8117402b9802480822815120)) [(0x4315806b3b54a29b4693a7a89389615982a89576651042a021430, (packedPaletteRows 8 0x4c015d401e82074082a015c9002280f110))] [color 0x95a2047689141283786aa85606348906567a307132145325140, color 0x247598a4a170182969467638a63bb7839674265130218023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a93024b8670275ab8593a8b67916987ba56465321564014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4395a0158749a2b7469b67b826a798ab3781b95a6510241021340, (packedPaletteRows 8 0x3e005e08130107500ba201d00ae4041140)) [(0x24657ab1347903984b98587289b677985312b8696510342021340, (packedPaletteRows 11 0x56400b04155004a0454c0164041140a89054422a2095102))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x45a2013a37b794898549b29b7a8ba57b1982565310271021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0874851374a926a42a8a5069391689a8076239586513412023410,
    color 0x0327486949a15693488a39503aa31572750785266511426021430,
    color 0x13475723a892406a539a88a97169548592319a755602741012340,
    color 0x0213794a583943867aa239a57046580197a958216516542021340,
    color 0x8412739534297084a59a8671a657356a919a82656502731012430,
    color 0x24a8738a7934016978497452a6954561a381295a6510263023140,
    color 0x3789294384a51276a7525a986592a16794a168575600314014320,
    shareMany (0x27456137365403965ba98819a757b4a4b9282a45ba10623021670, (packedPaletteRows 5 0x138202c043d20268811410)) [(0xa4259376693424170581a3b4a857ab9b52ab52677810623013640, (packedPaletteRows 3 0x362026a009408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x81a93426934208975780956a267a57051a1657386542318012340,
    color 0x53480a7935920a54a642136881967417667a28397910253621450,
    color 0x812a36798601a375645952a827984a9263578a965640315012340,
    share 0x265801373476a384959b579612895b7489b794686510231021430 (packedPaletteRows 4 0x2d0056102f0405808),
    share 0x2a470b35732ba1738496a3976596b84a954b926a6510512012430 (packedPaletteRows 1 0x17900),
    color 0x18450a232478706a43695869a359896a1821675a5637412012430,
    color 0x3a740283497a19466571698aa89578a3597416835620126013420,
    color 0x528193a0450876534a6731643687a2879a9674286710524921530,
    color 0x0543a56792846a737899764019845a08131a78955622316012340,
    share 0x7b24579a963b054182423b264a638298b56564373910197017520 (packedPaletteRows 0 0x0),
    share 0x7a5b639828ba351709b7a95248654876aa423b614610362012350 (packedPaletteRows 0 0x0),
    share 0x36678279b3955a14065a268b495379a18248a1957510432042130 (packedPaletteRows 0 0x0),
    color 0x97743246693a817485a25086a8153497a1a258975601632012430,
    share 0x654b83b645a68903b897a164329a7247594187235910321021860 (packedPaletteRows 0 0x0),
    color 0x21983589426497a3a38784514a795367015632895602561012340,
    share 0x1ba98b7349089735354825b692a64278161532b95640615012340 (packedPaletteRows 0 0x0),
    color 0x78206332a90315a417565987a19488769957a862564a342012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2068] treecertify1060_2068 (by decide +kernel)

private def treecertify1060_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x37824476b6a802a39a5280b947193a590b5b458a5621137014230, (packedPaletteRows 16 0xac103d201e804d2802901244212208d0c068484414220296c1086045ac0152414908)) [(0x058b44328ab683a741652a167037a969058762a56521431712430, (packedPaletteRows 17 0x1c000d002d20168117300b9205c809220510c088244c11260292c1086045a482d2212908)), (0x73ba4432889bb09761650916a82869360ab986a25021431712430, (packedPaletteRows 12 0xad003e081f020f8083a402450122057048b6802b0415810a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42887b76659594277695483a9136180696b57ba021315018240, color 0x0236b852395568745741a80a67b380a6b874247121431062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x499b237868aa3549165a6583859650b9824abb5021431612430, color 0xa597432839457816580165a286937069586a269021431a12430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b668152448134a0974893a78396ba79b602a7b65921152072130, (packedPaletteRows 13 0x17c00ac025d041a500724038a01c3012109104898092b400d210a904)) [(0x02698a58663785374743194053496470893b74263921152012850, (packedPaletteRows 20 0xac8055402e805530099404c80aa2815120a88854422a209510268425c04ada014c08b5805a482d2116904)), (0x086b875325746530a1463198a3b4247a6b0946872921251017650, (packedPaletteRows 16 0xbd0056022290114089a013cc02e5013202788424110e0287012b6045a48152114904))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x5263860511b779b8a4739734a50749369ab28b9421152032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5817209a7a94539480437835ba36740aa264949621152062150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a8b283624936407b9717ba39a396898a0427985641162012430, (packedPaletteRows 10 0x2340074407a045c480a220d08456402b040d810aa80)) [(0x3748a239629408b5ab94152b86a8563954a4a6895601631012430, (packedPaletteRows 17 0xfc003c405e081ea00f4807a200d041e810f402298014420a204105098225b202d8104a80)), (0x0798723a65243490aba712a59ba35b797564b5975641132012430, (packedPaletteRows 14 0x2340178200c08352022600d280892044808a20470c086404304218116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x51762341738a5764b68483710b95a5898649294201253023670, exclude, exclude, color 0x4a7b3915a4952a3b81a5870729b12576357846b109324024310, exclude, exclude, exclude, exclude, exclude, color 0x3921678586a479456045a766985aa3597a59887201124043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04687739a39468a0554a152689ba4284730972543921135012760, (packedPaletteRows 14 0x2b10174088980349022404f140789034302a120508468243320158216a80)) [(0x075483a6638556209a47b6392481a1754809478a2921213013560, (packedPaletteRows 17 0x15820bc083d201e880f4107a044d00926013202b8881c40ae1217050b80a5c04ad9014a80)), (0x0255868983a69ba3274a163470b96470985a6b593921123015820, (packedPaletteRows 7 0x2ca01a240d104484224112a024ac80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0648a6372395042499548a281a174980a893679521316016320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5314396286504783b5468a597ba686049b428597921132012430, (packedPaletteRows 11 0x57002b4015820ac022d022e2407108082834048d8116a80)) [(0x3187b23467420b8a9b499a86a296389ba42426875601631012430, (packedPaletteRows 10 0xf10158081a083cc01e480104498092b2015810aa80)), (0x0129b29568433a407ba4875ba73b674ab504b76a5631612012430, (packedPaletteRows 15 0x4e8022820340869404c9026404f10428813424220a1101488091320158110a80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xab2146a575385604487076864850427936724872311230135a0, exclude, color 0x036175a2386875949a862707293a976545869a5241134012830, exclude, color 0x426675a193458078b0427a57843047688b376ba132152063150, exclude, exclude, exclude, exclude, color 0x825147636b54727b556a8b9826608457438b997031123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a2698763b8a690450b73a819467b0a72672a494721143013280, (packedPaletteRows 11 0x460226a00740229404c412a091704456402b0411810aa80)) [(0x8600ba3939822560459324b7751b917658049576b621413713820, (packedPaletteRows 17 0x11a00aa8035201a8115300490154502a2215108a88254408a0913014a6405304298114a80)), (0x907a0354783262804523a7b58b169168570487a6b521413613420, (packedPaletteRows 11 0x4f002740138809c084e012a50152403881343029820ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x370169856752a8495537a894a5280476a27394a021143913250, color 0x0762531935a6840959834278427b9850a9b5647121416063520, color 0x094253713584260b586a5b98577682a08b76367121143043250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb89a30a945027436481547689a3b52857a07b829572113401b230, (packedPaletteRows 12 0x3c8036082f02178048a4045021e805520268904c1219a006c08)) [(0x036a854b5a72604946678a35b317a182730278344921514018260, (packedPaletteRows 10 0x2f011740879205480a6241110868485c122d820cc08)), (0x0179254a75a607b543869b344386568043aba3973921217b18250, (packedPaletteRows 13 0x1c000c080d0226480514088881440aa181109068425412220246c08))] [exclude, exclude, exclude, reject 0, reject 0, color 0x0374a5975863b9b4216507a73a6883ab9ba8389221185015270, exclude, color 0x0866952113730474a8b364356b374b8059b84b9221159076120, exclude, exclude, exclude, exclude, color 0x6b9884a45289731a65419607b654576a9a528a7021271015240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025709689034a4676428563842589a603758a49121197357120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x247839986508ab2b5a13507679265607498a3b595641123013420, (packedPaletteRows 10 0x2f04094404a014ca022404f048a8095320298214c08)) [(0x213936692a04ba5b8970ab32a79268b04964b6595641713013420, (packedPaletteRows 14 0xb04158081a043c44222087102784844211e0a11044880a3c0495820ac08)), (0x2376754895b4902a5b0389a719268908756867355641123013420, (packedPaletteRows 16 0xac101d202e880d280692044809e240f108b86024212e0a17048b8225b202d820ec08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9283383544725641067b8a276b47a6537b68464051128013520, exclude, exclude, exclude, exclude, exclude, color 0x3a827683704639a78902a9286770a48646a9856141931012430, exclude, exclude, color 0x028687529764a7913859a9562879a35645a8756341421013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0547259873423b54684396305aba9187902a796b6921613012750, (packedPaletteRows 5 0x1540249015c420a204f0c0)) [(0x09571564b3486a37534b768a10a8b28074387a344921521028560, (packedPaletteRows 15 0x5e2006a0134809a204d0426805728069202c8086240d0c0b8485c211a0905044)), (0x0438958673a553b09b41a674b88ba273640694a31921521026580, (packedPaletteRows 13 0x17820ac0825201a805330079404c4826221310898823c300a0895014))] [reject 0, reject 0, exclude, exclude, color 0x4713809a28344625657753a9683947a8ab85656021125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b97576793254648b14a2b359820347964387ab021651012650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067524a9482397486b97107582b3a376509a98b65631421013420, (packedPaletteRows 7 0x5e081a810f20228a04c30260915012)) [(0x06b5249398744b75319a7069325b887620ba86725631481012430, (packedPaletteRows 11 0x5e800aa00d4406a0455008a6013280a9014441261095012)), (0x01834876945239407b73a9366532b29b650769585621451012430, (packedPaletteRows 10 0x2f041128089203c80aa2209102a84854142a028f012))] [reject 0, reject 0, color 0x4732802797645693a531658289b795876854256031491012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2b975383713084a5ba0859465480b7a78ab490112372421350, exclude, color 0x014386997b289a544a05665ab2794603346a956221581013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0236847748a6597421950a5632490673b85a656321581013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0748859753b856464316a083a3642372609936a72921521017580, (packedPaletteRows 13 0x15808ba200d041e811724049015c50222411108b8605c142a0917044)) [(0x07b88597544862b94316408323649376a09639a7a9215210175b0, (packedPaletteRows 12 0xbd000d041e81173005940444822211110488812c300e1089044)), (0x062895b7b338a075427638a5831a9173620a7b69492191501b280, (packedPaletteRows 7 0x35101a811540299801480ae1217084))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x034656ba75a37414271b6734ab28360a6ba43b9821751018250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57845462a093832379a54a91751637809748260021412317850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x378a296834026a5b971053b9a796b950a764b75a5641123013420, (packedPaletteRows 10 0x2f040d4807a08550222601124089015c480a2113084)) [(0x0782256b84346a9b8915902ba926594b5784598a5631631012430, (packedPaletteRows 12 0xac0406011e90034107a043d00a2480510428811c301a1207048))] [reject 0, reject 0, color 0x4789246253a768a791097a59a1828a7336a5856031426013420, exclude, color 0x289735a8239a24197319575a6840897a638a756041521013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x091467935457828a487a02b896a6049b648b9b7321123013420, exclude, color 0x48135a7b9782b57905b84289a53985a774b9a56021124043120, exclude, exclude, color 0x084258772a45a561a602892a76678a05458a356331471013420, exclude, exclude, exclude, exclude, color 0xa34862ba9a0718909136b736b290a46869b4a56421b21013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x412852074a75386546989a632738a623a6573a985601417013420,
    color 0x07359984a62586704a57348295715163780493678a21214013650,
    color 0x29417803638a965246943875a52974a5789758a65601123013420,
    color 0x019853a644536870aa3872398598a23759a42a765621416012430,
    color 0x31a75493a4860248a6277906a8529906578869535621413013420,
    color 0x0983a512654958047923a78676384843670a614969121520a3150,
    color 0x072139474768534628a3a5903834a8968a9075649621125057130,
    color 0x2198a38664393754aa59702a5898a767896457295601412012430,
    color 0x032a53898a56597024651976347467849a09687a6421123013820,
    color 0x01284389683a39504a977a569a7587562a0452a95621431012430,
    color 0x2748309a395408562715386aa82799a38406a9575641621013420,
    color 0x32978a42873a856a456073929217a15947a4a9655601613013420,
    color 0x51a4397a934883905761028574a8962408179546672123502a130,
    color 0x213a04923986675a76705a289875a853a966a7835641491013420,
    color 0x382970685a245a8549169370a87290a4975937586741123013420,
    color 0x4139788a2606a45729305a9265738a803969a5675621481013420,
    color 0x934235a7746a078236781690848a5965062a7645a821431015230,
    color 0x028327966a7938504a48793526539984570457a85611612012430,
    color 0x048532966a2728409a748537937a67984a045a765611621013420,
    color 0x8a390235239a6a517490186775269a498036847a5641621013420,
    color 0x0a7437493569a08a98128567983a5852a404726a5621631012430,
    color 0x0289a4687524769a481790a893a257594a348a765631621013420,
    color 0x78843a42635949608a7915267a9235772582a5895601631012430,
    color 0x5678601a837438971a48253490936079648943564912215025710,
    color 0x8a93627474262470819a15363798548359aa38975601621013420,
    color 0x4a65389254377280a5096a8517546906247a89738621143013250,
    color 0x2845701a695a3679380942a88a93164980535746a612712054710,
    color 0x8794411395258364a565a804763a9389a7250769a901130670148,
    color 0x730247378669835a961825909568a809476259a75641132012430,
    color 0x83023a275969584a9510896795a727a4803374655641621013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2114] treecertify1060_2114 (by decide +kernel)

private def treecertify1060_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4281053199466034889a0785a5671705637986a4b612324527310, (packedPaletteRows 16 0x4c1056020a810540258902c40a6180f084b68043022d8056b00750152482d2116902)) [(0x924a8831937b6514a47b08571567970565b97634b612324028310, (packedPaletteRows 21 0x15a009c1015020a805530039403490164051108888244409a1801050a6805302298046b0085015248292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x48137032997a9b86a976ab75647a8128b1639b6120382012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4723538964b26745b959818b699786a75613256010342021340, exclude, color 0x5241a319497653b870567678a1705839785a4ab812324024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x177403b869a31964a94782a8978a7998632a156420361012340, color 0x46793875a4834965a0567278165078832a954ba112324028310, color 0x688451765397247340ba82968aab6947a29169a120213036480, color 0x479395a4730148b8a05872587a70565a2839480112324a25310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x418726439a6b8b193b350b374239586ab19279585610264024130, (packedPaletteRows 11 0x3e8026900f280792004441a20910c0a80a432015810aa80)) [(0x23469b8a831779136a760a74929867a19a84a2865610234024130, (packedPaletteRows 15 0x16022ea007408b98044a02e281712008885c422e208f04246402b0415810aa80)), (0x41378b6389416598bab90274533ab529a682857b5610264024130, (packedPaletteRows 13 0xfa001a203cc01e500520208885c411a090d042980a1b201d8214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x318790348476b871a2954694b98695b86259756210632024130, color 0x43578a843762193567502978a8a467949a28556110235024130, color 0x219830477897a136a5983a23a68996176728956410264024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x879430a6b2773b6aa6701984223a484987645ba120b31819630, exclude, color 0x03723b49a4b2a69367a8670a967b80694798256114231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96287503b87608b7326410b692456a9183ba18977a15352921360, (packedPaletteRows 15 0x4e080f00434104a0404902a208b102a84224122a0288c8046081300915008a02)) [(0x2136b39a74b59a746b980576a2465873ba7235b85610542021340, (packedPaletteRows 18 0xb04158021a400d04128103402992034808e280712008884c3022109305098244c10919010a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6a80323859a319425b67056b279a38826795449110726578310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a370456b2761ab8635698478b5847615473a8b120123035120, color 0x03b7984a36890ba97124b9a27476109a6132856413268021340, exclude, exclude, exclude, color 0x05278367469b053954287baab76b80987342556113214024310, exclude, color 0x9827814360137a739802a966a9a3873a7968456412614024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213974563872093a6658845bb46977b49a9b42565601215014230, (packedPaletteRows 17 0x17808ac014504068103402994054809e208709088283c05220250c8036045b00a1500ea02)) [(0x3122774a48590962365b9a278479aa674b9843565601315014320, (packedPaletteRows 17 0x7a00bc010d02068057202789044421e205508488245c10a60297012b640130221500ea02)), (0x2139747a38520835aa5384b664ab7b64779642ba5601215014230, (packedPaletteRows 12 0xac100d0206805330099404c900e121101488091b0225804ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0423885496ab7027a9a7863175a93575396a256114862023410, exclude, exclude, exclude, exclude, color 0x367a58421ab58789704537b19a56474a275b8b8120312032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47622a97523a7993684a6a915203671a6745956301514014320, exclude, color 0x4518223760159a9756a478a963a7917129a6556302634014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23764b9385191284740968459345aa7b378516925610872023140, (packedPaletteRows 19 0x5d400e9007402b98034a01a481714008885c422a2097102a8425405299014c1076045300955014a02)) [(0x32a8903a9b8110b8456419a5b594a7650a8b45934012423523810, (packedPaletteRows 20 0x3c4036041a82054082a0104c02e210f10468483c211a0a03048780a340499900ec106604330099500ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x425690a883a95453a1596ab698765096b43a887112423023410, exclude, exclude, exclude, exclude, exclude, color 0x7a45057539421638942ba75ba3493916b267969110732024150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4785ab7234969b601938579348987b386b52756120541013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1388047967a325469758b39a484913a9586a6b755620217013240, (packedPaletteRows 14 0x2f02174104a041d009a5005140088814302e1217050b80a2340299010c08)) [(0x98a26458327b74a28b87013965471a61ba8a23b75650643013240, (packedPaletteRows 13 0x13c003c404e082701114088a0134c01e4801110688154048d8216c08)), (0x437b032828959a75482a65173b79461197aa6b895610543013240, (packedPaletteRows 12 0x4c801d008a5013240088814301a120508468283405219016c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x7a2606585972972493a34816a5642987847394a110153036250, exclude, exclude, exclude, exclude, exclude, color 0x32467389572417a819280a96578946a1a859756012543013240, color 0x24730a9a59672a8498389167045607156859256113642021340, exclude, color 0x796b3ba38798127a402a4b9a948b56172396865110263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60b75a9b3683a24b5849805694a31147328196baa320216419250, (packedPaletteRows 14 0x1b040b50059803c901e404b1405884443022090901276803b041d8102c02)) [(0x7899643a3614725538067543a51b9b97a21ab7894b20214016230, (packedPaletteRows 16 0x8e003e081f01114808a0845021a6001110688434411a2057084a8245c05158114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x5279169a34a456a3b83458a5794076748631b6b012123027150, exclude, color 0x538809145a952467867589346747632167b3474120291031250, exclude, exclude, exclude, exclude, exclude, color 0x286593435479684034872a79b5976578ab51965110268023140, exclude, exclude, exclude, exclude, color 0x397470aa38a932516084291927856547429b52b150231817a30, exclude, exclude, color 0x4bb603a3558676993624aa9172547017a954b2a021213413560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4379b628978542619a01874a65a97a539721a8935630251013240, (packedPaletteRows 19 0x2700130409808ba801d020a5011240b8a05c48022217108b8825c40aa1091048b6405b04298116c02)) [(0x147609728a2184589ab5a8393456aa59798352615630241013240, (packedPaletteRows 17 0x3820bc0825202e820d28029204c8082220f0c0b8485c142e0297012b64053041d810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xba930593b2b39aa7b039817725a645766a75265140251721430, exclude, exclude, color 0x187a33a429759260918768369a6594479621a56240a31014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27670a82453884957b9618b396945b1a9673b7255610243013240, (packedPaletteRows 9 0x5880bc103d021a4041110a8424412220843014)) [(0x239473a6a582b4783194075941867b54576652985b10231016230, (packedPaletteRows 14 0x2b1011808ba201d02265017240789004441e20550c0a84854212e0a17042)), (0x278304b7476a6ab28b9a1a53b79b854a836369585610241013240, (packedPaletteRows 8 0x2d00162012900f40868a00444060a0d048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x847a38627583b25165a0479385b37a65ab246b6110214047230, color 0x2a5974a98314983a8b90a25b7465387173b2865110542021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x758278ba22ba1364b038917a53844576b7a541a310251048230, exclude, color 0x1790a743b622ab6964938a7871b49276a631956420813013240, exclude, exclude, color 0x98205642707625b7935689418a797b802968756431513013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4897087a7b3224865654b3654aa3b1b873ab62185610215013240, (packedPaletteRows 7 0x268026601328099201c8082220f0c0)) [(0x92b44875a3497b3653ab0269846a8136585362175610912012340, (packedPaletteRows 14 0x2f40138022a404500aa500f24089012448022209108786054242a108f048)), (0x316885a42a59b8a264b70139757699b38a94b3165620625013420, (packedPaletteRows 11 0x1e8013041744088900444222111102b8605c141e0915012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x173a92487324b169ab520674a6a56b92a637156043197012340, exclude, exclude, exclude, color 0x38474591246b5869aab305778a5674b5a27399a210213034210, exclude, exclude, exclude, exclude, exclude, color 0x0876482457a3b9a6a9720952b7792a982154756131435012430, exclude, exclude, color 0x068497a9317a8439b8746204a9a089928736a56213612012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa98b754943ba12637b760865346a92b9769752845610531014230, (packedPaletteRows 10 0x234015820ac011d021e600928008883c420a1083042)) [(0x384a6479b53796b3a17b0825ab52125977291a465610436012430, (packedPaletteRows 13 0x78088a40451022811140249403448022217090b8424c1426090f042)), (0x37854297a7626ba389ab0845193a726b7b4815265610534014230, (packedPaletteRows 13 0x11a003c405e0092a0154807a0134902e4041110a8485421060917012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8342045b9a769727a935a6a715a967739a64256110463023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a8830b367491552a07864216a9864752a64739b910312726310, (packedPaletteRows 9 0x98204c0415008e50152405890444122204f048)) [(0x6b9b487a3614765275098342a5319897a74a3b865a10614023710, (packedPaletteRows 11 0x16081b0117440ba085d02265013202489004440e1095048))] [reject 0, reject 0, reject 0, exclude, color 0x4287a6b33536547b938165897b607515648799a012421028430, exclude, color 0x86a42b18559b74b5a650297368356743b69187a120431036420, color 0x390a215b5b84659a9804354a8247658631a5bb812012343a120, exclude, exclude, color 0x38298374b523b7a29079458b7a9a8274a859b65110514024310, exclude, exclude, color 0x528036a35736a6578514969a7848701b879a697012321b21350, exclude, exclude, exclude, color 0xb98563652174a6b73095662b891a7b273b18a8a010523723160, exclude, exclude, exclude, exclude, color 0x04385ab359a679682a4901a6946085951a38656241312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x198702a42536a78296604875b589175694856a915632a34014230, (packedPaletteRows 13 0x3a00ac400e082f0113480ba0404502e210110448811c302a1207048)) [(0x1838ba74924697a6a909365b9ba48a387235b81a5620146013240, (packedPaletteRows 12 0x1d003e200702038087a402510228207280b89004442e2085042))] [reject 0, reject 0, reject 0, exclude, color 0x418a3263792785a875364978532087725649856091614014230, color 0x437ba37852718398703b94689265b862584b756110624024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39705823ab37698417a657856ab758a58926b56240a34014230, exclude, color 0x34094a8509a26ab867934a91767650129738a07281213613240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x2317a04968562a983937a7439585a657849852765610214014230,
    color 0x762192043483785928a74765a59873a9893a85615601524014320,
    color 0x4325106187637869a9a7a3748589a32a928475166510524024130,
    color 0x4275193178460a943a980567756a160583a985648612324025310,
    color 0x436580173a89274278a295788349a9a36791a6536510542023140,
    color 0x0399a847431882367763547a90a789520a62a5986511524024130,
    color 0x2968738a79344a2785463045a61a74558a8152976501213013240,
    color 0x2489a37481a532684a79051a69465659779516a25610382021340,
    color 0x4a882735792651384319698a2a4679a3713792656500641012340,
    color 0x74681359a98729a74402a4389a78556173812a656510263023140,
    shareSome 0x8753a462a34631927991b37a1b9a7675049275b65602154014230 (packedPaletteRows 10 0x238011a008c4046082302118088c0155202e8217280) [color 0x43651966374a717988047a5582a6a459785939a102123024160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa4560165397428731549639a847824598672379587101230261a0,
    color 0x13a70495725a6a3967a9436883765589748162756520214014230,
    color 0x58260968346973574aa857613a7142473913a5244710125028960,
    color 0x137464825a4a8765a9098541a8635983a7315a266520271013240,
    share 0x86a423a6673b3728ab574150295a4b67546b74589210231014730 (packedPaletteRows 4 0x8d004620230411808),
    color 0x17420387894675a43986a46958a515a7236a52976520318012340,
    color 0x487903629a458a3476152789a5796286a3798a165610341012340,
    color 0x15380a47726a693935a4839589361625747158a65620a14014230,
    share 0x268475ba365a364389b130576a832987a4927186a710421021450 (packedPaletteRows 1 0x17810),
    color 0x1a7826347929a78a750963a15638489679312a686540241013240,
    color 0x98460479572a218633a2823a976958a758667345a310413019420,
    color 0x3597039256a442867a477948316452a95627159a8a10163013240,
    color 0x1365278384294a8977944a56a8765306792675385601512012340,
    color 0x89270428426517a93a7a359661a38a67898167245630514014230,
    color 0x28490417363a854a299a78567593156738753a926310412027410,
    color 0x873645a2971649345698a265791a868502158374540a312012390,
    color 0x176028824a057a325374a598a934649709a847265631615014230,
    color 0x87456224850763a19aa0497861a857061982a7165632534014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2116] treecertify1060_2116 (by decide +kernel)

private def treecertify1060_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a71509265488924b73b30b81795a670a2687135b82114303a240, (packedPaletteRows 14 0x2b80154803a08550096180d044680a5b0419804ab00a5014a48252212902)) [(0x084154832a596270426939a785b7a569073985a19721143013240, (packedPaletteRows 17 0xd4408a0454a01a480910868601c241a0a0d042b68053042d8056b00b50142482d2216902)), (0x0841597265784628a63a39a015794a5072657138b821143037240, (packedPaletteRows 16 0x3a08450226601314098904c412620490c0b68053042d8056b00a50152482d2216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa8695812136293a434934855a66307b92a4864b021514056210, exclude, exclude, color 0x3547a02567428675b847963a04b60b456389495121123013870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x341506a98962476720978134878906263718578521143035240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b47318a998b4387a87b2946a763907b8561239765122a1021340, (packedPaletteRows 16 0xbe005d042e810b40249202c809620490c038422c10960254d0066013280ad2410902)) [(0x34675a413ba610a9459807658572705689a285346012324927310, (packedPaletteRows 19 0x5d2022810f28019203c80aa2415110a88454412e181708498095b40198056b00850122482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x37495278a497235aba9548ab18057659183b7ab021314018320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3248756ab7136858769177ab408653168b245ab021142042870, exclude, exclude, exclude, color 0x024b57b934523a69a76405a21705683a17695a6921314017320, exclude, exclude, exclude, color 0x48695341978384b79067575a26057835276948b112324026310, exclude, color 0x94537ba7938a047a9054b46580a597269735865112321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015486a7a38584b5994b56701a79827940bb29783912621021450, (packedPaletteRows 11 0x56202e8049300a94024809a280d108a84244110d9006a80)) [(0x08638536135949a8694a65a0b17b9274803a2b39b912125025860, (packedPaletteRows 10 0x12880f4088a010ca012480f10848602414120854c10)), (0x0651849783a693401548a6839b37a276580b2a747912129026130, (packedPaletteRows 14 0x2b02095006a043500ae404b120488424412a0a13042a80a5320158206a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x652a08a486334509ba9506729b0417289b1844b131326826350, exclude, exclude, exclude, color 0x085182723957640a94567195a967a850a368449312123063820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0628875438769b0154a74581b9756b4095472b9312213023680, exclude, color 0x453b0a4378496556b706341b7528760562839a9112321027840, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5163b8b77a490253ba95b792644566598237496594013120173b0, (packedPaletteRows 15 0x1600a2a00340289801ca0222811120488444409e108105086404300a15010a02)) [(0x51a39278742608439a29b864a545668a78397a629601312017350, (packedPaletteRows 18 0x17400b8805c105e042e82094081a011ca00a2817110b84804142e029701246405b00ad500ea02))] [exclude, exclude, exclude, color 0x43738ba278606b24a56b7a89a36b7318754a656201418013420, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x58138634465570ba509427679193852679843ab172216093810, exclude, exclude, exclude, exclude, exclude, color 0x72b539792340562758b4318a98a5a54b94a85ba101723013720, color 0x718a2a9429656aa3b0438b96b59586856142a56301254014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ab137488a2603924b9659764656739a8367a9819501142017340, (packedPaletteRows 18 0x2310058202c01554022900b410aa043cc02e240f10858482c1402088b01458095b202d8046a80)) [(0x95aa6149b78103824237872a465683a7535278617201142065340, (packedPaletteRows 16 0x9e004e202704138049c012d202a601728039015c302e12170840822340529804aa02)), (0x3681a74995370a824b25298545657369aa9258318601142017340, (packedPaletteRows 15 0x1e800f040f5006a2035041a805712078843c408a1201044b6405b00a95016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x60438252a7b79035b575816456768aa3178428b101342642350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x038ba8a593622b9745159076754649a08a921b834621143013250, (packedPaletteRows 13 0x17a003a803d02226017280888434410a0895042a80943201d804ea02)) [(0x918450a734588729b76b23a029ba04758b3468a75621b13013420, (packedPaletteRows 16 0x9d004e202702138049c011d201a820340249205c809a220d090682834050d804aa02)), (0xb781583629470a25853059b769b970ab8a3287914621143013250, (packedPaletteRows 12 0xbe005e802b004d408a90144422a20470902842540491900aa80))] [exclude, exclude, exclude, color 0x0425a94378982a7461025975748509b8a139756321183013420, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a5b402a23781863589601456b96838940a63ba95642125014320, (packedPaletteRows 12 0xae003e401f040f8107c02552026811728019202442060856c80)) [(0x96b5083626748a7b543a705236a97175809b893a3521213019860, (packedPaletteRows 10 0x2710098206a0444901224050c0780923402d9008c10)), (0x836507161374247a6a9590a358b846598077b8944a2121302b610, (packedPaletteRows 8 0x8c101d1026820740259205c42261205050))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x074235173a5436985ba87b04ab58a60598452a8112234027130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36854926830b78995a70a3b52751b07a2ba14729a721413013450, (packedPaletteRows 16 0x6e0026400f004d4806a2035041a810d402b90124502e205109088424b40218210c02)) [(0x63559016b98472324a7a23404870841951374568ab21613085620, (packedPaletteRows 15 0x4e401f02174809980449026241311098844c40ae180f090b8423c0529820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x8b7a14353459a77b9287629b4905815a1482995013237021430, exclude, exclude, exclude, exclude, color 0x3ab559683687294ab9823a024a9ba51654837b4021613015620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x276984a86123a351a47697935169a2981745336050804214502, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217b82758393604a37094a6746560398138916525641582012340, (packedPaletteRows 11 0x16202b040f28099205c80a62811108784253202d820ec02)) [(0x2176923985038b473aa84025465b07a91859b3a65641592012340, (packedPaletteRows 14 0x2b02178042c01550406804728069204c42222047084b80a3b201d820ec02)), (0x307674a95759a8386b2581404651498769b24367b801392124350, (packedPaletteRows 12 0xac4016042a900d28059203c481e211509018421414298204c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x478601597685964295780a4830967487a2643ba132215023610, exclude, color 0x21a86789338ba54b950b7a49549268a347b966405131a012350, exclude, color 0x2188a6a9b34a95a6b721b4567958045b7982a94031352028310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b976571136a594a7a49763b904a328053a354b18921126026570, (packedPaletteRows 7 0x56082e900b4404a041c809a2045044)) [(0x07286549438b5a43794a365290a981706988a764b912213018750, (packedPaletteRows 12 0x6a801d041a6005280592014809a240d10858602421060887012)), (0x04579538835476a4264716a073b72286a0531a84a921123015870, (packedPaletteRows 11 0x4d4022900940899802c80a6281312098884c42262093102))] [reject 0, reject 0, reject 0, reject 0, color 0x05988594a367736b643730248736b8097629829112251018650, exclude, color 0xa23b43174ba0a95389b058759a720586b892498171324024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa764b82929a545807156978638a07569a8b9a4155612421013420, (packedPaletteRows 14 0x2b0401804ba801d021e805730069015c502e241711038845c41121801014)) [(0x01244739b96895682a5270ab87a38b70663875495621415013420, (packedPaletteRows 11 0x5e202b04174809a200d00ae500d10238423c14260887014)), (0x82590746a37b35a8665a91524657a9806128739bb601382127350, (packedPaletteRows 5 0x1548009801c9026120f014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03971542a369a75b4356709378948a702236584a8921516062410, (packedPaletteRows 6 0x2f04035003a044c80ae2409084)) [(0x0317a563692859bb484690a78b2584703935b7617921126013520, (packedPaletteRows 15 0x56402f04155004a081d022a6015140a89054422a209510248482c21120a09012)), (0x06472593a57396884b1684903ba5807439341857b92112601a520, (packedPaletteRows 7 0x3d101a804928028a014422a1215084))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x53280a545672968897140ba9a076857196b4a47123431035620, exclude, exclude, exclude, color 0x54813696727a891927381a1590756a7892a3636024843015240, exclude, exclude, exclude, color 0xa88673b377561b95690489a82015977526a13b9012623523180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb2783995836452a5a61758204650471868276139a60134214b350, (packedPaletteRows 10 0x2f4013880bc085e012f005348079403c901a1813084)) [(0x25637b964732895b860b781a46519ab06a7891628a01352127350, (packedPaletteRows 10 0xb0413480aa0154808e280910878821c30261207042)), (0xa29673837554896b52185a20465048179398a127620134214a350, (packedPaletteRows 8 0xac405e082b008f30099403c481e2107042))] [reject 0, reject 0, reject 0, reject 0, color 0x419a3663b77b92a7bb97a26880a96179a348656021324014320, exclude, exclude, exclude, color 0x0a78539144927886a21807656997860a276a965143231021430, exclude, exclude, color 0x53987ab4587a432687925456b93708738152a6a021142019340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x783192046349aa782a29627846568a7355a783919501142016340,
    color 0x952a87314a460836786a24708946509a535978266711312025340,
    color 0x80537931aa46260434950785586720586a6257946411324927310,
    color 0x37156653a752680489904285a910489762a897438912213043710,
    color 0x04672458971389465a9331708a2a958a609a89726513251021430,
    color 0x3154879689a5a4753564207a6972824689a62384640131a012350,
    color 0x04126768349778401a9565398a558a69083754629a12213023410,
    color 0x25984371178a6359475aa2574653089a496a7281a801162062350,
    color 0x9240730968953685a2807419456768405a5837425a11362127390,
    color 0x9763872a62348575a3104952456a5893723975a88401162019360,
    color 0x824613876a199780352409a6724657098a459a48a731312026310,
    color 0x68a91208a427968937375a9456475912028345a14001463135260,
    color 0x07482a35586a904a98126498497839a50972163a5631172012340,
    color 0x08258a946764a737962a1089475179a05a3512865631342012340,
    color 0x24160a23a3874795665898572056480693a759a17931142012340,
    color 0x068a324778399a4024781389a6559a470a4916856521123013420,
    color 0x52701634a87935a96238971446567038a9483a268a01452127350,
    color 0x095634298342387a8627a59046a7a056491847566512318014320,
    color 0x8407730aa462897a9820756a56445690832861549611312524370,
    color 0x3560239a272786379816a98046554a197a8951428701342145360,
    color 0x453720869324a35978470695a157a6845036a3477912129016420,
    color 0x12853782645a26703a9678952a4a9a7549a734865601316014320,
    color 0x8a694538389725a74a7229a697a14058773146955601613013420,
    color 0x347540168769671845289350a8909a15793527a65612243023140,
    color 0x655720492a4981374506389537aa83507938167a8912126076120,
    color 0x24931aa561397585281789404567a49656975342860136202a310,
    color 0x38a609725469a28891947513564258970132574a4701463135260,
    color 0x398736984a42507631267a595641a9360a2875317501542128340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2120] treecertify1060_2120 (by decide +kernel)

private def treecertify1060_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5931706426857263a8954a97317a5a8952458716ba20134014230, (packedPaletteRows 15 0x46081a90134089a01044112120f04466805b022d8056b0085013248192116902)) [(0x37865073a954a1843165529b49a2b8b9a219b854b420431012830, (packedPaletteRows 20 0x3c043d201e880f4107a043d009a600d280692014808220950c0a8212c0529810eb00b50132481d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7659843757432a98265418983964a0b528b7ab9110432021730, exclude, color 0x0318474948a6a301a262b87a677ab6987632a56139912024310, color 0x41a2074873696108539056985b06578579136a8312243527140, color 0x7568a874ba6425a159135a2356207634976ba61130421023450, color 0x749624088a7394b39263556872056795716b838110243527140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29864058b729866a5461917b9306579851742b5310432721830, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a84035a89172693b58254b694789ba418489a65610632024130, (packedPaletteRows 16 0x3c043d102a500f240b890344202208f0c0a8483c111e085301428093b2029810ea80)) [(0x3748a094a98112683b2626b468b399076a8457b95617132024130, (packedPaletteRows 11 0x1f002f040f4807a044480822801110a848140491810aa80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x705544399863608426589056317906579287ba8112432721430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013a59b713486a6497906a5b3989a4012695856412236021430, color 0x75986043a8226137a4789545348901958754649120236715230, exclude, color 0x0b833579a742a60365b68a238b78a64b46b82561172a1021430, exclude, exclude, color 0x0a846931535ba86b81806a53b678540a26a4556412231021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379ab259b5a8641398a61382986ba07564126a895640152012430, (packedPaletteRows 18 0x1f8007a003c401e080f010f500ba403d101e820f4087a0124809a1817090b842430209804ea02)) [(0x26b39452743587a6297b19abb52910657a14b7355630164014320, (packedPaletteRows 18 0xb04158028a2035021a804f280892044501222110c088244411220850c8086044300a15002a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51698685739b32798b27274145609a5488b41359a410362021360, (packedPaletteRows 11 0x3e20170407240b89004411e1085012664053008d5014a02)) [(0x296175767483325496b8a19545605a187b9a83728a10342021340, (packedPaletteRows 14 0xb0409408ba010c80962401104588154242e0857012464033008d5010a02)), (0xb1563549a69b928348ab278146508a56932816a57910342021340, (packedPaletteRows 13 0x17c00bc025e00aa900b300a9402c4802209509098244c108d500ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x34865078b3ab2a9a42a59795a4b597825437b56110213023410, exclude, exclude, color 0x3587638179484ba2a2b78465056374642a73bba210152056380, exclude, color 0x327546a168938778bb984456a093b1891374595012462021360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x855774a3489b2307a96b54650b519763719429611a3420213a0, color 0x4b72075135868b976264a685a8367b8543b2756310214024310, exclude, color 0x3259a87b36483a7a82791465157698b8a7215ab0103b2152340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b76028586a7109b2a45017b29405746834186575813321437620, (packedPaletteRows 13 0x13c009c404e01270057480ba085d008e404911088603320098114a02)) [(0x83521b6563281467a578359674504a98649a7821a720143013250, (packedPaletteRows 18 0x2301175009a041d00ae6017140b8884c4202209710278480c121e0296c80b6044b00ad5012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x325417188a504739a89045789a0657967358169142362021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96567457b417b3a2a69b839a3406588a2439b53110732026410, exclude, exclude, exclude, exclude, color 0x24830a7357965a46b9197238a94823783a64556110625023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4756024937b29ab8529312a4b8652837a65a863b5610174014320, (packedPaletteRows 15 0x5e020e900f4407a043d008e501710808824c3022109304898224c10a20296c80)) [(0x28363479b9a2ab7259754163186a405861775b8a56102b3013240, (packedPaletteRows 11 0x5e20229009410692004410e2049090b842541111a012c80))] [color 0x4360a258b97219741297b65a35b786a39748156830481013420, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a7945335b619b7a698287839580a749b428a56013152012430, color 0xa9326473485516095875a795a80781494a97368112243023150, color 0x98172763462ab828b64574ab3517ab20b246856053518014230, exclude, exclude, color 0x5a4b2b3952693739573064279a067458154b99a671123014520, exclude, exclude, exclude, exclude, exclude, color 0x1784a326b4b635a5975b99ba670957166179256230312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4ba58246269270ba97691a768a5075468315a94b1b83123038420, (packedPaletteRows 13 0x98200c025d401e810740299204440a61813048982204051a024ac02)) [(0x5236a7b43587954b491836794610687244ba12679a20153013250, (packedPaletteRows 13 0xb808a98044902a2815120a88854420220910c088244410a58106c02)), (0x8a65670b3512754b9a79262a489054738917a3844320136816520, (packedPaletteRows 10 0x230407480aa20550406480b20268810c1211810cc02))] [exclude, exclude, color 0x48507b637645179a15475b89631987293461b9b210432032650, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9564783b468715ab9214682759403731926b8b7130256024350, color 0xb58693087129a5827a6a79b3065478256a18b7a310152b26130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3479b324a77b169a1812a66a972094ba78b1694356206b3013420, (packedPaletteRows 12 0x3c404600a28051202b88404411e084301488092b2015810ac02)) [(0x148a058367376ab65b9a8224b75b76a147a159865620318014320, (packedPaletteRows 17 0x3808bc0225401290134102a0425008e480714008824c240a0907042980a3c04a59012c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8546405679708436701282789b06577938526ab113243931540, exclude, color 0x43180a98b5792ab527a9b71aa785b372b458965130912023410, color 0x09176b83a42807a63879139b76278690289a665143421021430, exclude, exclude, color 0x984ba372663789a860573b940674581268ba74b201132912630, color 0x6baa03165241695917b7b358043756435b97a59120249743210, exclude, exclude, exclude, color 0xa4652232859a83b7035b49a705746817586343b601123714620, exclude, exclude, exclude, color 0x1330a7249b969ab41686b928a94b3784ba31956280621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97b634a0839713a92456247ba2b840754685928a6b10231817930, (packedPaletteRows 11 0x46202704158089c023d022e601724059011c4216084b012)) [(0x4738934265ab2b763a98b2a4126780758198ab565610314014320, (packedPaletteRows 15 0x560826a00f4807a084cc01a500720298a04c42022093102286034212e0291012)), (0x4275827397b4b5a42196a953683b703958736a9b5610421013420, (packedPaletteRows 15 0x45402a820540889804ca02e480f20288904444022091102a84834122e0895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x139037a7234586975416865827a845378691556240621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16280793834a7b4a2a4b972b389ba49684b3961a5620167013420, (packedPaletteRows 5 0x3a006a4004411e180f042)) [(0x438773a265942795812ba6929860967b1b8564135610453013420, (packedPaletteRows 14 0x2f00474802a205d00ae404f12078883c4202208f102a84814122a0295012)), (0x4b930728a98221a4712683963a8685397719436a5650451013420, (packedPaletteRows 11 0x26202ea015480ba205d041e804f202088254210a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42a3794793289a85215686a790361a387154956012475013420, exclude, color 0x71409384356ba938b692aa65814b359ba356456220619014320, color 0x9a23749466978383b2315b6a08574676b8a294a110243025810, color 0x13b8687422a19b69a7923a38037a4b948ab7156420189013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487a5b433527914b9a926717b8a05768462a493ba810312025310, (packedPaletteRows 14 0x1304098086c012d4022820d40269012c4416210110458814c241a0853014)) [(0xb59a1598352a63467b4876763480867528462ab1a910431021530, (packedPaletteRows 11 0x5e802f01178042a203d0216805328099204c80822085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8436042851a26497b5716735aba758628a573a5210341038240, exclude, color 0x587b61a05435b3997263714b068473243976b48120542632510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182308b2597352839a429aa57b99753a8689a31556401b4014320, (packedPaletteRows 16 0x1d005e200701174808a0435009e480d20278a004411a204f0c048485c211a0849012)) [(0x7a2985526a4962314ab1493a798067458958761a6830231017230, (packedPaletteRows 16 0x7c400e08169009440ba0844c012480520288905c4402208b09048242410ae0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x39276a13871a85893485b52902b739b85372a56140a14024310, exclude, exclude, exclude, exclude, exclude, color 0x2460793825349785648b596134a6796374592a8110532026710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0375a81963599273a625a807751488a0529a87514614432021930,
    color 0x4315607893a7792189a54a2976aa83957825a4396510284024310,
    color 0x43259018679374a2a9863a98175a3589776a84296510412023410,
    color 0x0317489647a354908a9387a1968722a496026a796513521021430,
    color 0x23743859892aa65436471a35918a756897a416925600182012430,
    color 0x0573648749a1932a57a9290886783570aa2493876511254024310,
    color 0x7a92654713653841984a176839a50647841798569a02231026530,
    color 0x29871349376547a8145168892a50a7423a6385976510526023410,
    color 0xa658647993a72562980425473a950647812945a77831132014630,
    color 0x124802757396369486a98532953a1a98476786515640172012430,
    color 0x27890a468432536975429765a28a3897531957a856101a4014320,
    color 0x4719560a34932458a928376897a058671a2571863710243621540,
    color 0x246812178580a923476a5979584506478a5394179a03123735120,
    color 0x83022176796a359a25694a5194836650478a5486a710231481230,
    color 0x197a04258764279659685a3927aa893464316a876530521013420,
    color 0x277504238a344a862695a798675a3859631569785610421013420,
    color 0x84120a537985826257924a61795a0639843698a15637164014320,
    color 0x45029a45377a6348673816a9682670582217a6595810341921740,
    color 0x7894276125216a9a69341749a83056478839a4561a50321034520,
    color 0x76920458293a893275394268a817637a615463576a10814014320,
    color 0x67149a87392649a38754250783a566578a8492565601132012430,
    color 0x86370319594a2785342779a8546a8619494218a66a10352021350,
    color 0x462803175439375a85694a97a62a987157a519628510234024130,
    color 0x0295347a47491636782a565931a8605747a54921a810132625730,
    color 0x6346879a783450257a7a9684539056478189a564a921231018230,
    color 0x1803583429896a56574a26a179279681597654385620314014320,
    color 0x95402a2478a167568905831796889560771843965632413013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2128] treecertify1060_2128 (by decide +kernel)

private def treecertify1060_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x89625a4b78a54097b3a603286149a281067b38a96012543132540, (packedPaletteRows 14 0x2304135007a405d009e500520258a054442a208b0c058215c04ad820cc08)) [(0x4a80727b74636b548136953a108b251609bb68725012543132640, (packedPaletteRows 17 0x15c009c0826022a90154409a0855022a8045300988844421e120704298094304258114a40))] [exclude, exclude, exclude, color 0x4075a4285a918b589362510179ba60572a869b0312143632840, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x739686797b451206b104587b38490836825a956212531038270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa243508256b167a9897bb314a06538ab94b986277812364034210, (packedPaletteRows 13 0x15c009c105600ae82032403901044106180b090880a4b0095480aa02)) [(0x0a547726b18143b8639b238970965807668724955612413032410, (packedPaletteRows 14 0x2b8015500aa4055102a8213408aa0124a01e2417090b6085b00a94814a02))] [exclude, exclude, exclude, exclude, color 0xb129678a63564846538407b73a897a9a8732504015214523610, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9473567684861907b3470359259aa8348524624121216035870, exclude, color 0x8741996562271a54a5162933586805938546a4a021384039120, exclude, color 0x5a8324517661897a84963528576750249763897013214024a10, exclude, exclude, exclude, color 0x045b779a692345578a3106bb6a16073a8157986212345031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x436185877b9971b46b5a2450a259806576b751288931263023140, (packedPaletteRows 18 0x1340098204c041d202688154083a015c48022093050a8244c11260854c4066045300a94814a02)) [(0x36718935497025946798a258b586387a624b6a795601432021430, (packedPaletteRows 14 0x2f0115410198024a0064053108988254242e090104476045b00ad4808a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5376146845b542937ab68b421905a926a79318a102123036540, color 0x8352745a960981354a8564763a7279a82784994101234026130, exclude, exclude, exclude, color 0x3524aa37959174a8964829675a0657276913515801312026340, exclude, color 0x7542476835593ab919a423a69705b72617845ab101234028130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3841495760a3852a157235189075627a654898601432721430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084a979561713a8055475b8935ba6b87098614b32612324034150, (packedPaletteRows 13 0x15a007a8045021a501520278843c40921203044a6203b042d8106a40)) [(0x093488a77b5351a945275b60b9658a0b964892711612431032450, (packedPaletteRows 17 0x178087a40150412600d202888844411a204704838221c10aa028ec1036041b00a94816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09437465568742b538046692837b0925a879186112321035740, exclude, exclude, exclude, exclude, color 0x432b7b8a7656ab710a3588916224766853a4b56013825023410, exclude, color 0x4185a269710976b074ba17369530a669374b556212534034210, exclude, exclude, color 0xa73504828778961a6405392962a357063a54884121314065720, exclude, exclude, color 0x486519787a0b59727406893a860679a96841556321534034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x810a32817495908b656920a34ba67076537b69189a41342732140, (packedPaletteRows 18 0x2340118208c042d101a821530059205480ae24051025860342416090b04226082b0215804aa02)) [(0x376679845a241868a6a45083b945a0756283a1971521213037240, (packedPaletteRows 20 0x3c105e0226a00f4807a044cc016500d20298904c442e211310448605c12020895014b6083302198056a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3625938599b8a37a2478b3b581276508a47949101254021a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b7634889658092a467198034b7691056725b769012153a13240, (packedPaletteRows 13 0x159005c2026082b02158082a013ca016180b04846805b102d820ec08)) [(0x5268a73975640972a68b1940389476105673a856ba12153013240, (packedPaletteRows 15 0x2e020a805530089402490122815120a88854422a20890c036805b102d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42773014569a8354a9bb37085a970ab8b982a58113452021470, exclude, color 0x834a3699750716ab657409b6229a537095b5756121234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19574039a782865b9834b79068ab10a78874b29a5632164014230, (packedPaletteRows 12 0xbc100e040700454406a0454a02a180709056802b0415810ac02)) [(0x8372a5466a57239b480a69455397690871657248491213401a230, (packedPaletteRows 17 0x11c00bc100604230107480a9805c482a2115104a8813c30020a03012b6805b042d8116c02)), (0x694a837575b031815647b09a398a7b95828174b55021234624130, (packedPaletteRows 15 0x36041b010d8020a204d00a26015280a90144482e208909008221404ad8214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x439a8155824ab7a13607875a49067582517399a201243731240, exclude, exclude, exclude, exclude, exclude, color 0x3a464799871934ab51268253a750677612859b7002431612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284b93a95735a1616b67084239a58560948127950501234624130, (packedPaletteRows 17 0x58088a403d102e500f240b9014c4812204f0c0a8483c121e088d012b6203b04298116c02)) [(0xa657849382019761ba4280533895a0657547218ab731264024130, (packedPaletteRows 10 0x1b800d4086a013ca0164051120888224240a0912c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x74386982029ab6a9830a947674b05628b6a31651412b3031240, color 0x436b027869408a98508575796307568516b247b121234541230, exclude, color 0x359736820493986147058a71860756426817986251234041230, exclude, exclude, exclude, exclude, exclude, color 0x83705ba62068344769785328aba870657b1a256141235021430, exclude, exclude, color 0x78ab2692416a65a04937523698570646795b889101324547120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365714767ba45a20986ab02913a942b056793b762812341031540, (packedPaletteRows 9 0x178103c0435201a810b28059014448121817014)) [(0xb98640797656a832458b145890392ab06572b593a712321031640, (packedPaletteRows 13 0xb820bc081e0212a0093007940448092240311048843c3006120d042)), (0x3425a48675b179a0396280b9a2596b40567b93856812341015340, (packedPaletteRows 14 0xf4015900aa8025201e5005202a89054422a209510288480c142e0851014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45735689367a158932184a9a89766a431098636020152412054, exclude, color 0x789309b4a330491569a275164528057627a6ba8512341612340, exclude, exclude, exclude, color 0xa45308a9a763789427445827691a56078971619021312625340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42591074a9b3850a175683026969705679b36845b612413832410, (packedPaletteRows 6 0x1f04154802a012ca0221211014)) [(0x2a35b73947870846994808426584a601919265375613512012340, (packedPaletteRows 15 0x5e402aa015480aa085500ae600f240b8a05c482e2217108b8825c409e090f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x62350a64564782b7858394047b8b97938756a7911241a035210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53790266740865438b57ab3512b947a86a824b3142123017650, exclude, exclude, exclude, exclude, exclude, color 0x5243065759679381b092a8464aa70b487625197132431012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0849137835797b64a265a680b41a3608b7a619245821432021730, (packedPaletteRows 13 0x178083a404d1022811140249400c442e21130c098284c12260895014)) [(0x0374681b95329a846a731083b3695450a8541ab65621852021430, (packedPaletteRows 12 0xac105e0226901740869803ca01e480f20268903441261205042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x72940a3498824a5369809a735179a4088576256131752021430, exclude, exclude, exclude, exclude, color 0x5a8742ab4685371a927397395a9840498231a36012351012450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x50948b6473b50a2b617566a1588b404756128a6321a32721430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a854893376175ab3769b083273a69687746a1955621524024130, (packedPaletteRows 7 0x5e0812a01541019204480ae2409110)) [(0x08253ba1a7918659877a69b0b9582407562b75985631236024130, (packedPaletteRows 9 0xf8108a4054a00e2109104a8605c12060849014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb95174a35a69133ab67054912a0548a73692425102627467310, exclude, color 0x3b4073896506432656910858a59756874879275121432921430, exclude, exclude, exclude, exclude, color 0x03573819549a265149670687a3a058851a97279421432021530, exclude, exclude, exclude, color 0x042a99741865791246730a7b52b0796b5149a56331256024130, color 0x02b93655933982a5742718078b25607578b6986141364041320, color 0x179342ba638205976601947571089a2b7156856432b56014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85361747562b03ab75291038a36940657952b8767b41342821540, (packedPaletteRows 11 0x46082301154089a010cc00e405712018840c409a1813042)) [(0x2b933467540a8135a8748092a79b607561827ab58651312027340, (packedPaletteRows 13 0x13a002c1035201288174101a014cc01a501324099011c40921809048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6494b36b3928a58a957605b8260548231a8b4a8102321541360, exclude, exclude, color 0x1ba742488093b7348497ab578a5418951b7a256023512012340, exclude, color 0x524a637b6209bab7a0857796530756ab1794296131432521430, exclude, color 0x4a97658a09462a8827093361980756795842a65131412027430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x92451476256803794a583806769a105a938791526a12143032540,
    color 0x3764a0591560254698873649284a657a09187235a412129037160,
    color 0xa34723689a62015935670974584785a8076854626511239024130,
    color 0x482753a163a3016581962a69479857a98a7948255601732024130,
    color 0x026937985748245397a44810a745aa60539815626511362021340,
    color 0x0355736868a8a76452652970a8193709a94a17264911432021530,
    color 0x45961785819307a255084a6973a96a6879a274132612324034150,
    color 0x5738462a65718634972098459843714933a19547a702615012680,
    color 0x42865037654729563a98834170971a80945574a93a11623021680,
    color 0x483930476752a89751079a862a593a60598165725611238024130,
    color 0x5a09812a66378947a42697509846530a447325180412137532160,
    color 0x293a476453016a98590768a2a9835708548a26795611234024130,
    color 0x0438278a83993a216495a593706a7987056276485611214047230,
    color 0x0394487a35729653a8797a2160568a07562a85495611432021430,
    color 0x9574137848932a04526586a9573a860758a21967a001432621430,
    color 0x73a930548a6286965104795a9a4834a0828917565611235024130,
    color 0x0987768566a3914a54347250912a54089235a9785812613032610,
    color 0x05834148519a786a79326095689a4560776195389a21342032140,
    color 0x4728046598a30a925638859367793a6a710269845612514014230,
    color 0x6a25048157843269a9757036154a787093657218a912143038240,
    color 0x5845931a79632670426527a867a89865919784a6a401432021530,
    color 0x24496352a68079385790847175a9480a53817a6256123a1012340,
    color 0x4365329726a1864a849470825721a78361683a958901519057320,
    color 0x895378357672a144592a4360783699a58a2165891601612023570,
    color 0x83082797aa0563437929a687659a1159071694855642418012430,
    share 0x479045a38056a39ba6268751739a88b4058a62796912731012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2180] treecertify1060_2180 (by decide +kernel)

private def treecertify1060_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x085172a8b4a743b91695390a48b6593b605a298b5612142032140, (packedPaletteRows 14 0x22900f4408a083c5012210f0c098423c141e090f04478211c04ad8116a40)) [(0x0246389a718a85276974170335a69495a08b874a5612351031420, (packedPaletteRows 13 0x158402a8015022e804d20288904442121097042b8095b10298116a40)), (0x013a472598b28b60447bba953578989a730649a75612531031420, (packedPaletteRows 14 0x2b40034801a0835009e601528029203c50122405048880a3404ad8810a40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x42365987611047b88979b46378658b97a793856012132032140, exclude, color 0x6a783561474519287489a2967358460738a769a012351036820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x429671a838a0a423ba87b7969b6478792731968a5601341021340, (packedPaletteRows 14 0xb80174102a0415008e5017110082844052e024ac4056042b00894806a02)) [(0x81236ab49487469836790765b9572270853871a44a51321021360, (packedPaletteRows 15 0x46082301155009a401cc01640551200888544226109704896041300ad4816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x75928814454362b359860617b94657356798aab102213037410, color 0x432566798307584b8b3a7b373a8225a88b46565101421021430, exclude, exclude, exclude, color 0x5ab482a293915bb4905769748275488379ba41a301321047320, exclude, color 0x217435a94732b5b510b8a79841a87948a379556801325024310, exclude, exclude, exclude, exclude, exclude, color 0x420585394a3946a86587079a1825763698a246a101324725310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90784147b65359a826352806a5146b9077b329455021293137480, (packedPaletteRows 13 0x11a00ba40550222500312018820c40ae180908438285300a94816a02)) [(0xa86187949ba350b1469b2506b1a0385274b35a985021436238410, (packedPaletteRows 19 0x57002b04158044c013d4022901140879804ca01e280d12078814c210e0905012762033009d480ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7388549a644b027959693956645718137685b20021273138490, exclude, exclude, color 0x305446bab81b8a569688a0352778210673a4160212453132450, color 0x4076947764398a8a53806a52652807283a64150112193237490, exclude, exclude, color 0x2950059837374a857a44062a7b65740882a9794131231821530, exclude, color 0x499656761513402aa84058a70584962b5498770312713236410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428a50599727036185648a83972b7659039a14571621134034520, (packedPaletteRows 16 0xad005e010a8215300a9403c902e2097084b8225c051a0256c40b6044300ad4816a02)) [(0x428a59576797038ba5b4028391607a89639614571621134034520, (packedPaletteRows 14 0x2b4005480ba0815021a5015202988844421e0917014b8095302218056a02)), (0x09324147b89782306a8b596578a396740476b9535621561031420, (packedPaletteRows 13 0x35009a0414a00620570c0b8423c1422029101236045300a14814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0697558426732a59a4023768367598a4819568a121134034520, exclude, exclude, exclude, exclude, color 0x2b40796569365a188a30795a4267540898a420a131251729630, exclude, exclude, color 0x53268946b08719418329b72471645b32687b9a9007253153601, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413a76533a88b1698a0475b281729473875248a65601625024310, (packedPaletteRows 10 0x2b40098087a0134c026240d108282204050d8056a02)) [(0x426391388b478b9ab90756b74a150473868917549521126064320, (packedPaletteRows 13 0x7a00ac1015200a810728079201c8082221710858420414298054a02)), (0x40210619b438a59a7557809a5712805763597a247b31324824310, (packedPaletteRows 15 0x4e021aa01748069805ca01a240d108688144302e10910488821130219804ca02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x326a00598b89476940576b548a450858a93144a121326165320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54723ba8ab4785a6462b867307546821548b769103251021430, color 0x8054a484b30796b06587289625064737561246b131321725380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017985baa6b23467969345607489a380759b91875621281021340, (packedPaletteRows 9 0x1548048881c210a0a05048b8215c04ada006c40)) [(0x09581489437a27b3869ab47028a54370a5971b9a5631251021340, (packedPaletteRows 9 0x158409a405d04268109280a92034482e0294c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8b5026054602a45b976a347a15647580a98759a112143736820, color 0x6389305497507a687a4048224a7385a697546a7121231621530, color 0x0379658685156a07a4779a88329b8a305a196b9221136032570, color 0x0658489a964237a89a67a50946380759217965613124a021340, exclude, exclude, color 0x725168a5479743a439076613588046534921838032152612470, exclude, exclude, color 0x06478a574539069837a628274a3a597029a8556131246021340, color 0x30068a554b84b93a46975022a9b5b57806468ab121231821430, exclude, exclude, color 0x452632b8798796564168aa0871375b4994a5779012106312403, exclude, color 0x144a9571603714a7495b82b8798923a0b652776082165285140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4213098b8401752917b698ba46645980956ba285631352024310, (packedPaletteRows 13 0x158208c04560112820940299011c40ae180d084780a3c049d810ac02)) [(0x26a9184a8740175b537509a4856306a84473592a5631267024310, (packedPaletteRows 13 0x178202c0435201a804330089400c48062107084a8245b40258116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x01498517b8b79383a4970a58b1958a273b45856321254024310, exclude, color 0x482254b9a41587b919b7819aa0789237b9a2556031385024310, exclude, color 0x024b8573766a7264a909a14ba70b96659432b56131352024310, exclude, exclude, exclude, exclude, color 0x620549b3799a08156407591727a569b845326a0831324624310, exclude, color 0x289347b76405b7a0268a94166059744ba692756131352024310, exclude, color 0x25a09968187567a09467418989540748b762a56331256024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06391b79348579ba73240ab58a239750882ab5395641251021340, (packedPaletteRows 13 0x15820bc040d401a900d4406a0835021a805120218812430120914c02)) [(0x07296a357183a0687124b7a5b79493850b39652a5641652024310, (packedPaletteRows 15 0x56022f00434407a011ca0064817202889034441a210908418245c10a18816c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0738196368a257b782904a5b699b06125693856341251021340, exclude, exclude, exclude, color 0x0128a973859ab712b70758b14905baa34b52856341352024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039715a6a8b26b593847b730436875807a66ab897921921021a30, (packedPaletteRows 9 0x35004a044ca0122103102584214120a088b014)) [(0x08377561ba6569b43a4b23076348a18940695a844921592021570, (packedPaletteRows 11 0x56081ea0114808a081cc00e404f12078842c302e1085050)), (0x0168854253496537274b37044389a273809b9186a921651061250, (packedPaletteRows 7 0x4d102e405112088884c302e0847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0987624b53653a71349480973658890b29347a9112762082160, exclude, exclude, exclude, color 0x72513864575783689164aa93568a76403a218b6042132012750, exclude, color 0x048859436a63b42466a02a3b1517350951a84b9921852021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x048317a59ba5a9b34a487540b98260578351762a6b21321021340, (packedPaletteRows 7 0x46801e821128089015c4226108b048)) [(0x0b39175646785943b648574aa962605787315a269b21321021340, (packedPaletteRows 11 0x6102ea0094808a205d042e804728089204430220911042)), (0xb1a0645386443028997a04755ba2605783a781627821361b21340, (packedPaletteRows 9 0x178409c105e012f0051480a9404c481a2109048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09134a65b8738146477580571b62805768576394ab21324025310, (packedPaletteRows 8 0x6c1025402690134109a045ca00e1817084)) [(0x0417637486a38a5291ab80745b1950467b8a35745621352024310, (packedPaletteRows 14 0x2f005148069805c809a240d11068844c411a20470c088424c112e0853014)), (0x0194386b6b57109b392745a591b89746047365895621582024310, (packedPaletteRows 13 0x17820ac04550212804730079201c502a2107104786044211e0905012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30109a698421953a6757807981628057685236a4ba41324528310, (packedPaletteRows 8 0x7c0435201a501312098884c412620490c0)) [(0x08a31795628a437679460975986b95a023219a575641351021340, (packedPaletteRows 14 0x2b40178048a40151022820f4088a0114901a2417104b84214122e0897014)), (0x01927b658a83719b764a02859a6395a08238a9575641254024310, (packedPaletteRows 9 0x15840bc10352006810d28078841c410e1089012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8163926a0483a740865957a254086736571944a721321051320, exclude, exclude, exclude, color 0x5b0a2b37041698a07858b49a74092612a57944a23153195b230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x921344675463890a89058a8a61560a549579a2637512312032410,
    color 0x07659837a96234a084a58a973216594a760754926511238021430,
    color 0x4207a9438699314a2a51576062985657837a65841801321576320,
    color 0x0273545664776810359789a42a99a8520a368957481132402a310,
    color 0x47295341857601a93a9798186a72a895737a85245601324024310,
    color 0x89243948786306a795a705645a10a642827a53895611329024310,
    color 0x914a3a2965707495780675729584502a886a51242831321041370,
    color 0x08a5743946338726a6952904a218593180775a9856112a6021340,
    color 0x712aa381475890a956067564a51209674895742a5631328024310,
    color 0x049a1589557362476436089876aa376096214a978421251031250,
    color 0x372a8446897130a659095824a7680a754a9843275611329024310,
    color 0x0a28379468784791345a56029348a7654082a654a911231026730,
    color 0x8247398aa5920a31895607454766a047973485965611325024310,
    color 0x953803a7695807913729561a245a4872027846a956413a6024310,
    color 0x02364957a48493697a578085912280576738a6546a11324028310,
    color 0x43a66a19570915497808261867a35068782a74355921432032410,
    color 0x724a836490385a7a59860924961904a6739a67245611328024310,
    color 0x287967983560673a49a3560183a4540578a4a298a512142012760,
    color 0x0830431994aa921581a6578085a7605766798a347621324524310,
    color 0x74432057a85083a945788a4696539a67096283176512192012340,
    color 0x547540866290398275879a386a1a97850973a1641621134034520,
    color 0x8316629a957125aa94367957a16740685257983a4801283037210,
    color 0x92504146a1a06936570587891a578052626a3584a731324824310,
    color 0x831096347085a7697326a4a274969583075138295641251021340,
    color 0x10831a64334096aa540875976517805265a769844621324527310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2192] treecertify1060_2192 (by decide +kernel)

private def treecertify1060_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01463485a922a70b593857499731889a7307685a5621214034210, (packedPaletteRows 10 0x2f040f402698034a01a481712088421c04ad820ec08)) [(0x063b471898229aba5638b465174a849056a8a6395621213034210, (packedPaletteRows 15 0x5e802b04018107a8035021e6013280b9013c501e240f110788224212d820ec08)), (0x07364928b4118b0a5738b4a9279a549b5a08a9365612123034120, (packedPaletteRows 10 0x2b040f4807a203d041e804d30069403490262416c10))] [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x028745689a943759437102637aa58b094698aba121382032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32465174498b5a8ab60783a48265797657831b265601123023140, (packedPaletteRows 13 0x15820ba2034a02e480f202a89004142e0913044980a230229804aa02)) [(0x3246a137498b89aab9076b3482547976878b16295601123023140, (packedPaletteRows 11 0x1e009e8049280b9204442020a17048b8223b0415810aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43857b8863a2b79350679537b53629582968b65101124024130, exclude, color 0x079846b42a3850a39a39b951a626a06b5249856181463032410, exclude, color 0x21795863672ab67a8395659ab864707a935b28b031512023710, exclude, exclude, exclude, color 0x234a54a9a68997a087624738258579652783a56101136032140, exclude, color 0x3a721944390856a956853a7589974284b6a2956201613023410, color 0x0387769493284aa9180769a2373809624a89556141726023410, exclude, color 0x566817b53a7972a039548a916b46279b3a25687201513036210, color 0x3524648ba67998702735487a457a866a31528561012a3023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a473981b2927b0857489b766383968a017b84935621124034120, (packedPaletteRows 12 0xae0055402a90154106a045500a62409090b8421c112d8054a02)) [(0x473a59146a2057839680275316bb8076a278654b5621413032410, (packedPaletteRows 14 0x2b40178049a803d02266015240a9014c50262213104988134242e1086c02)), (0x0938417aba278b439627b096619a5b70848279a35621413032410, (packedPaletteRows 7 0x56011a811130089403c120a0296c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x039476168575358487093a59894706174698556221123034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3276b1394670a84a9b8b329a176b2689774928b65601413023410, (packedPaletteRows 11 0x1e00a28205408494054482e108104478212b02158048a02)) [(0x3296213848ab749ab77a989a16208a76287694a35601413023410, (packedPaletteRows 12 0xba2015009a5017240b8a05c142e0901044b8212b02158044a02)), (0x3286b1344a50987a5b7b3a9a582b2975884725b65601413023410, (packedPaletteRows 13 0x138083c010d400a820d300694034902a2403108b84204111d8052a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0678496247953073ab86aa53873975808296356121152032140, color 0x41267a97980854a9885329a3768579237469a56301412023410, exclude, exclude, exclude, color 0x285a7434360679a86328a6798593a7869a52756101142023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7463814530959a2b86218b94067483529867449201512736510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71845a788b95370309ab42b49189b42a72a4b5936021513234510, (packedPaletteRows 14 0x1f010f8020a0854c02a2113104884844212e09010146608330219804ca02)) [(0x769035464b825708b8719335a89169280948276aa021354134250, (packedPaletteRows 15 0x5e041f010f8046a4015101a820d40899015c44121217050b80a5c04a98106a02)), (0x815a75984659730b340725798a606172823a14896021364234150, (packedPaletteRows 10 0x2b4009480a9404c9016211304446082b0229804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3067815a4989a0524795319a7b9782505837ab0421314234810, exclude, exclude, exclude, color 0x8139a4ba97753248ab979b124792b05ba478360021513234510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2841673635069539a84902773b84b02983549319b21561042560, (packedPaletteRows 14 0x2b80158107c04560106a00540818905c41221217084b8225c0522024ed00)) [(0x9a461b98283507273608b496b5138870b95465373021214574210, (packedPaletteRows 11 0x5700270413808aa8055202a8815410aa0455009a5017048)), (0x043a87513b792407462893466574819b570b19575621853023140, (packedPaletteRows 12 0x6a0444c02a501324088814c122e0845014b8095340298214c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073691b854a95258382ba6175a88976b5a2683795641413023410, (packedPaletteRows 14 0x30201804ac014d401e900f410b9405480a6241310838482410ad8116c02)) [(0x2b8615968a49045680934b73a820973863a219655641125023140, (packedPaletteRows 17 0x17c007c0416012ea0174807a041d00aa4807202a8a054141e091504488093b040d810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x832a5672083697a2097457369a4908735479656141185034120, color 0x8a71976a2485457695840ba269b867928617a56041125023140, exclude, color 0x093a77894280658963a871a6286a9032a697856141423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa738a637b0197021ba87361a90346728ba67356441862023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06473546579235974b861730b3987a80469931b41921521028570, (packedPaletteRows 14 0x2f01158046a4045041a810924038901c41221215084282414112a0291012)) [(0x039845b3b9656b764986713073862270839a58941921521028560, (packedPaletteRows 11 0x254012601520248a02442122095102b8485c212a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x19b9782a4531048ab45794573670ab582798b5b032231a17240, exclude, exclude, exclude, exclude, color 0xa756923b5980b87043176968a4405378864322b112692081590, exclude, exclude, exclude, color 0x935035463b8717984b670287b5a01523718b556421826023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a745b8b6457b664a36108473a287a0b83451291921521028560, (packedPaletteRows 12 0xad004d402690134403a084500aa404910848821c240e0a07014)) [(0x0b3875196944850a48963b5213927483053426788921516026410, (packedPaletteRows 12 0xac103d401a9017440ba013cc00e500f12078883c42260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1283a364673925b786b7431a7b7215684b97256050054124031, exclude, exclude, exclude, exclude, color 0x4a1737b68a64b5a8031b776b2987a638b642a56021423023410, exclude, color 0x0789517a899634886507a13827a40953a647269421615025410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087318b5b9424a9647a057953a849380b37ab4595621512023410, (packedPaletteRows 9 0x35008a013ca01a2403108a8481410aa0287012)) [(0x08973415a5874a0498b9621296565a98028647955631213023410, (packedPaletteRows 12 0xaa403d10228105202b8881c40aa120f050782434112e0297012)), (0x0313489786ba7907419675b583669a3b027b65835621582023410, (packedPaletteRows 15 0x5e0212a0154404980549012281710848822440a61211084a82854120a0853012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03821a6a94760b56289375a725b79b5a0936172a5641143023140, (packedPaletteRows 13 0x17820ac041d2022601128089204480a6204d09068422412260845014)) [(0x9b32a77842690456037b681b987803b4967389b25641216023410, (packedPaletteRows 13 0x138208c020d022a6007280a8a054482a2203108a88254409e1085048)), (0x07631893a429a859289650b763839085aa2815635641142023140, (packedPaletteRows 10 0x2f01158027a403d101e82174087a0134a02e2109048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x085a38349a84267246627a407945a370598a67535611152023140,
    color 0x723348a149595646a7a085678963a238915786235601127023140,
    color 0x4632807939585a4a250983677a27a6802952786a5611413023410,
    color 0x078854934392645a27728a9a16739a78063a78955611462023410,
    color 0x432a60a9978067457358498917a276580689432a5a11423023610,
    color 0x4921536985472695a0183978a162a7985378a4525601473023410,
    color 0x083a79684a92740a41324a856594a975680853695611263023140,
    color 0x214507696a898a847a5340398528013699371a525641267023140,
    color 0x052514674439068a76895289a26375680a3918749a21134035120,
    color 0x023249867954849a7a8540a84766703a215786235631165023140,
    color 0x04937a8647525a4a51329068683978739059756a5611642023140,
    color 0x099a74534352a76a788361905a832079568249575611426023410,
    color 0x05a91374945892a64986a0721854708652a865495631213023410,
    color 0x027314a837a59a962750689813765740a8a645235641812023410,
    color 0x374510826897558609374a761a46a95029258436a421413032510,
    color 0x0817494a872586a7925a3089756a5079623961a75631142023140,
    color 0x56952438347016a7a98076536795849067a82794a812213014250,
    color 0x25721a493a64780a8667839594652859a83917a25601143023140,
    color 0x76a3574935701434829026488a685069a2a968756912312015340,
    color 0x342713846588950496a7329215775a968a8769455601213023410,
    color 0x5483108a93607954392756a6138789a4047a56286521612023410,
    color 0x681794758426794a2a489039a58856a97a2791565601152023140,
    color 0x62193839a7490a57037458275a68067599a815265641123023140,
    color 0x8510633a96974a79728a50985720957a323748565641216023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2240] treecertify1060_2240 (by decide +kernel)

private def treecertify1060_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x082b437a4711a8969a75493038962270b6a96a785631124024130, (packedPaletteRows 6 0x2b1011480b9804c80958216c08)) [(0x0829436b4a11976a9575403b3869a27b90a6ba295631124024130, (packedPaletteRows 14 0x2f10158208a80452022880f4108a015ca02a240f09068095320158204c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x413653378989b5b979078432869751a6a4562560212a4024130, color 0x5b640824a737518740836b4a286b752a74a91a1102123536780, color 0x3179467853263a4972918a539b80a4566a275560412a1021430, exclude, color 0x47219b354881987a034b787b392987a5ba95856031124024130, exclude, exclude, exclude, exclude, color 0x7393ba4a511679ab5b5963049309468264b5a56221175024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x496a0a974130b892566784b289b27387a60b56a95021134734120, (packedPaletteRows 6 0x26003240186034240d880cc08)) [(0x7a5902461463895b97107692238b7345708846b55821631031420, (packedPaletteRows 12 0xae005e082aa015480aa2055042a8115402990124302d820ac08)), (0x3079480851a3b572567629b069b28ab7698b94655021135634120, (packedPaletteRows 14 0xf01078044a800c9012220910848820c302a109501478095310118208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x01465889362a0474376a159647957680a87597a221351039240, color 0xb58947194623a988013674236a7a548937852630512410215b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0438b8a9315859b37a4516a48059a270b45654297921321021380, (packedPaletteRows 12 0xac105d4012900d40299401c80ae2417110b8844c2122090d042)) [(0x0b67974a41842a38539b1583b07ab28079a825795631421021430, (packedPaletteRows 9 0x158809a805d009a600d28069203480a62109042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x038785a374954a3874a169750497812a2a96359621523021870, exclude, exclude, exclude, color 0x0747808319608aa4615a7699a468472024378b93219216213a0, exclude, exclude, exclude, exclude, exclude, color 0x073479643b2768b9a83b0a338a8a67029b24756121461021430, color 0x418059851b253439b90283ba79b749012948556731872021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b34479158aa84b039732a9672a898964576952b5631281021430, (packedPaletteRows 12 0xac2006012ea003480ba0435009a404912018483c122a0895042)) [(0x4817a74389b036a94296b067651389085b17b62a5621432021430, (packedPaletteRows 9 0x155003a404500865015120b88854422a2093014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x03a367147885966797a932598a895a209a47856421451021430, exclude, color 0x01845697844705693a8368367a75a19029a8756321452021430, exclude, color 0x0a77b48a725b9389a105838b5a25870a9284756431421021430, exclude, exclude, color 0x437046b8143ab76931a30a53722086477a26b56821b81021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b54893451285a697729ab098a3ba709168ba945631234024130, (packedPaletteRows 12 0xbd00560112a00f410b98014901a240f090782814120a084f012)) [(0x0ab346934711879895283b506798375086998a545621172024130, (packedPaletteRows 12 0xbd0025402a9015410aa0424c02e5017240b9012442122085012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4165897398834a3967319a873620a6b89b47656021421021430, exclude, color 0x271485374861957809465a86374965876579256031132024130, exclude, exclude, exclude, exclude, color 0x80747873951436a26598012346a996587a6546a201432128730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4137a5469236a04897903817b5728089756746955621a21031420, (packedPaletteRows 9 0x9820bc042601268217408390154442a2117048)) [(0x41b8845a7908325659039a872957a370915739b45621b24034120, (packedPaletteRows 8 0xbd003d00ae601528068904442222095084)), (0x41376a99a234506895a05817b5728084596798a35621321031420, (packedPaletteRows 12 0x4d0026082b02178086a805d021a600d12068844c242e0915014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x482753413a8209a543966a1873a86977569976855601421021430,
    color 0x5a763681a29928407894063581846407639357a47421125035a20,
    color 0x3127594a4684083698937a356835a2a8579956285601421021430,
    color 0x09764581287582906a73a641356474679a0a42398921351034250,
    color 0x4621776738a5391a95809346385922a8975945875601124024130,
    color 0x6308520954113897a74a02748689a354a8209645a721136562130,
    color 0x097843a846935073a7a549362985a728590625875611124024130,
    color 0x263589a4730a648a767920659a137087a914572a5611432021430,
    color 0x01973954838690a6487a8512a326782a64027a565641531021430,
    color 0x0445a3719688293573a497a0367356a5694086456821721021430,
    color 0x0738964a4164359078a315a7369586285a0785295621421021430,
    color 0x07a8497843523a4893a55360698a7920a57729685611421021430,
    color 0x07683471489315a8a9756039a958792a7084958a5621124024130,
    color 0x93658a447405263a797a2058386570276a9248965611831021430,
    color 0x0a8939481172603a36386579653a8729650257a45641124024130,
    color 0x748943a935137850a657182679a218698252964a5601a37021430,
    color 0x4683789679550213aa959430177a805639a357461a21124046520,
    color 0x13744759a83385604673261aa568282a6972a9755601481021430,
    color 0x156758983a1a025743067453946a8380619734924921482026150,
    color 0x4953256a4876a318697204586718415762a374569a01310207382,
    color 0x83489674220a91765a749053a91560749583758a5612213034210,
    color 0x1205373a9906a8537a687913a5372296870897455641421021430,
    color 0x670391368928a547a6301856a92732847098957a5641521021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2306] treecertify1060_2306 (by decide +kernel)

private def treecertify1060_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x32b76a94a98143687a93021569b842a82b797b585610645012340, (packedPaletteRows 11 0x1e200a804f30068843440820a0304818222b202d8210c08)) [(0x7a3538796140426158a949563a627491a872ba78b810623023140, (packedPaletteRows 12 0x7c403e08269009410aa042cc02650071029842041411880ac10)), (0x27948b2976a31a864b4a0a14b76547ba295129565630391012340, (packedPaletteRows 15 0x5e080b02058088a803d008e2811120888844422220470c00828432021820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x21a8359476192568a07493a358477a85a576856430219013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41a8395235bb849a8b0178a59b4a778ab69ba2135620293013240, (packedPaletteRows 14 0x1310098204c081d4006810d402690134409e1081050682134048d900ec10)) [(0x41593746a85b683a390b3641874a97b5a21965785620271014230, (packedPaletteRows 16 0x8c042600ae880730099405c500e2105102684204142e091704286402b04158112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87392b296435ab4562a596a937a70b17ba94656014132012430, color 0x2475687483a945a08a36296b7831678312a756511024a023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a5a1436620a5489b0637584b289271415b937ab410523723160, (packedPaletteRows 14 0x1f040f8089a804d20268209408692034502a241510868241b04298110c02)) [(0x214b689360a32549b779045ba6739571645961728710234526130, (packedPaletteRows 7 0x16022a811730009205c80aa2106c40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4965b778824613ba651b91735b65043954a7828013732045610, exclude, exclude, exclude, exclude, exclude, color 0x7353496b4206b9a5621957ab8a739a7b92a5606140231721430, exclude, exclude, color 0x8453a6a7a742471693740762b90b5a93b45612b112623093570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4372146b654038b5a6a7a7b8122573657468ab759b10231021430, (packedPaletteRows 8 0x4c101d202a8211202a8885c21020a15014)) [(0x29a834663540735a874b1a78928ba56574642795b510231021430, (packedPaletteRows 11 0x36200b01135006a4045022a501520218881c42061201050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x25394b139474b862a0721899b72a475667934b8810351051320, color 0x956237168574838a90471293598a476579658a8210231041630, exclude, color 0x7b51573a89903b48a029417937ba5746ab9588b210231a21530, exclude, color 0x93b983a6076832a57180ab57ab69574665ba7b6210231751230, exclude, exclude, color 0x967325a8544a8645702847981465793528a7656130612012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2819a94b87a341679758016b5865a965747586b9563043b012430, (packedPaletteRows 13 0x5a002c4016040b0055500ba400c808e2815120a88854408e1801050)) [(0x71988652934a3b7486a90152763a9b65945967185620831012430, (packedPaletteRows 13 0xf8204c015510128045280a9201c422a1805084082854112a0857014)), (0x253778b95b61b786a465096a23624a498839245bb810315012760, (packedPaletteRows 9 0x98205a081cc00e500f12078810414060883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46193ab23b7078694a84b8918b763965771982b65620132012430, (packedPaletteRows 7 0x26802b04098023a803c40820a17014)) [(0x412982a378401635965b795aa2938ba78985b6425630415012430, (packedPaletteRows 12 0xac040d02068051300294044481e221708408285c112e028f012)), (0x471b3a8236a01864ba87b6798a4b7983a67b32a85620142012340, (packedPaletteRows 7 0x26200ea00320238904c21020a17014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x874b8a51a9a29743b3795b07b837612a13b5765140582021340, exclude, exclude, color 0x12879494623a15a977a383a4674760687a52156052165014230, exclude, color 0x0288474ab99706159962a7b924a78b67a2b1856313641012340, exclude, exclude, exclude, exclude, exclude, color 0x59335846210b73a7b065a78b16479bb63598789120812725310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8943a2725366534ba802748974a68197537589a65610612012340, (packedPaletteRows 6 0x2f0413408a9805c482a2201050)) [(0x2847369a598b67219201b4796478594867842b155630531014230, (packedPaletteRows 12 0xac405520228215280b9201c422a1815090a84204142e0917044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1495b8871469325085467ab9617b89648b95356230613034210, color 0xa37746698405279ba86a3b942698ba4139b6454110723013780, exclude, exclude, exclude, color 0xa6947b21533a8784a034189b86247465783b69b120321061720, exclude, exclude, exclude, color 0x93a4a385186926504a8758159a54794897a3267720312024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b437a5361709648ab0691586529a2753a45b3275b10421723460, (packedPaletteRows 11 0x4608270057440ba08350212601520278903c42060855012)) [(0x467a5b936180b6485306a159a258327539b35a28b31042182a460, (packedPaletteRows 9 0x9a004c01350226804f30039403c901e4043042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8547833b1265a49a75798734196703263a974a9014218053610, exclude, color 0x2598863a5639ab9147b28874527540b632a796a013251071380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x207a984195626a58354b05619a1576b5a628979340213b13240, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3295749467804563a9a5a1879286981757213a866510342021340,
    color 0x2a4977a193640238758369a58a15635a773586916501642021340,
    color 0x7825674231909586a5a43987986a2671531978464a10423053120,
    color 0x487a5141a9312879680246597859a546723a75486930312025310,
    color 0x649535791340426158a453798a786a9278628674a710123023150,
    color 0x17372593a852a67654084369941a8a957896271a5640213013240,
    color 0x7236a878602451984961953a951465a843a546784910723023710,
    color 0x247686a1903987554690a576a869482a47954a181531317042360,
    color 0x2887642a37636a01959a0458179a6347456547294110231958230,
    color 0x4783a2598a4018a353a72608795646375523796a7910912612380,
    color 0x4a153986947087a43a357689815769a517286a155620642012340,
    color 0x2a8969434577a86452034789a875479259182a565610613013240,
    color 0x3779a34464105632690297588561967a39a438265810812a27410,
    share 0x1a58434b2427b58b72034879a91b689a62b8a3156590513013240 (packedPaletteRows 1 0xf820),
    share 0x45a273926a357142984a6928703a94898a367534b810716016520 (packedPaletteRows 0 0x0),
    color 0x845263443a6069725a57375a9865498a62a798147810213013250,
    color 0x158a473273469875aa494681982a4350771968325602651012340,
    color 0x364a28965a7079612554739aa92688156931574872104230431a0,
    color 0xa51367884322a5927a7843a13a698467091874655602165014230,
    color 0x678948a56042513a5626974a3a198576372a45989810412027510,
    color 0x1724542a804597398aa128768596a758969873155630341012340,
    color 0x37254837508497a659498a26a468576159a286375610312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2308] treecertify1060_2308 (by decide +kernel)

private def treecertify1060_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x097245934a172483ba98851079b6a18790a68a525631245021340, (packedPaletteRows 13 0x158203a404d0226804f240688144240e108f04868213404a99016c10)) [(0x02b53971a8484160567a457692b69a98670754a89621413023a10, (packedPaletteRows 11 0x46100ea005408598044900e220710288241b202d8806c10)), (0x41780b7789b25a946396b06a58987a38109659b15621245021340, (packedPaletteRows 12 0x4e0026202f021580438903c241e108505028245c0529880ec10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa1584653ba83473b8207386482765419ba7546702121302a580, exclude, color 0x6a4256790a358293b3589a75648ba6907b316b9121143046250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa43637914a501867ba8926b7b9527539098ba4355621614024310, (packedPaletteRows 11 0x56042b00894103980348082280712088485c12220290c02)) [(0x389ba73145801867b64025979652507966745b385621314024310, (packedPaletteRows 15 0x47000f10155008a0454c02e500d202a8a05448122215104a8815320298212c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0678a6b1782b75a9342319039a570486ab5689513b251021730, exclude, exclude, color 0x379097485b53b5a70a498a2b84b70229ba37556121315024310, color 0x0736878a5647a632350bab4349a308853b12774112245058160, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4139b6874208791a573750868a30846a9697425a5621215034210, (packedPaletteRows 16 0xac1026042ea01730069015c502a2417110b8825c409e108701438095b102d8206c02)) [(0x473a05489201587957178a5964a389a60b9a82345621237034210, (packedPaletteRows 12 0x4c025e009a810f402b9015c40861217042b8095b102d8214c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x39427941065785b07a6b8689780639a9368245612123b034210, exclude, exclude, exclude, color 0x9680457113702aa59874668547869524576895a321213934210, exclude, color 0xa4909635ba247b520375657947860163a1479b6121243031a50, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0468897537a7583a4a4b26308935117420592367b912619012480, (packedPaletteRows 6 0x2b040541069802ca022240f048)) [(0x04673a853ba258307945a6794bb3a18b2408b7657921625061830, (packedPaletteRows 11 0x560412a00b4804a0414500e240711018421412060295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5a347a394704b638265178052b6a708159b7a68821342021340, color 0x038856439b5b7674b26a350b7a1702395298ba9912815012860, exclude, exclude, exclude, exclude, color 0x09723a43a65391b4676942064a580943a4b7539821712072810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7293385869a6970a4b875412465140738a2319870501562421360, (packedPaletteRows 9 0xfa00bc105600aa805128068a01c4816120b012)) [(0x0693837b5141852a337b20a97b6495807a28b475564121a024310, (packedPaletteRows 14 0x2f10158026a8035201e810d40289804ca026405112088885c302e1217084)), (0xab6548a3b5104ab3926550689461068578963b217821342021340, (packedPaletteRows 7 0x1e202b0415804ac014d0222404b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084a7a33815186967b2540679b5b3870aa46b5385621512024310, (packedPaletteRows 12 0xbc023d400e9011408498024a01e2057084b8225410ae0285012)) [(0x0176a45538b9834258b857104658b076934719b26721342021350, (packedPaletteRows 12 0xaa805d042a600f240390154502a2415110a8825440a61813048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97332a5279249bb17084531ab38704565b8794a104321518720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x301b590876738a2b8194a7b0465708915a5724932912263534160, (packedPaletteRows 9 0xd8403c10560092810320268a02c481a1811090)) [(0x7a0349bb41608252563b45a99ba6a89b08459a365021315634210, (packedPaletteRows 13 0xfa007c203e081f020f8047c010d1022804130048820c301a1091012)), (0x4a59148620367548b99530b87ba2068173821796b712543032140, (packedPaletteRows 9 0x155009a083d022a804b28059010c48261205014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4b80455a378b14768862aa9615680763a172b29012243735140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x920a55456733840a96a7294146587916a13892767401382182350,
    color 0x5326458987117490a9031625896407538a6854297a21672038410,
    color 0x58273a59658a963a78204718465189a76397162a6401392021350,
    color 0x02796851496324a07a539817a545683a590a39865671642021340,
    color 0x065847a143731089a582a65774a378a60a9863545621215024310,
    color 0x81273499824350a93a0a9678456a0537175a38925661642021340,
    color 0x389579a181029a3a7602654864574856a285a3795641312024310,
    color 0x749a6735381302647a852950a84650596a125a978611342021340,
    color 0x7368085147942679a95aa0168358a760936a14875921423031420,
    color 0x4008349539aa5837627520196a419670896178258a71342521340,
    color 0x08654a374393a869a5824759a52379806297865a5611214024310,
    color 0xa2655943730598424a7860529a70736a9463871a8911812026350,
    color 0x3aa9824731047396598752a64659671a05296a817801342162340,
    color 0xa548587732620614584636704994707a985359a86912123013a20,
    color 0x1773346985a4a3906298658972a987351826157a5601a42021340,
    color 0x9829435a417136805678276a7498293743a746285601516024310,
    color 0x3687785541a1074a86a5203949608972693a24586921513023710,
    color 0x327947897166135a3614508928a68532785439765601924024310,
    color 0x24739a85980914667538702548a09783aa5321795612145032140,
    color 0x1239a736820a75497408579684969018aa5798315641325021340,
    color 0x1378985a7387a692945720144659654086a48329a401362521370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2312] treecertify1060_2312 (by decide +kernel)

private def treecertify1060_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x64252878a7403564b7451a29a7361b935843b9a89810132012560, (packedPaletteRows 13 0xdc006c4036082f00894084a0144a02a2117104288104112e028ac40)) [(0x26b54279a3408463b746198a397a1b687948ab72a710132012b30, (packedPaletteRows 15 0x16200f010d4806a0835021a804b30059402c9012210910208221b2015880ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a32955b71620a4957b35465b701748634612b4170243623150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49671ab4274563a6b8a795381a08a9b19648b7b310732021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x658ba49239a7038478125434a590574689a68b278910132715630, (packedPaletteRows 13 0x58806c101d02168057280a8a054482a208f0c078240c048d9010c08)) [(0x31594a3246bb487a867296873b5095318618479b5620716013420, (packedPaletteRows 10 0x2b0407802ba200d022660091204882041115900ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x20796b3527547889449b161389765408852b6a4130152812730, exclude, exclude, exclude, exclude, color 0x984623a76907482152973b9aba7368349781a56120461013420, exclude, color 0x624953373a748742968b57197a6504546a827a8110352026310, color 0x689832677039a761254437980574688496a272b510132415630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273648b8b390a165a9a294986a706745814a862bb710132428130, (packedPaletteRows 15 0x16081e900f4109a043d008e280912048841c302a1207048a80a4b100d810ac02)) [(0x238a4596b01687474b92831793bb58796897ba515630152012430, (packedPaletteRows 12 0xbc02160092a009300a920244112205309008225c05298810c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x89524671043576a633a98b16895918a6a89256b120243051240, exclude, exclude, exclude, exclude, exclude, color 0x5271893696349862a51b3958640758867ab29a0017132527630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7693148b95a46a0383a5596225ba70864578679aa410241721830, (packedPaletteRows 12 0x7c403e080b010d40899805ca02e1817090b842241212084b012)) [(0xb8623b47a65470a23145942159386086457ab7952510231718b30, (packedPaletteRows 15 0x36802f1017840bc105e012290114105a043480aa205309048242410a60295012)), (0x39b61b7896362a037ab42314547980864577289b4710291821630, (packedPaletteRows 9 0x78203c042d022e5017240a8902c4222120d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2358a87b54974b20146506859688016941794ba26913213023750 (packedPaletteRows 14 0x2f10155003a403d100e8055300b940244826211510478605c242e108f044) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x84757912569b483a5637a9a6076458569a432a4210213037510, color 0x0b753a396296742a43920536b1756408a54b9ab121163975420, color 0x34778a15794018a968923695085467523649a96210213537410, exclude, exclude, exclude, color 0x187745935204a63748ba569b2a8496a9b421756320791012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19633678b490893a78417b248a6b8467979a4b185620321014320, (packedPaletteRows 7 0xe0826810f402690114420e2041044)) [(0x9b34a9523591738814547a7a82405746847a68916820321015320, (packedPaletteRows 14 0x2704138089c025d402e90174107a045d00aa6007202a890544102088b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb474a53176289a72659a2534056478579a46169130231025730, exclude, color 0x37729584a6a3ab664799a1b50179ba456b37156120324014320, color 0x2877459b06946485628957134638793894257a3110532062410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x589346536290a14b2769781749306857474b8352a810312726510, (packedPaletteRows 9 0xb8202a204502126013280990124480e120d012)) [(0xa9546b7361278947b1267bb75360645384932851831023102a470, (packedPaletteRows 11 0x2e802b0115804ac014d04268109402598034481a2041044)), (0x75a297b690368a5b5118328b437395ab62a358194810271029570, (packedPaletteRows 4 0x9a8034a0262101044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4295883317902a146681a9935a7a798537a345826510472023410,
    color 0x361a4951987279358124517a53805746896a2857874023102a630,
    color 0x573404a8729286093a6540613198a607458956479a12132817530,
    color 0x7a3a2643957103294a12644879a05746862415978650132917530,
    color 0x24a731545590a43769a7688367205876191826746810234921530,
    color 0x974163a26620a98a781357258a406745883a75195840123913620,
    color 0x85544a0679a0143729a3305a2365970645892867a612261718430,
    color 0x9a03526a15978641282a496a783657408367a9522410312839510,
    color 0x37164385a890417629823a82579a1975879645816520453013420,
    color 0x9362198316560388472174a874905647847895267a50231421530,
    color 0x289a4954603671835673926173a897356564389aa710214024510,
    color 0x27649918303a72545685a93895456a7847a48361a910321041720,
    color 0x2859418936a069725326852a7a39465348946537a410741071620,
    color 0x498363a9472071485a1918a33527648a978a52965620671012430,
    color 0x02583474783236a9185a79585646a59019674152a410362127380,
    color 0x856aa484392041597553622867a96358737a92617210241013940,
    color 0xa5671947935786151821644a83206745898625a78430231029530,
    color 0x37796544504629356128718a9359876a44216875a510231028630,
    color 0x75a8993a4014738194697a37256847295481a6525620631012430,
    color 0xa748389560a695425637a863a727093169438a755612415013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2320] treecertify1060_2320 (by decide +kernel)

private def treecertify1060_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x04b135686177485095b76a3229a46a58b10637b59821243023140, (packedPaletteRows 11 0x560112900f44089405c4422121508478243c111d8212c08)) [(0x038b759896524786b49340711794565820aa23955612163013240, (packedPaletteRows 13 0x7480aa013cc00a480f104788144242a0853014a6405310218210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x27ab08563932076306a84a78b50874658b9a24b115172528130, exclude, exclude, exclude, exclude, color 0x08b4b63479739508a6549b26549b8610863a727112382016340, color 0x8359676b74402638b902737b8a06b91878a9b24112a32015630, exclude, exclude, color 0x6357259447b601a097b627a569805731329a59b112432035460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3679595b1268ab482037874a519370a321a6955641592023140, (packedPaletteRows 13 0x15c007a8045021e600d280390124441e204909018225b20218206c08)) [(0x3b42a079871814556793b24b85615867072386950601243523140, (packedPaletteRows 18 0xf1015500ba2035042e8055300994054502a2215108a8825440a6109105046404b04298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2436a475913279b052918ba05968ab3a95788b108312524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3807946b6152079547982b2875369b580a4391650612134534120, (packedPaletteRows 15 0x1e012b00514808a013c80a62115102484854109a0295012a6205304298116c02)) [(0x6a815684703974ab3920568749520761895362877a21543032140, (packedPaletteRows 11 0x36022aa015410aa045500966003202b6205b04118116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x86255497517aa14395647a6936782029863477a031421023850, exclude, color 0x82936b477b91514a0b59b17a75a926a24853960031324524310, exclude, exclude, exclude, exclude, color 0x28816a93467a463790279a3537269aa59381456010154243102, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x49a30866947207938578b426b521a879150387b51612314054320 (packedPaletteRows 11 0x56802f010d4809a084d022a601528029205480ae210d084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x48a75338423295529b7a8b578110a7b598b7476012314014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36783046921a5b529748694672186570b4983a0052413813520, exclude, color 0x4b656174203a655095a84956b88a0396394b1a8123421021350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ab87539524041297620783b8ba37085949b7a815632451013420, (packedPaletteRows 6 0x2f4013480aa084ca01e2109102)) [(0x09b345a37a265270952a794376a167580a46531b8912314014520, (packedPaletteRows 8 0xbd002540268057300b94034901a180d050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa2400816754a9853785207b3087456835742bb5612312637410, color 0x437246598486a5029019734691705a9857836a8123123017520, exclude, exclude, exclude, exclude, exclude, color 0x9147308317295a546a891694286570379a485a0051423823710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x34a62ab78926073915b0649a68207645889174b31521391038720 (packedPaletteRows 9 0x78084a044500aa501524089015c241a0857014) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a9384872b59a6b704229457487509145798a56312351014320, exclude, exclude, exclude, color 0x874425a810579ba057291b7ab9034a479ab81563321b5013420, exclude, exclude, color 0x06443778935804a8926395b79385b0178b59356212451013420, color 0x6495b04707a5838315675862a246b82158a47b8103721621430, color 0x0b45729618697389485674b2398b0645b39a756213521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39670742438a53b81865707a4b8b0862445b26795612531014230, (packedPaletteRows 13 0x7808bc024d400a9013408692054502a1815050a8225410ae0283012)) [(0x56ba7983486124798320a5217560865974937a86a602413513420, (packedPaletteRows 8 0xbd002e00ae6017280b9202480860883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x45804b6392976a82ab371a529b765480b6a4939102341a15620, exclude, color 0x06779432b92805b5869892b6a86430946357156413521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0987146493a840b569a78223756b48790a63b9717b12631031420, (packedPaletteRows 8 0x8d001502224057104a88134240e0897014)) [(0x84a907568902685536849a735911562702a67135b712314034280, (packedPaletteRows 8 0x8c044d10128055300a9401480a60893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x91724669a785520ba76a765b369b4584953214b031241023970, exclude, color 0x875049a60219549675a1356796a750249756367312314034210, exclude, exclude, exclude, exclude, color 0x7650488a30a72698b792475bb9a380a13b75656123521014320, exclude, color 0xb35867907623789a051246750864a7a73458656423521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x271346a8a578a23a5034914698707546819482576593261014230,
    color 0x3948a374789027156869a0347a548108a97519a85621253023140,
    color 0x9642085361785945a3765075a4240a8692a963788711243023150,
    color 0x603a3a74559804397845622796a8597104215869a011234627130,
    color 0x23677749145189a5890362a84571a650793a28656001243523140,
    color 0x0a9634858672984537427091639a7857406429a5a711231026830,
    color 0x3079470a684049a51515387679882657068a53299a21423623410,
    color 0x781404963a52517a949610a29589084678a263455631523023410,
    color 0x496703593a104a751a5986a6781726580386a4578521423023410,
    color 0x5946673472045a390389517a658a8069732a84768711321026450,
    color 0x02943873a1a8609278a612a31853954706578a435641652023410,
    color 0x266707553a2901a388358674a439578a9209486a4912591017230,
    color 0x03a038596a115280454a19868794a65706854a937421423623510,
    color 0x863845a9472602195a25a0833870736a453467817912975014620,
    color 0x1475376a931826a472a561638959784034823a975601592023410,
    color 0x624974335865701504157a27a86a064989378a261681321024350,
    color 0x07a54a66276805456917533859a94872023471988a12341931260,
    color 0x12935a391708a6460847528764539081a25a68935641592023140,
    color 0x3402682a72895761918a504965aa0943665384175673521014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2336] treecertify1060_2336 (by decide +kernel)

private def treecertify1060_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x46752373824146779b0398ba925688b4a96a8957b510123013420, (packedPaletteRows 11 0x370013040d4806a012cc016501510218280c1202028ec08)) [(0x97bab9483a625b94a7176354614a70567183156a5620293013240, (packedPaletteRows 18 0x2310098209c044e01229007402894054902e2417110b8845c412e20450c0080a1b202d8208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x17735a5a944a83984094721489a297588126a65230351012340, exclude, color 0x1993a74a38a767b04689183796a826977468a56220134014230, exclude, color 0x49571684216993807463b782b4a21b896b9388b310623027140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46a9245b513828b939076475b690784655394178a610123735120, (packedPaletteRows 11 0x26081301055006a0114422e1817090b8425304098114c02)) [(0x27a5826433978b691964ba9b43108564767841b2a410132072830, (packedPaletteRows 10 0x1e811130059202c80a2240d042080a2b0415810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3254369a287364558ba8a4b50b184978b4a92a6110732021730, color 0x4652a67b7298b03794162814a749b61b9476a8931012303ab20, color 0x46564127348b73902587325905b6149154867a8120368935120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3862b39569727a3a571405a979a8b08645795a864710231b16230, (packedPaletteRows 11 0x56080f010b4808a085c482e2217104b8811430060a05042)) [(0x37b46895a3629819674201858543a085467a24791710231524630, (packedPaletteRows 12 0xbd004e081aa00f4807a045cc02e5017240a90134408a0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5826471376a2b499801544a835075486742ba26310231581730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86491989b8575ba2a75403723a9075468b52a649a310312728610, (packedPaletteRows 10 0xb04118026a405d0092601710298421c121e0857012)) [(0x478935265ab193292b072a4b27aab9765b3674595610314014320, (packedPaletteRows 12 0x8d0056011e8817402898034a022481120268480c11060841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x483365953a2a746a99786a8508a693719648a56120421013420, exclude, exclude, color 0x7864237b1698a970852944656594375b9387694310812052310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43957a663baa1b927b0375ba75219457881579465620613013420, (packedPaletteRows 14 0x1340098804c105e022300474028901144822204d0c0a8285411220841014)) [(0xb7a969715265a0996b307423ba70754684a6b1358012321531620, (packedPaletteRows 8 0xbc405e01130049402a940248092204b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4956823749322830465a9758137598815396756720614014320, exclude, color 0x354a87651932a93493678364068457624a7859a210281017230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524a749361634b8a97085264b19095786a2973548b10312527310, (packedPaletteRows 9 0xb8205c043d402a805712068844c242a0855012)) [(0x256ab8337174279a046583a741b437a89853b2a79b10215045210, (packedPaletteRows 12 0x2d004600aea015408698034a01a480d202b8905c442e2081014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x256a63371894648b5628751a7a4568452873ab8010312425310, color 0x30880375a8265427a9017a4995ba78a924735b0541312924310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8719326574846a31690a872994a58a2897639a516520341012340,
    color 0x7296349a863318a5138a729478a057486625a1494150142026530,
    color 0x47216545486935a917a364a832709875236857199320186012540,
    color 0x326a369714093a86748052879a605847612564899051132425130,
    color 0x7629348637a094841aa8309154873806457a79649512261017230,
    color 0x74833a25a86419316401389596aa29486987456265205a1012430,
    color 0x2a793285834195aa651978975a204793a831a4756540821014320,
    color 0x38947a01948a32655279a8a71494a875085973246001312524310,
    color 0x1a78254735319368096a289586aa49863827a3416340152012450,
    color 0x1a59482733879a47634a5147952058467785a3499620321015820,
    color 0x583a9286275269a49a0741838397576538937645a510124047620,
    color 0x941742835696a38783093741837596758a1829755620164014230,
    color 0x4784a96632a31989a806a27554658714925831747910312052360,
    color 0x365048a68a970219a6105487459057468a1569871423231725630,
    color 0x94574717859812656208a7a38690631a92a369543910234a24170,
    color 0x9a38a8157236474357463a63278025678856a4194610124025130,
    color 0x24a68687593a24a95307147254107546836a41598510123937620,
    color 0x8a947397402512657890a6a451967a58445a36725013312624310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2368] treecertify1060_2368 (by decide +kernel)

private def treecertify1060_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x49703262859153b743956789308b6b08792a64855612415012430, (packedPaletteRows 9 0x178049a0154409a121708418220c109a0295012)) [(0x186409a375994683aa96081247b75758209275165623351012340, (packedPaletteRows 10 0x704095008a40450092600d28048902442260913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1727363a970ba26b4038b46a988906179687a56442213013240, exclude, exclude, exclude, color 0x082ba4936247893b6479650385780412a496856121936012430, color 0x46958a78327405a9702a698326803697174a556213415013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a6902b429a87534b753b68039b8a08a6192859a5634412012430, (packedPaletteRows 6 0x7011330069203c482e0285012)) [(0x37a0736482510ab5769482b6958a324b680b68475612531012430, (packedPaletteRows 8 0x3c4025201e811740249404c42260903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x180ab93954573667276a093a714052a9a749556242136014230, exclude, color 0x198472634035aba350798895673a08166839256247712012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3287abb56a1603782049587437699042866495a5621135014230, (packedPaletteRows 14 0x2f1015820ac044e010ea017480898044422220570c0b8484c21060a03048)) [(0x8493067293bb68a7a9a75b406485305a679174565612231014230, (packedPaletteRows 12 0x3c8046202304118108c0255042648050c0b8245c112e0843012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb436ba3726148a57410585137905863a6a45ba8102234527610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a165b79652084849279053536ab9836a43a491b912b61321850, (packedPaletteRows 7 0x60112810f28078603c211a0845014)) [(0x576a48337209514b850647581956a8a06724693a9712314026350, (packedPaletteRows 9 0x17820aa8015101e810f402a9805448221085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x97560937728415b489756623492a3610b815380014428623170, exclude, exclude, exclude, exclude, color 0x52349847681a0376b9657135799026518b524b7021834614230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a63823ba97812481a48906ab5176795801169b356422b3013240, (packedPaletteRows 10 0x2f0115408aa0134c026481710898603c2126090f014)) [(0x1a84b653704759229737109bb8456903b86796185623541013240, (packedPaletteRows 9 0x3820bc0435202a8815410aa045500a2600d280))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x071236a9a484872a5848903567a498956013596a5612263013240,
    color 0x39482578a10793656425809aa139809a74672651674a132012430,
    color 0x2a9833647736805546105a298a791075846982a76541132012430,
    color 0x368402658a9759a3691a098731243986a8402546a712541012530,
    color 0x89a378626570178246a44360a545650a897739a89512213013240,
    color 0x7920458382a1a76345690678928a581250aa67956543317012340,
    color 0x2567a4518a40715a46492078538940689a58729a9731132032140,
    color 0x975845a376028342a172905a48a65057618a89763611342029140,
    color 0x645071784359642a350a38614271a78a509956878921123037520,
    share 0x8a7b492384945183797512605969b8a62b7257685601345012340 (packedPaletteRows 0 0x0),
    color 0x68783163654a075919452930744a205486a597384712213028610,
    share 0x6382457a782957364789139a39ab112850742a8b5601456012430 (packedPaletteRows 0 0x0),
    color 0x846096238a9102736a73945aa73899a7250475865621184014230,
    color 0x9a679484862532932a14735a87361250768a85765601194014230,
    color 0x537250aa998761284706985aa91346a9803364574012215863210,
    color 0x236a7a6741845694753564805298a84957a753299a01123013760,
    color 0x73258984a6a9403a7404875145a6880a6592697a5613361012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2562] treecertify1060_2562 (by decide +kernel)

private def treecertify1060_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x473928b85371432a965360a9b7948085467297546b10281517230, (packedPaletteRows 7 0x26082e8105202a8904c41060a17048)) [(0x39b40a6795887b2642081734a5b89275609173565621853013240, (packedPaletteRows 8 0xac042540126017280b90124422a0911042)), (0x236467b576210287488a4039a5b3408547694a57b013251a16230, (packedPaletteRows 7 0x2d2022820d20298810c142a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0692a34857037961374a8b58768752a0a287656241154014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7047989241536b5a2846a092760879b4a63589561231a014320, (packedPaletteRows 9 0x7880bc1045202a881128079015c48060883042)) [(0x06a843b29a73728b357580491764793b698436a15621128014320, (packedPaletteRows 8 0xbc1006011a9013402a9804c80a2240f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x09835729787824a745a601656405a948a596156321123013420, exclude, exclude, color 0x0443829b618a78a3a506b152a173089b8a64156239426013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x82b405a6943792a9460826a21981a350931687455635816013420 (packedPaletteRows 11 0x46201e881540849805ca02e404910478603c141e0903044) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xba80396948052a12496384375638ab9053b1a56214651013240, exclude, exclude, color 0x73a604372814597095641a8595367a647a5938a120412523710, color 0x840a9725289363574a0a248505746814a367556391129014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50a9a3437721464b478056b6459127689297b6a38b10523623140, (packedPaletteRows 7 0x2e00a6a017408998054a026240f048)) [(0x4a20856377694893170a52924b55a76386375189b510241321640, (packedPaletteRows 9 0x99006c015510268115402290104410e120f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x94a4583759246b930682586a08356986a3b15ba120421613420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08724a4751903b9791a586384a745b98767189a45632231014230, (packedPaletteRows 9 0x15880bc10060403008d402a94034808a2055084)) [(0x0762a954b81b3a1518b46037685490875b4586a75632231014230, (packedPaletteRows 9 0x15820bc013d2022881328028814c30261203012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x796ba731852a783b049a52360159ba495b6a256142654024130, exclude, exclude, color 0x0835749221a6a7956a09a57b19b35761ba47956423614014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9288703345316426047a5236948a5974671a65986a10192527130,
    color 0x67305912a3a27a97284950429a605648757698138a14163035120,
    color 0x23938a4765246035160487916a4928054767829aa915231018530,
    color 0x784a23839470a62947531069a57104a57867594a6521623013420,
    color 0x753406a92852a87615a36089325089367a3967185614421013420,
    color 0x8a403583762a97969547a014793a0247662874515621135014230,
    color 0x694578137724594a05a3468a4692106873275918a810523623140,
    color 0x094a92478762953618a460a24788703a9965a8376531126014320,
    color 0x389240a4278527aa69039861756188a6147473656710523153420,
    color 0x78a942327a914066a843675939158a378813765a5602516013240,
    color 0x05a52872a7663a889673904164546917a37481269810253134250,
    color 0x73a38629547294a87a29356a15714068749a87615601563013420,
    color 0x4293078a48205692289571876a279458065179a456133a1014320,
    color 0x6785a49373574a932680594296103168795a68217810245126340,
    color 0x359961728208646573805462749087459896513a50a1123a37120,
    color 0x6054a27a892838924096577483aa27408185496a5631135014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2624] treecertify1060_2624 (by decide +kernel)

private def treecertify1060_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09a76543815480a648b7029353b972834ba8ba944912751312850, (packedPaletteRows 7 0x5e0403008f300b8883c40ae1203050)) [(0x0a496588675392a347b740365374118340923b486912216018270, (packedPaletteRows 13 0x178109a8045202a821540879204c4826211310278605c242e0a17014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4870ab3757241b663b851a834657368023597ba012241513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97510263aa497514390648932a887460a6584327ba12513076510, (packedPaletteRows 7 0x46012700474806a015490221095042)) [(0x096573837756b94b96148b50a4148062723b91868b21123023950, (packedPaletteRows 9 0xb5009a402cc01e480b12058841c241e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7864904750a4832a5135292138a697135a768a5062165317420, color 0x4a702837179568b29634816b875640938b46156052153413720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb798916356280341642a71543ba430658a86b7940a01237427610, (packedPaletteRows 10 0x2f08178205c045e012a8051300a9014448162105012)) [(0x695273a3678b904a154651ba78503476814869238902271413250, (packedPaletteRows 7 0x36081b01134809a040d00ae210f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5749183769542378053685b71036899b84621a7021462321450, exclude, color 0x3567a5b08624254058a7ba858a0b74687493147121632031650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8152956366b3597b0538474a978ab074973b9a26b60221371a250, (packedPaletteRows 11 0x46081301118048c010d02068049108a84234121a0895014)) [(0x4ab73453691241ba86305a6189b5967812a1987b0502243713240, (packedPaletteRows 14 0x1f20118104c0455202a811730078903c441e21130c088484c141a090b044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095178638b60aba94b8659a658465492029a45137421123035180, (packedPaletteRows 7 0x1e100e88094109a045c482a2109090)) [(0x4b6a93773806496b0817522a4898916b312683a95701247321640, (packedPaletteRows 11 0x5d202e8217408ba0154c02a2415110a88244211e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x049a3376182092457528a4a269793765087536a95618164043120,
    color 0x73231a759028567458685019a96539046a7a69428614231021430,
    color 0x84a45a73676890469123065129a0a873957963289011245325710,
    color 0x82965874716a50327a39625a639304578a9581477401142328160,
    color 0x6281534367264a89738a599a4782907a454938124001165725160,
    color 0x087257a6a5894548916052a396737460846a91378912231031450,
    color 0x096579372a5642748470a9a84934638015364a823a11532021570,
    color 0xa3709483560752486a5783614897a2a67902a5899512143013240,
    color 0x4182a0436768534957637950173895714a957628580221691a230,
    color 0x36703256140a6188479a74359a7a9842057846922512513093810,
    color 0x589023576634a984572a5037981a0697829a84578614132012430,
    color 0x38780955107463a7692a71a472996438023641584a12531062570,
    color 0x8496873363725a7513a946519a849071526154977502286014230,
    color 0x275876314563976aa241803a9689847a585a42794901132052730,
    color 0x57a9847192463a346430589243538560926591a78501127627140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2688] treecertify1060_2688 (by decide +kernel)

private def treecertify1060_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x7b25a9237140328a383579ba8a439087456694784910241816230 (packedPaletteRows 13 0xf8207c042d40269017440ba04148096240b10858814c21060a01014) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x18b5759a037b8449a70393819a90421aa975856242815012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35b137894024a61465a7b93594b6475902965b748510213723610, (packedPaletteRows 11 0x56040f0041440aa085ca00a4055110a84834212a0285012)) [(0x3651a784902964146597b635a9bb475a02954b7a8510213723410, (packedPaletteRows 9 0x178043c01352002880d40229015c21260285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7291730519b8a8789a0b719a408a2363875425632491b023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b249458718a6b897ab3018753650a4847a98515623152012430, (packedPaletteRows 11 0x4d201e4809202a88814409e181309068423c141e088d014)) [(0x768934852039a8b156b06539b2620b918a2815495614435012430, (packedPaletteRows 11 0x3e201f080f8207c043e011f004d402989054408a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b47a5b41809219984a27679258957307459ba15623a51014320, (packedPaletteRows 11 0x56200e900d4083a0154a02e480f2024884244122108d048)) [(0x79a4b3985085625a8240a96458b1064abb8649355613319014320, (packedPaletteRows 9 0xf8807c103e041f010f8047c0154808a2411014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x87a4637628934b581309579a37527560859241a60610421521430 (packedPaletteRows 9 0x178208c044600a6810f402394034902e240d048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4b943789a6342877150a378272a658158467206610931521430, color 0x6198373ab48a1249756a9732b7a69072b961848010234627130, color 0x723763a084a269027518a3b95b9628b85617a19015731425630, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x28864a36509a6324155470913a598708456592489617231017230,
    color 0x36827679a7186a25469503848594a9507a9378520210213513a60,
    color 0x789a483263198044a905965673a04875a29546786512631012430,
    color 0x2748294a70152586016a57a64987903a81a587646533125014320,
    color 0x86a6737310954594048352725184586792a38967971021342a610,
    color 0x913a6940a5873873103a8673a8928054954876126542651012430,
    color 0x9352567840a2691a983807a442a1885a971476357410623135620,
    color 0x8763478a4145963a97419820952a7598a23189a75602351012340,
    color 0x8372449656702a85680591735649a71583278516a810243139240,
    color 0x6aa38729603597498620a88739a4058672547a165614152012430,
    color 0x5972398a2a2459653506178a6716417084376a890610243143250,
    color 0x58a248697249174567a1509276505746841358791930123638420,
    color 0x4693757628a4358629a1408a3970586177492a58a710234129530,
    color 0x74524680719a3198a59678618358a956098a57245632234014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 2816] treecertify1060_2816 (by decide +kernel)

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
    color 0x083375a1847726903a985671a4465654980459a39a21321021870,
    color 0x950250a13597643928a42160a4738076458628a94831271671530,
    color 0x497a2358692349a7a810465235a475804676a7892901231615830,
    color 0x68990545a0763211a73471855348a72649047a89a821321034650,
    color 0x429359786126743a5780965a385a9568407682547a01231418230,
    color 0x9377348285a143509a1669a278457a693a5895715602842012340,
    color 0xa5063147a51089a768499540313a226845a375464912729623710,
    color 0x3a69340257972648317a52814a975685407876a95401231819630,
    color 0x4679532387403a9628741058896a520467aa87165612531014230,
    color 0x43268392a567a2887a94a735a3651150768754965601214014230,
    color 0x5a47036a80893162399784526918a85a970375464612612025310,
    color 0xa8a8736721046385399530a2746a9086457495a66921241017830,
    color 0x3136987562098a356702a51495487680457a74697941231021630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3074] treecertify1060_3074 (by decide +kernel)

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
    color 0x0724375569a1928a4a7280252678497019a418676531593013420,
    color 0x81903a57a92076827491523a695a4759035648175642163013420,
    color 0x0736458852a647347a917360895a6048535461985912321021a70,
    color 0x43875135672901a25996a4285646034578a67235a901812486310,
    color 0x478a073936a35a96784526845069807281a528475912315012360,
    share 0x9376985824b75a843b372460794ab361818392655601512012340 (packedPaletteRows 0 0x0),
    share 0x89b632439b848925aa286a5b2b7740618154a7635601513013420 (packedPaletteRows 0 0x0),
    color 0x4980973243710a528a718496a576785908a916355632124014320,
    color 0x9a872364529679337a2984a568213068784735165601514014320,
    color 0x46554a35709648386930714aa65780625238a7169a12321027840,
    color 0x92a4815a987351663a460382a9458640732845a97401213629510,
    color 0x20278478a84a956a891956307a2603917953147a5631425013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3080] treecertify1060_3080 (by decide +kernel)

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
    color 0x3280475874a0926a5998377a96561a54049a73855612813013420,
    color 0x28703a445a150635a749676891439578a95468237610612329510,
    color 0x178a58354204689a46097a97a25467a15591a4736532913013420,
    color 0x3a52750526446289a8366817798a198170a764350a10423135420,
    color 0x4a5647323683189057988a979815694a617962455602512012430,
    color 0x98647833945523a0773a29686546a1897a8296150510542126340,
    color 0x46823579a62091a8398046758a2a0457134716595612359014320,
    color 0x2a94583625498738a97296974a114075838716a45601356014320,
    color 0x78438466542a90369a2541a65970517685a237869710372125340,
    color 0x86827764a4973a25463596a369527450812943879501321081460,
    color 0x8079a3927137648a5668a092a357026a92a685975641431012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3088] treecertify1060_3088 (by decide +kernel)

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
    color 0x2a8365736431565987a042517890947867425a699a10312427310,
    color 0x03945874a1765a274a60926578a78a60591563875623184014320,
    color 0x896795265984362241372018a278958a719673540310354147620,
    color 0xa798453654231a91a99370a848167276121687545602865014230,
    color 0x20367595a47783989a4280166459486173876129a610352124350,
    color 0x6389a7484a2472925825367253a130587a73165856014a6013420,
    color 0x781304795866a9260428a719528a753094893a515623154014320,
    color 0x863789a5738545a404613797a6225061946253a8a910324126570,
    color 0x573693718143626549785291a4565740a8245a96a408312027310,
    color 0x3734587640a25a9865803948a93906a841498a675621217014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3136] treecertify1060_3136 (by decide +kernel)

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
    color 0x2303446594873a6814a952978a68a570665721a87801271521340,
    color 0x54584a336908724a866370512769a095768387597612421013420,
    color 0x9357839462a740386a13a456a96586798672a1595401521021730,
    color 0x867257a43703849a4806a95163258076393516a73912129015820,
    color 0x274450a36867234a97617553a8968950212956a89701431821430,
    color 0x8389347760a692554690a1247a8506478a9148376712321014320,
    color 0x263145837946586aa87042493715a967372653a99501412023610,
    color 0x64573371328a4529289657a931587560a765a4939a01412026410,
    color 0x2647547854a13a699360523798619a608728139a5a01542327140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3200] treecertify1060_3200 (by decide +kernel)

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
    color 0x945295246645a78386073891a6852891706674357a10a23139420,
    color 0x9093468a746158357a7a59208546a05762376598a012312812340,
    color 0x45a39287603271595772569a65484a190a7832616910342148350,
    color 0x98a346542241709a9836787185a489a51135976a5602653013420,
    color 0x4059386a76728155549830385792961a77286431a310324124650,
    color 0x67138a7433a5285748a951937a62468701a524875602165014230,
    color 0x684595626854338a93a7407591a028716473a691a910423127850,
    color 0x60a3287905126716a51843194788795a02a954765643296014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 3328] treecertify1060_3328 (by decide +kernel)

private def treecertify1060_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x42385369857a071524298709a286a879a409655743696134101a320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6146] treecertify1060_6146 (by decide +kernel)

private def treecertify1060_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x388a2749936419a205746459a86a17845a736215387560216013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6148] treecertify1060_6148 (by decide +kernel)

private def treecertify1060_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x82587946a673639a05348205a416540539784a31287971192012360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6152] treecertify1060_6152 (by decide +kernel)

private def treecertify1060_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x59184a367324246705a68a2819287a319687871a596650495013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6160] treecertify1060_6160 (by decide +kernel)

private def treecertify1060_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6329a2983a8480573954570619847a0745687415629561231014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6176] treecertify1060_6176 (by decide +kernel)

private def treecertify1060_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1a743972529889a6a182754a1986524607588345679650361014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6208] treecertify1060_6208 (by decide +kernel)

private def treecertify1060_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x355a73a647926103684402957a798404568a29781a6861132025130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6272] treecertify1060_6272 (by decide +kernel)

private def treecertify1060_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27155476380247a15a964a05849863a084978196752983132026130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6400] treecertify1060_6400 (by decide +kernel)

private def treecertify1060_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x830a2739a2107a6527475436861594a28790981652a564613013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 6656] treecertify1060_6656 (by decide +kernel)

private def treecertify1060_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x973046649a7185a38a705692449a8618570aa318297562312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1060, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1060, 7168] treecertify1060_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060 : Classical.choose (branch_form_goal 0 4 [524, 560, 1060]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1060] [1096, 1104, 1168, 1216, 1282, 1288, 1296, 1344, 2066, 2068, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1060] [1096, 1104, 1168, 1216, 1282, 1288, 1296, 1344, 2066, 2068, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1096])).mp certify1060_1096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1104])).mp certify1060_1104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1168])).mp certify1060_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1216])).mp certify1060_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1282])).mp certify1060_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1288])).mp certify1060_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1296])).mp certify1060_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 1344])).mp certify1060_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2066])).mp certify1060_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2068])).mp certify1060_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2114])).mp certify1060_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2116])).mp certify1060_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2120])).mp certify1060_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2128])).mp certify1060_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2180])).mp certify1060_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2192])).mp certify1060_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2240])).mp certify1060_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2306])).mp certify1060_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2308])).mp certify1060_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2312])).mp certify1060_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2320])).mp certify1060_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2336])).mp certify1060_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2368])).mp certify1060_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2562])).mp certify1060_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2624])).mp certify1060_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2688])).mp certify1060_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 2816])).mp certify1060_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3074])).mp certify1060_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3080])).mp certify1060_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3088])).mp certify1060_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3136])).mp certify1060_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3200])).mp certify1060_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 3328])).mp certify1060_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6146])).mp certify1060_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6148])).mp certify1060_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6152])).mp certify1060_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6160])).mp certify1060_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6176])).mp certify1060_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6208])).mp certify1060_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6272])).mp certify1060_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6400])).mp certify1060_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 6656])).mp certify1060_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1060, 7168])).mp certify1060_7168 ht

private def treecertify2240_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0795824a1b3ba0478a14a59768479297850b92585631231031240, (packedPaletteRows 10 0x27400d4087a0144c01a211508438241c108a0497012)) [(0x0434639725a5b0876b28976415a4995b730b76155612312012340, (packedPaletteRows 16 0x4a4025082e804f280a9201c809a281112068843441261095050a8225410a20497012)), (0x0765862914348a48a9149b60b784620896aa27b85631231031240, (packedPaletteRows 12 0xbc043d401e900f4407a103d042e811328069011c120e0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0274166853695189a752aa548787a0699718656432132032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0217598a853490b47a65a4279ba7651489081b594832132072130, (packedPaletteRows 13 0x17820ba1035042a50071405890344416210d090a84234142e048d012)) [(0x086759314a469b945676a230ba135109a78a25792831212073560, (packedPaletteRows 14 0x2704115008a40451022840f4108a0134a012480914048282412120889042)), (0x0b4756864b8564a41b7681309a23520897a173b92832121073560, (packedPaletteRows 12 0xac1055082e82174045980248096241310838823c14220911042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9645248a9335601ba506478a29450376a4878a15b613221018320, (packedPaletteRows 10 0x1340138208c044e011a840d4086a012480aa120b084)) [(0x678598aa533295ba960746526ba293064581a6b54b13721021370, (packedPaletteRows 12 0x8d003d081e811128089204480a62213108a8485421020a17024)), (0x04946258673b84b78970b92578618579046a9b585631223031420, (packedPaletteRows 14 0x2740178204a400d0112804d300a901344806108f05038215c0906028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42a5189678436198a79203874a7a89366917a56032142032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0767829b13964357154087249583654708948ba6a831221061320, (packedPaletteRows 7 0x5d201e810f40289805c242e1093042)) [(0x0b571a8264342089659478a48b546278950956737832113036210, (packedPaletteRows 14 0x2b0103500ba405d102e8217404ba012cc016501320268880c422a0909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x05769487943506a2547ab34a56763ab0ab126b8123132027150, exclude, exclude, color 0x01279892a789a365480a4716854072694a63768532113034210, color 0x03856972a876b475091a2785984750a61936856214321014320, exclude, color 0x01772bb49835835608424a69867410a9496b798a312230a7120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42385896979a471876704a2839546718396a61595602132032140,
    color 0x0238456679465835a49a1023897a9475068783965612172032410,
    color 0x423a5489a7369568517928897a41086579a716a55602132032140,
    color 0x4296a089a23857648716505364a083572a97594aa012131739260,
    color 0x72184594a3359867109876a5827397658a4647155603221014320,
    color 0x024a4a9a96378068518367599786a791826a035a5612143032140,
    color 0x023479a96886351889457aa7529487015966a9735611223034120,
    color 0x035a2984a670867563845947268581764909a6377911223031a20,
    color 0x04359a5876a88a7667a093982a429876015316585612143032140,
    color 0x74453a15980278218598702aa93758059a1746456a12332049130,
    color 0x054778162a3795984a24a0868934a397065a95875612132032140,
    color 0x450962a783306797a821694a6455831a94089147a013252451360,
    color 0x046317945798468735908aa5183389a6745768535622112032410,
    color 0x036424a89197805839857aa72954857a1907a9345611223034120,
    color 0x0314295658a075183947a5472a998a41760a69385681223034120,
    color 0x732006a6a098642558724135894964753a04a7698a11231537620,
    color 0x046a9a757648859447502a93265293560183a1965612137032140,
    color 0x1935478627a5639a3527498071a698a317686a755602412012340,
    color 0x508724061946a994a6752a409780673a159a86531831212357640,
    color 0x246571a8a4387948569426a73541378609a961a85602132032140,
    color 0x2037a407988347756518a994625468930a75a6140813221516320,
    color 0x137258476910a57830569827a4508695714986375641223034120,
    color 0x730782a4a359179680259435847681a70539518756421a2032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2306] treecertify2240_2306 (by decide +kernel)

private def treecertify2240_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x249871bab5b2786a590835969583436851a1a6925630142023140, (packedPaletteRows 17 0x9c002c10254012901528078903c441e210f102384204142e0917044b8213b081d820ec08)) [(0x4378195289b64895a70a42736954a725918a16595620163032140, (packedPaletteRows 16 0x3e0026082e88074203a010cc02e4817140a88104142e090f044b8215b082d820ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64431596705961539832a4728a74584958b31a9720161082560, color 0x35a28772903b95863b2468a65469384787169971401120423a0, color 0x68413772b069535b442878b76425489354831a7920161092560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86752943560895a647140396b32649a475858a374a10221381520, (packedPaletteRows 13 0xfa008c1046022e810d4047940049006221710818481c212e0913024)) [(0x72b83a49658765ab360247894ab81617a851a2b65650412012340, (packedPaletteRows 12 0x7d003e081f01054808a201cc026500714038814c21020a11042)), (0x7154b5643730a79368068159254a68762a46b453a820123924710, (packedPaletteRows 11 0x3e082ea0034201a041c50262417110b8844421220893024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa0531443779b557b9b34850845b2276481a899b120123823750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7954ba343734a8a8710a145985b25673815897236320121025740, (packedPaletteRows 11 0x4d402690134209a025cc02e2417110b88104140e0915024)) [(0x5237b9a1a604918937640287465a67849927486a7a10312842310, (packedPaletteRows 16 0x5d002e0817020b802ba8015200e600124039015c502e2417110b8845c40aa0895024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x617874532a6524b086549a144b68377486253b5230115037210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8134a89947068775a46b2ab27192584374795238563011a032410, (packedPaletteRows 12 0x8c1046022e8105404688854409a121308408285c121a028d012)) [(0x8194a8b62a347675b40758b271a2a853b47632b95630116032410, (packedPaletteRows 15 0x46802304118088c014cc0265013240a89054442a204d09008281c121e0485014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04755689237a0648aa76982596a47027a496556132113032410, exclude, exclude, color 0x57ba18439852b490756195a49b70588397524a8324112027310, color 0x96737629401525849785481359a57861584694b120332017630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83941766ba76b4450a9348b3a92a4356226138ab5b20118023690, (packedPaletteRows 10 0x2740132807920148086210105078243c111e0855024)) [(0x539a176b8706844587934a23a977ba962694b825a420114023610, (packedPaletteRows 14 0x1740118105c04360086a0074803a021d00a65003108b84804141e0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43266498ba7528b0b48a358b76714869a58b665120173034120, exclude, color 0x510998247602746758496815879b567435289a8320113653210, color 0x05798bb4686542809374637967805137985269a123142123540, color 0x61377b962564580b254a4317298a67754a6b358023115043610, exclude, exclude, exclude, color 0x61992475a42450a57369371883a7697562a94a7320115063210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32457787a4a39582690894529a53741987a98a676510132024130,
    color 0x037a859926847043986217a95a6265a7079842535614153032410,
    color 0x0738a824253640a8567a65951a7298a7069475825614136032410,
    color 0x2a7383976a4568540617898a962529a639385a746410124023510,
    color 0x216645837aa58a26703492978a4504678a5439864803112923510,
    color 0x4629148276a8579a56073259839547193865a9685630142032140,
    color 0x21a83699352575840478a9674a8896715a9531625640162023140,
    color 0x785961a442585a920637591375a9a63743264978a820118036210,
    color 0x83a744260689645a29157aa386579548695742385610132032410,
    color 0x84a25a6278089793284962a5365127963a8574636a10114094720,
    color 0x4268157275a8498764059a479348665a879a12365630132032140,
    color 0x6439268426a9737a890271a85469a851458317498710152052360,
    color 0x2a741924750467a7865a689815a652947832a4595630113032410,
    color 0x093a6a14599654498537602785a74325aa2743895618126023410,
    color 0xa2348566859715640971327319893467528973565640182023410,
    color 0x4a677845358693610835498629424615759712a6a510223037180,
    color 0x43397298a45985a6082a679784676a8136a712395610142032140,
    color 0x257343534651989a8606725a67a94a976346a7388410212017350,
    color 0xa6358372784190975a60924545608573a5a246877814312092310,
    color 0x9372a1525a4768354786791869582906a67a42355604113032410,
    color 0x368972657409a445a753982519698a76143a78166a10223013420,
    color 0x1705a386928465a98231a07a986a4958628637a55643172023410,
    color 0x1883a376a9546a1707a1987529698a25629645735640123023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2308] treecertify2240_2308 (by decide +kernel)

private def treecertify2240_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x413b098687a46538572076ab7a8872ab045964785652113032410, (packedPaletteRows 10 0x6a003408b98054900a120d08498211404ad8406c10)) [(0x0359a14ba77458649b5780291ba26739054829ba4832118052310, (packedPaletteRows 15 0x1d200e8807420a9805ca01e280d120a8825c242e108f04878212c04a5840cc04)), (0x0a5b1872b872606475376459948863b7410419585832125063120, (packedPaletteRows 18 0x2b8015500aa4055102a84154109a0455012a8043300b9201c440e120f04878214409258412c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x720835a5b6908547b36b94598445103b9767808132126463120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084725a67ba9561467b5308192b76b8305a369875813221013620, (packedPaletteRows 13 0x17810aa204508228109300494024900e4057110a8243c112a0857012)) [(0x0987b656a45769a42726803474115347089392874813212013560, (packedPaletteRows 16 0xac105d4026900b4409a104d0222601128039015c502a2417110b8825c40960855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0574a96988645a41815472038a60739a9a17878232131032950, exclude, color 0x087186965574024a56482a19459736806398778323112023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0135ab965b84a5b8962478907a690ab5647263955632114042310, (packedPaletteRows 15 0x5e0806a00d4808a200d020e5007240a89054442a204509078244411220845014)) [(0x97b43a61435170a6b260287b4560b6a748b6a7352731212054310, (packedPaletteRows 12 0x9d004e082702118027a044500ae500b24089011c48160891042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a23b482915733879458a70b4a38a997385b256712415012340, exclude, exclude, color 0x8795b71431ba695602a7946559b674395627b27031212064310, exclude, exclude, exclude, color 0x874498b09a737ab2038ab615a024974327a8956152153032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x892ab197a434604b7567281650624b7a9548769ba932113032410, (packedPaletteRows 16 0x8d00460803008b802ba804d202684134085a015cc00a405714068481c1082028b012)) [(0x49a901868b3476b6792a781658b27a05978b24965732113032410, (packedPaletteRows 14 0x1340098204c024d2026810d280a9205480ae2401110284834210e0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a355852727906a84078379b80369574b64a5b7112621031620, color 0x02941b6b27530187aa87bb9a5a9630374a59256432157032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078746b3a653a2ba6540799541697405aa4159722823132056130, (packedPaletteRows 10 0x2b004f408498044a022481120248900c4106048d012)) [(0x069757143a3840a8865492b971549867b2418a977823132025130, (packedPaletteRows 11 0x4e800302018046a8035201a810d40259802c40ae0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0137648a675286a6b40a84457036b85438791b8223151053720, exclude, color 0x01478b9654965859642a583674859024b89a358723112023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x47327568490a486894592067386901723a85689aa612135032140,
    color 0x4136598927384a796580a769a757456a228596735602113032410,
    color 0x4139556a288479396a7a5667520876a59789a4325602113032410,
    color 0x975600742929484a5386a0a36074563913a654798612128135420,
    color 0x694582a1871437a42078954568539476aa2693847901312052310,
    color 0x4735019967346aa9878056271a967258049894535622113032410,
    color 0x024798a87996653148a560a571967a58373184a95632124034120,
    color 0x4390601405a9781a8624579a615786390a3657895722134834120,
    color 0x46354a297840875a90a87631508975a4229786355612136032410,
    color 0x98258296a8053a37464a9078a3750739186675437311214049520,
    color 0x03941566a7a480396a279853715572940482596a5682113032410,
    color 0x07947454823689a9562398705852097466837a455612113032410,
    color 0x43851a4a2908753956098361a976054a2284a7955672113032410,
    color 0x05745186958397a6392086165967a40852386947a842113032410,
    color 0x0956867a289074a328795445637856a909a432866511312042310,
    color 0xa32479863750958209a458649805641a748275a35711213034290,
    color 0x65a415870369389a90162816589204a67237854a7a42153032410,
    color 0x80972104a66987345605491372456743098648a7a813221351620,
    color 0xa4857164826375385a237960198645a78972a8455602113032410,
    color 0xa3241896454670385775938197596a84297284565602113032410,
    color 0x605729074907a885865a31a2945a6839034167599813221316720,
    color 0x93719a680465375820867a1a86820574985724935642113032410,
    color 0x7391a2566740a5368097a516908a4739237295a65642115032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2312] treecertify2240_2312 (by decide +kernel)

private def treecertify2240_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2387149476b64889a565a9a7163049a5763927585630118032410, (packedPaletteRows 14 0xb0105804ba201d082e4817140b8285412020897042680953082d8116c04)) [(0x43261b4268b8a9937679a3a7186084297b6857425690113032410, (packedPaletteRows 16 0x4c1056022a810740229405c902a210f090b8285c1202089704288095308098114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a1347b7872b6853a251868b5a4768502985a56123461021430, color 0x4137766480a949b8a862ba92188b76493987a56220113032410, exclude, color 0x50693b276a20839318467a9b8ab2957645637b9120153856210, exclude, exclude, exclude, color 0x23744b7a6b9695a72a8981b3039854b68a27956140132032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x726539b95a0b9a836417b642a75b8356279a36755610421021340, (packedPaletteRows 10 0x1f40178048a1025020e2811120184804112e0495012)) [(0x194728573807a338a68146a4275b34a68576341a5650221014320, (packedPaletteRows 17 0x3820ac045e0126a0134809a204d082682134089a023480ae209708408225c092e0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7348baa6b946083a9018769582208693b598656124521021340, exclude, color 0x845634ba3089673951647954940875636873935210221791820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43691972ba04ba9b648763a7829b647a973a4b625620113032410, (packedPaletteRows 10 0x2b01035003a1014a006211109088280411220291012)) [(0x426817a385ba46974885a7a51320548a67a634595630117023410, (packedPaletteRows 16 0x9c105d100a84054102a0134a02e481714098901c242e0a1704808225c10a60491012)), (0x32641a848bb479987b8b92a7136047a53723958a5690112023410, (packedPaletteRows 12 0x3d0056020a840d300694034809e205704808225c10a2028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0b25878493a4098157528473ab57baa37125b56124138032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x268124489a7599b687563568075438834b56256390112032410, exclude, exclude, exclude, color 0x7a4869535045b42274948917056871952176869130232831540, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a98574360783b891267a3b56a495b205684a219524151024870, (packedPaletteRows 7 0x3e082e841528008a034411a088d024)) [(0x53971a249a063b24538725a48b6873a14731864a6820165057120, (packedPaletteRows 15 0x4e802f008b8024a401d042e808330049404c90264051090b84204112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4263a478b34599a6583a7a2609764a3575a8656110228031420, exclude, color 0x05351a4378490a9671867324795680769482598623121025430, color 0x95682b2737a96644958a9b3218905784b1723b7130124043160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x126796874ab193854a97a48250a7438963894a615630221014320, (packedPaletteRows 10 0x2e880d280b9201c80ae2813108b8285412020897042)) [(0x1248693849037a9b78a1b4a85a375698437154895650221014320, (packedPaletteRows 13 0x17808ac0215400a810d30068a034481a210d10278485c12020895024)), (0x19b842a68901733ba75924b8573a5b89687659ab5650221014320, (packedPaletteRows 14 0x2f40038024a804d0212600d280b9202441122055090784204111e0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x41237a6768a4596a878923935860834a7969748a5620112032410,
    color 0x4177398649085aa85682a6923179a84733a624975620116032410,
    shareMany (0x24965529a7a34883763b67789082746597b689525610113032410, (packedPaletteRows 7 0x27002f0049420ba082500a65015240)) [(0x249677a958a34884693b2782b0582467973a24965610113032410, (packedPaletteRows 7 0x5e802f0417804bc015d041a5017202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x243878a965a74649317569a780524897678563295610123023410,
    color 0x4239564a587a1847794839a848015796a67819355602132032140,
    color 0x315a635498a7948749786298a16092a78654675a5620113023410,
    color 0x218a7636a77a95418356a359804953287372945a5640126023410,
    color 0x372461548304a85959671987a4708596296a72530520113632410,
    color 0x4372a287a958896471a69a57303256479654a9725610138032410,
    color 0x28744633a507826a51a9858539657486a93365479610121073420,
    color 0x381a7694950a7494188736a231993785a6758a295620126023410,
    color 0x36917288950563a8456a195644971a835543a9722710272041360,
    color 0x436518734aa984925a57871620a69754878a25635620113023410,
    color 0xa36835796a09565454388279a4921876a26a18497410123023150,
    color 0x18732549468769738159a4265059a368447a58165630221014320,
    color 0x940a2686805136574753758a9689547a253a7468a710213234610,
    color 0x28394425a4798a767583953860365784964987525610112032410,
    color 0x275a758347419665a389639832a0369584a84a57a910221017520,
    color 0x2768165439094895477a52a913784756982579635630112023410,
    color 0x137959834668349a61457a7a906a75238852a371a820121025640,
    color 0x486971593aa72469397813a65042869a587543625620117023410,
    color 0x3a14648aa985947a76238912607286459635497a5620113032410,
    color 0x6a285849037698534759a42753594a8767964a185610221014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2320] treecertify2240_2320 (by decide +kernel)

private def treecertify2240_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x075b967429596b6a36107484b532734609aa41291832151037250, (packedPaletteRows 8 0x7a043d00925011108a88144122a0856c08)) [(0x603b1495827650a545a8629a7582897b310326b18072134134ba0, (packedPaletteRows 12 0x4c0836021b00973001884242416108f050982424048d8112c04)), (0x0a5657894a4370b1372a6884b6516847930761242832152036150, (packedPaletteRows 13 0x15c009a4055102a8415408aa025500a6500924098485c09258212c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x03546a5b7826069267b34b4a757469207843aa8123153027150, exclude, exclude, color 0x981426357351a5b9781257847043985aab594b8034221017320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039b25ab6471361a4970ab6729a8ab43076a6b915643221014320, (packedPaletteRows 11 0x460122809328079203c5022209108488223c10a20491014)) [(0x0597671864436919764830a48b225107849b847a3823123025160, (packedPaletteRows 12 0x9d00560216a00b4805a082d02265013202688454122e0857012)), (0x0b477695733460819651b7a49b225346a906ba941823121025370, (packedPaletteRows 11 0x4e042b01174408a1055022e808928078844c240e0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b1651864272a0a8250498386750a865787a5b369032134734120, (packedPaletteRows 8 0x4c012d402e9017440ba105d042e8103202)) [(0x4186b9a6b99a20a62504a7782630576b937458b65032134734120, (packedPaletteRows 12 0x1a800d08068057300894044902e220f10828484c12260855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x786008297049643397568a814557429052a3494162113537280, color 0x57068793262801a83017a48657a5762713645a0342141543280, exclude, exclude, color 0x4126a764978a685097278253518a96378145a90032134534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08674617952530a4957a343585617a9b014a8b76b823124026130, (packedPaletteRows 12 0x9c0845402290114208a0845011a501311028221410960493012)) [(0x0157b846ab4680a736b9729a775468930842673a2832112035410, (packedPaletteRows 10 0x6a00b30059402c80ae2817108b8825c40aa0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7893041a82159285947456643895a0924578aa5016312724310, exclude, exclude, color 0x5738b032967b9a30984522184b9370867654398162115465720, exclude, exclude, exclude, color 0x56717aa35954630a4878927640985223548699a012413263510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096434886725a0a7b79648a977536489017835945612351014320, (packedPaletteRows 11 0x15100a480d202b88844240a0a05048182154092e0297012)) [(0x3a06457b9a8650716982582679501238717398a52042134834160, (packedPaletteRows 14 0xf0113804aa805d201e8415408aa025ca006404910268485c21260893024)), (0x82973b5b8a15405a0746a692840795ab8734b8956914221017320, (packedPaletteRows 10 0x2340158083a801cc0265007140a8841c412e1203042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8035648a8776a09517a5424a718349765105243820621321346a0,
    color 0x4730786a29862019561a3769475508a7228a35499032141543860,
    color 0x904573a382a6908575a862a7828975410462897160121461439a0,
    color 0x39886a776924a05170a9a9756042387654a328566012141543890,
    color 0x623954889a877557a946197a5480723913462198a002136134250,
    color 0x403574968a92701528a176a6783379658a0965a45082134134920,
    color 0x40a51587826059a83469631a796275a80294a6878032114734210,
    color 0x9a35867564a058069a174a79528059173142938570312461432a0,
    color 0x314572898a7063069852a95169706a584782a5935042113634710,
    color 0x57637a8364089443285097a4962904173a6673548912115056320,
    color 0x3605849657782017240695a927675836148361975092134134820,
    color 0x6345847782a76015089a42a53370695a1546a1879022138134620,
    color 0x4a961878547350a93692287965764298a394a5876002113234510,
    color 0x6447186768a7909305428a1950924a657589273a2032113534610,
    color 0x398728467a60a57409154537a0a6543729645a785011239234610,
    color 0xa394082667594628574175243879654a036485a95911231038620,
    color 0x45579a2667809803a78979462860195a218925462032143143570,
    color 0x509782a6a5713049a576892489636459870387a40813221615320,
    color 0x0964a6182923707a4857a65a78914658016459829032132834170,
    color 0xa05768071849318725476065a0632a7583456a899813214246310,
    color 0x396514725897308a0568a81960a86725373698525042114234710,
    color 0x9a159647265053a8049779168058729634678a328032114234510,
    color 0xa4048387795216605a415a7984736905881a65379823621014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2336] treecertify2240_2336 (by decide +kernel)

private def treecertify2240_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x08615794a37b402894342a58a74829b7a10b13595632175023140, (packedPaletteRows 11 0x5602229011402198034a01a481308498223c108a0497012)) [(0x078a5933464ba718642450a6b726961702991b535632175023140, (packedPaletteRows 13 0x15900bc0455401e8051300894024902a2415108a88254408a0a09048)), (0x06a157335424b698b447a0b5b42a789601271ba35632165023140, (packedPaletteRows 11 0x4e082f01134206a04350086601528088824421220891014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x32703947a09848a65958aa21876a92409a65356184123023410, exclude, color 0x785316b94a749676042a814295247689a784596052113052710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x780a9568397a42810734a3964826a0199a26856431267013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a15abb689b6434562780534988632a0796985b5823115032610, (packedPaletteRows 10 0x6a00f4807a203d00a6480310828485c21220485012)) [(0x019a56879382b448b76273b0b973740695828b695634112023410, (packedPaletteRows 11 0x564006a015300794054502a2415110a88454412a2051048)), (0x2a9109b678786445b6372850b5908439576857b95634112023410, (packedPaletteRows 13 0x58201a8035202a8815420aa0855012a804f24018841c241e0907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b17487368a75259630b9938a648539076a79285624112023410, (packedPaletteRows 11 0x4e0206a00d402b9805c9006210f09048422411120487012)) [(0x07a6781b38256484ab13a0951a7384059764b5a75623152023410, (packedPaletteRows 11 0x4e021aa00f4809a045ca01a240d10868815c242e1085042)), (0xb29187434709ba84656057a7165708b64a24b3685632113023410, (packedPaletteRows 8 0xbc1056020a88054202a044cc026500f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5766288a72907a413643a89597502a834653708102154346210, exclude, color 0x4167b58574aa5743867983157063ab852a68b56023112023410, exclude, exclude, exclude, exclude, color 0x0b357aab78a40742b498228547785b909815a56132153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064153697854978b278940b41837650b843ab4263823112026510, (packedPaletteRows 11 0x5e021a900d408aa012c902a2053084b8242c109e0495012)) [(0x07a9548894259a4b36817054a7bb73028a4612491823151037250, (packedPaletteRows 14 0x272017804ba023500aa500524098904c4226208d102b8421c141a0857014)), (0x6a0983149b2670877904a834765108b74a3b1a925723162423160, (packedPaletteRows 10 0x2a8815408ba014cc026241310898825c1086048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9323154b9465776983515768a7645290b59726a024113023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x087432a2a60ba46185364b38a5724b607614918532171065230, exclude, exclude, exclude, exclude],
    shareMany (0x086b9a5b4287957137b5802398a183079b27a3595642145023140, (packedPaletteRows 13 0x138208a100d0122804d300694034902e2817108b8811c242a1089048)) [(0x0896b4a72780b51737ba65a3684782139a0139685642145023140, (packedPaletteRows 12 0xbc10560222901142069804ca01a2407110688214140a0917024)), (0x09736869b24015a84835ba62ba727813690a1b965643125023140, (packedPaletteRows 8 0x9a084d021e600f280b9201c42121217044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0915857b9782a3270a5a5178b78430592a87b56434112023410, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x38449586279760783607924aa564820178596a385612153032140,
    color 0x0356614973a98223495780a614a578250a486a494972119085210,
    color 0x04293853187a29a756897065698283a5091567326511447021340,
    color 0x03587242a76835749a84305369496704a32a13764912151062750,
    color 0x092a4892a67652643510898953a683a90575768a4713121053620,
    color 0x59078193a6436324867540146394730269aa86730922118578210,
    color 0x02a138634950947a78946aa26596917a280839655647123023140,
    color 0x42310564960769a8780465a5198068a5372573a98732114924310,
    color 0x04796a94786494586a357082a3538206a1921a985613127023140,
    color 0x743406a8392579a5870925a66378498a170233a75612145023140,
    color 0x289651774a0948a97484203a47a360a9716169575633152023140,
    color 0x48302952a764077538a056896458a03916797a825711342612340,
    color 0x6401a537955690a8140938378648902475a4a7319322161782560,
    color 0x03a67583a79740494893622584a792186a086a575612153023140,
    color 0x728037a6979619a53861a09a18720548a79a89275644126023410,
    color 0x4382069609a7a981387456562a897a84150645397a11223034120,
    color 0x16a765379483829a7925416478a4351a7082846a3805032125091,
    color 0x12a6491457879a78a53580a497436378219268575603125023140,
    color 0x35840129a569a8742a0675348652743805aa69785813219073210,
    color 0x237189a3544a87a97465898a1626480752a943675602113023410,
    color 0x8094571795657aa9562340a438937108469146270823182623150,
    color 0x15aa8692435783463a2970726182874a956982655607113032410,
    color 0x81064357692aa72979358095a370a879452278565643116023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2562] treecertify2240_2562 (by decide +kernel)

private def treecertify2240_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09a5143770638756284765146b936745890658a9b529112824310, (packedPaletteRows 8 0x3c024d2012500b10828283c121e0847024)) [(0x05829437345073b4942867698b117635980b3785a816212016340, (packedPaletteRows 10 0x16a00b4205a0424a02e404512028814c242e0853012)), (0x358a843774a565a3289460ba691160759239523709102142185a0, (packedPaletteRows 9 0x78087a205d02225011202689054442e210f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x78a44373089b673201a5794a7b356498598ab68025142b25370, exclude, exclude, exclude, color 0x65894377b738a1b0763a94b69023586a296583a015221619570, exclude, color 0x726843743b3a9396058a672908976a4189a679a114223017420, exclude, color 0x472537509866837a049255a8146097a889a3797123112082350, exclude, color 0x59a824509863a5102a789a746870354941538761241620925a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a1965247857586b81790976b38049b232478655634135032410, (packedPaletteRows 15 0x5e04270105500ba0815021a5015240a9010c4806210d09068425c141e0497012)) [(0x061ab7524975b57828a6908729390864732497855634135032410, (packedPaletteRows 13 0x178206a4035081a810d402a8a054480a2215108a8825440a60485014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07199359087b52874a545187ba7390325a78956a43112024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0153b4378467b978ab615076a28506937678b5239624121025840, (packedPaletteRows 12 0xac080d082a820340289201c502a220710848485c092a0295012)) [(0x678314370469a35b17856396b2b945a8054ab729b92a121027430, (packedPaletteRows 11 0x36081b008b8027a0224a022480b20208a01c42160843012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x029841a7680874961a793ab9389a7460973a856134221031420, color 0x869a43728647319a0715956a756382169a87339025141025840, exclude, exclude, color 0x56a7285b07265309ab885a093875417ba896598123126163720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b21746869517a6a0573857b43789056658794b5624182032410, (packedPaletteRows 11 0x4d080e8117280a8881440aa1215050382424092a0295012)) [(0x0ba71458894624681035653973874905697465285623172023410, (packedPaletteRows 13 0x13802ba805d20228817420ba045d012e8055280a9204c80a20913012)), (0x08635745b279976110a8a81754276805925a98475634123023410, (packedPaletteRows 15 0x4e082b01174408a1034a01a480d202b8a054420e2057050a8245c112e0849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0687a46427a9b209b971363a96b0477253b96561341a2023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789195432075463a7068b91360638745963a5792ab24112623410, (packedPaletteRows 9 0xf8080c022d2022811140299405c42161217048)) [(0x6198ab93207546536078a73160a736459354b7927024112523410, (packedPaletteRows 10 0x1b0051500ba40444822211110488812c242e1095048)), (0xa8b199482076455730a87b1350578346938ba7926924112523410, (packedPaletteRows 9 0x158080c021e00a28113280b9201c8096120b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa1ba3862095464596689179064a853563a94289023112423a10, exclude, color 0x9249316758b71b846b7a246a3498701b87a39a8043221071320, exclude, exclude, exclude, exclude, color 0x46087432ab49ba7b360387a509b8a5b35a16256125142023140, exclude, exclude, color 0x0369948ba177960b1a27864783609a813ab74562a4321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x014876a93840985a73968aa92172a68794073a625642113032410,
    color 0x07381a5794a74569382a90179859a487562895375624113032410,
    color 0x06295742a387857939128079628a094374387a9556141a5032410,
    color 0x062a5295438a7519986037a859870a645834629a5614132032410,
    color 0x062a37a8459058391768879622875469093468755614123023410,
    color 0x21a567349a9547602854a9518378465a984795234803112023710,
    color 0x0a21598a73606548381a298397a497268a0769455624175032410,
    color 0x0a41873620291a62759a859673759864098674535643182023410,
    color 0x63846457a27459129a60a7259930154a789a47350520136136420,
    color 0x433529468627687a2189707298aa9068453674350710541531620,
    color 0x02695368845775a6487390a798690528623871955614123023140,
    color 0x82756983498337a929016a6456347a058a5368270410142526310,
    color 0x027296784a95a5879058873163856904793458765614132032410,
    color 0x43827645594654710398a62973985706497538160810221613520,
    color 0xa238167a601597093652738a59053874a28659a75644182023410,
    color 0x5674563416a491910a572837903a9487269742a88710235235410,
    color 0x02a958843545783960a76782a7839406223a97655614115032410,
    color 0x56298347816078940a236963724403a5768a4657a915219013520,
    color 0x829217686350a5483859a71795aa75836437a6925604112032410,
    color 0x6a5453470749982a29805338a8097614a7413286a716212016450,
    color 0x4291867a8579a8946732351a67436905a27a65495603112023410,
    color 0x53892a6467a04670183926a78048371563896a544915229013520,
    color 0x9183a60976627978209aa5178806475a32738a465643112023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 2816] treecertify2240_2816 (by decide +kernel)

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
    color 0x965a089a58047a357426379884a39781546a06544712112062530,
    color 0x653851a43626797a9810a75889735387a69a96439402121023650,
    color 0x036856319aa570834a96718348957a938607986a4921221071520,
    color 0x75646234371a85856aa7633894620875439a58949301221017560,
    color 0x0267385a717690459836544692859478160389578511223043120,
    color 0x726869a4374584a51953679362a3a74586053768a501221013420,
    color 0x5067a544379683691827805438465837160499a6a412132927150,
    color 0x53880261a467a34546917024793075a6493734586991221031520,
    color 0x028150a3560493874679183492787539a607569aa961221481520,
    color 0x0187028a8674a39546523954a13657390487685a3992112462710,
    color 0x765941a26759803a57804296a98348657431453746021123825a0,
    color 0x078157998556308316a694384822753649046a916932121027580,
    color 0x567706aa7805388315836a2489796a45270351471942121026580,
    color 0x59860a4457075348a761842347a8635a2707a9833912121026540,
    color 0x784104a47938396502a789a589768935074976a55623112024310,
    color 0x90558926804a3257a630426a74110865947483597421313a16520,
    color 0x427547560986867a3a604563a24a0392758957315912191082740,
    color 0x363208aa95859378a4074926451677530989871a5612412012340,
    color 0x8a720a619567859467054173289763940a8534a94831221031620,
    color 0x519a54343796a034891867739622a715469647858602128025430,
    color 0x24803756478639387096a194a25a784306536a745615221014320,
    color 0x61594437948689a32817533671a738a6240a38595a02169027410,
    color 0x82853635906734a6159a48a729443608a97574367a01221415320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3074] treecertify2240_3074 (by decide +kernel)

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
    color 0x0a7487338a5986236a8630479754249701a942a56512196024130,
    color 0x049752169a7840a8192476893964a5670125673a5683132032140,
    color 0xa232075456839a67840968278a592803a73986455614117032410,
    color 0x078a5974853640a3147a29985672895706932a855614163032410,
    color 0x8279a603954a8545013879a5821591264624a3759710623143680,
    color 0x417539497882a8462038a76951a8a4975376a5495602113023410,
    color 0x06348599a628408417397a45a7439168790591685672125023140,
    color 0x417809668945a867725a3039a4801762895283765623145023140,
    color 0x854657844260a2890762599a3173468711697a387920135135420,
    color 0x327a94a60657695480135aa57697082a9923a5475614123023410,
    color 0x08743793a476a59486a54068289a46180a7958235612123023140,
    color 0x094789a4a32876a97483619075a30798a6a583475612126023410,
    color 0x08a79834372645a791509a937683a608768594735614162023410,
    color 0x03a63574a8964a988571602839770325aa7254835614126023410,
    color 0x05418438a760498a725698a7195674950367854a9523112027310,
    color 0x695524a60578a39187304a4967219547638a46917420123136520,
    color 0x4870a7a92954985702853a39467a8501965213875613142023140,
    color 0x4a604633576158938a7932402897389672a795a85a10214214630,
    color 0x593853a3474980247608a75369a7461826a14279a710215215430,
    color 0xa6317353682470429879a6981a5847963792a6855605112023410,
    color 0x28740a6a8301475938957676328539a80937a8516514221013420,
    color 0x474269681a9537542879a4a59868357a0623a7855601312012340,
    color 0x1086335aa46779a48075492a3959a7013638712a5642128023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3076] treecertify2240_3076 (by decide +kernel)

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
    color 0x0497a943157a23a8272185905868250a9479765a6513431021430,
    color 0x0a98504237860234875673a4693748a6073568914912125165820,
    color 0x01687a494579a5a4393582a042650837443726895982119032710,
    color 0x059864523487a274987160a964560a93863871451932121075420,
    color 0x3608405294587254a756308a640785a6179a63489612123173420,
    color 0x230476989708594a9820a745670a31564a6732456a11312542390,
    color 0x066a398437954084a119765a57838456270a14387522131026490,
    color 0x018953a4637484a6378290a192650839a73928a46952117072510,
    color 0x588206479a386459374190a740635478a4397a687911229031620,
    color 0x0187556aa7487439458a9084996a0421723471563962125026180,
    color 0x5860a83a697524947129367035640a739283798a6712151023450,
    color 0x52710984860734a4638647529a686792073a45896932115025310,
    color 0x5381097732046394a67582a4986724a30235487a49621150a8310,
    color 0x2a5105378989469a07a9526759478a05338274a65643112023410,
    color 0x76a987312841854a209675456346057985637284a901312542310,
    color 0x0a846826769092151497525a86a59438039471a88723131034620,
    color 0x07865a748320345765a98448527435980936a4725912116026710,
    color 0x73720a456a4856a45986273068a05438179985749813212013560,
    color 0x52735a4a488690948646379a1949162a8631a8527802113023540,
    color 0x7a387654373460145a13655982804596769a41289502121827430,
    color 0x947104367572985a06859489aa567408334a86525823112023710,
    color 0x6a9788a41259763a2584674563456908a5a463899801312024310,
    color 0x10973345a5866a848791607a990a87253236954a5642126023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3080] treecertify2240_3080 (by decide +kernel)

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
    color 0x04972582857239a8343a70659788370a569964a85611421031420,
    color 0x0494815a3678a065a98759137a695748a27984535632112023410,
    color 0x23839544a75903768aa89756467403891982a7640410152162350,
    color 0x3947075746058a89a4a6a518964895370283a6455612132032410,
    color 0x42870a9675054796a5987518992864a70389a4675613123023410,
    color 0x9a6302576a4918570647248955673904837984154581221016320,
    color 0x864401735a0a899546a587137827983642073a565622115023410,
    color 0x41730946497a8956a7809521802a85679786a5925623113023410,
    color 0x947657057264a4815268326a98a39406116948370820135135420,
    color 0x0948783a48607514365763592a943652027635985612197023410,
    color 0x013783a3a92564a4919580651984960578a746a35682172023410,
    color 0x067341576445802978879a128a6598240984a67556a3113023410,
    color 0x074987a6834a50254681a7359a963487537584265612192023410,
    color 0x0a3387195824504985a975a68496a378067894a35612172023410,
    color 0x0651a783a4a592647980a8169248076a589523765643113023410,
    color 0x384416a6745059876253a875106584927253798a9710213236410,
    color 0x0375429643a0a9489678836796489a73078a92635612112032410,
    color 0x5460379347938575842867679218416502965a43a910213216570,
    color 0xa25341796a4580682576891289a4856928796a255603113023410,
    color 0x586a9703470856651874636574a23597897a41251820121324a60,
    color 0x7a410896478254950689351a79867304547583625623112023410,
    color 0x86334478145037a60756962877052a948289753459a1221018360,
    color 0x31093a86278485670a59671859856304773495a85642112023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3088] treecertify2240_3088 (by decide +kernel)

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
    color 0x7542043a788695263a279096a83098a5214496786513157024130,
    color 0x0689837a842469453a9450941a5359a6875a36825712112023640,
    color 0x7354273a618290499a5871546068a573468975422911362045310,
    color 0x08648539474689a6973035a722730854673924a85612159023410,
    color 0x59368a575208922013864a69789306457a3486596712141043520,
    color 0x8793617a48a545279354145973a847960593482a6502112023810,
    color 0x0941a4786a27804878369aa3195698374a07a5925632112023410,
    color 0x4991385748706a803765a51980764598238576495622113023410,
    color 0x72a4398660459a1570485842909865743a4367198031221513620,
    color 0x019767588a744a6a8930a89122430a987937a8625632116023410,
    color 0x648907583205a673274153548293598a46036a78a912191048620,
    color 0x56a10647489a07452973a8831a5795460a6978250432112523610,
    color 0x9841849a8667a04570a6326750a9374682367a895732112023410,
    color 0x08914657542a78a75089631954783905a9843a625632112023410,
    color 0x79420588653a67418970a52460873495639476855613221014320,
    color 0x05127a0665a9a4347658982547a68415046871398513223937120,
    color 0x03549a46690745580672936858730546a26543897912112823410,
    color 0x2a78016395679a7946871094a28056374894853a5813221041320,
    color 0x674981347525a0543746a8168a7a53469a5387628a02112023510,
    color 0x847102567a7498a6356a4019506945a8294a27385823113032710,
    color 0x62785a634a1830939267a47954357896a78354615601281014320,
    color 0x78a14a832a9645689370153973947586a93568425702112023410,
    color 0x1037634986a5687859a0a931220a469539783a425642118023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3104] treecertify2240_3104 (by decide +kernel)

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
    color 0x087214956390a95618a9259517a3a25874037a465624136032410,
    color 0x01728a7643a09587386a258725695871063a51875624143032140,
    color 0x07a26495938785a93820a6765295860476389a455614113032410,
    color 0x018377249750a568958367a184839567032865475624112032410,
    color 0x368492a657a86492567078956073489514925738a510132132460,
    color 0x2194a348856827407956859177964a358a7538925603112024310,
    color 0x2336775a9a608561108597a8932072964a397a565644125023410,
    color 0x0123996aa07528893a5667815285647a0a3765825644113023410,
    color 0x84658692546382173650759a60271485934579a8a920143137260,
    color 0x0132a885a06539987256a79133985674042658935674112032410,
    color 0x0831749aa590657998a256328a7793824a0745835624115032410,
    color 0x0821568943767569389a20a7529905a1693167855624143032140,
    color 0x0a217368795065a82953787a248795a20932456a5684113023410,
    color 0x093172a4795065789253371a848597a30a2385475684112032410,
    color 0x0731a6894687599830a2a7935395840a682a46955624112023410,
    color 0x2971aa8480795380a79565197037859a448935a25634112024310,
    color 0x0a57894873935628a0691479a8965a0476793a545632112042310,
    color 0x40a933575a87256a78964363821871560927546aa610214214530,
    color 0xa63192747380456898526a371a98795a3829a5475604112032410,
    color 0x85aa836773404627207546a3507965183951628a691421201a840,
    color 0x43724768139798731698842a563984057a1859645605221014320,
    color 0x16834a97850a4676a8329a81749728650536a7490720113253410,
    color 0x7064a868759358a839601762a802a5947359a7425624113032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 3328] treecertify2240_3328 (by decide +kernel)

private def treecertify2240_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x062837947594a7524163940a2a8736953a6078a8697561152023140 (packedPaletteRows 3 0x3504225011240)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4354 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4354] treecertify2240_4354 (by decide +kernel)

private def treecertify2240_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x07362917a699548849528a053152a7a8206737452a9564113032410, (packedPaletteRows 5 0xf4807a1054a01a480d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4356 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4356] treecertify2240_4356 (by decide +kernel)

private def treecertify2240_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x049725a4a6585673486231870a796820947a97382a6561193032410, (packedPaletteRows 3 0x2520128055280)) [(0x04883574a697a682496321980a596930748a972a356561172023410, (packedPaletteRows 3 0x2520128051202)), (0x0243897489578a0425a9318a57a6a56374806a37592561162023410, (packedPaletteRows 2 0xa8807280))] [exclude, shareMany (0x024b3963ba70628a89376a75898a476507a658925641113023410, (packedPaletteRows 3 0x5600ae9005404)) [(0x9637a4678ba024b580135257b0827456b3258b6756411a3023410, (packedPaletteRows 8 0x9e004e082702138049c0135202e840d410))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude], exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4360 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4360] treecertify2240_4360 (by decide +kernel)

private def treecertify2240_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x034429762a978a56318a98085629a85076929728a43561153032410, (packedPaletteRows 3 0x1d1012500f240)) [(0x0788a9a24293645a4573978921672748609a65374a2561163032410, (packedPaletteRows 2 0x225011202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4368 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4368] treecertify2240_4368 (by decide +kernel)

private def treecertify2240_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x69784a3776a02645438109529a5852084967438967aa01123523410, (packedPaletteRows 4 0x6c083602225001240)) [(0x0a345a4798a6780463918758295a782954a0275639a561123023410, (packedPaletteRows 2 0x125009202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4384 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4384] treecertify2240_4384 (by decide +kernel)

private def treecertify2240_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4126539a8a75279462a3798a8617907864a537845a6560113023410, (packedPaletteRows 1 0x11280)) [(0x412653499a78428977a358689715305a6749a763892560112023410, (packedPaletteRows 2 0x130055202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4416 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4416] treecertify2240_4416 (by decide +kernel)

private def treecertify2240_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x03281349a6789a66475758a309a187475082a99a746562113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4610 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4610] treecertify2240_4610 (by decide +kernel)

private def treecertify2240_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa328045668797176a89a13073195907358462543867564152023410 (packedPaletteRows 3 0x56022b0095802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4672 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4672]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4672] treecertify2240_4672 (by decide +kernel)

private def treecertify2240_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0a98145a436906a274682579276a73186590573698a852134034120, (packedPaletteRows 1 0x15404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4736 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4736] treecertify2240_4736 (by decide +kernel)

private def treecertify2240_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0a382746984709485251a793a985675983a079264a8561132032410 (packedPaletteRows 1 0x15480)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4864 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 4864] treecertify2240_4864 (by decide +kernel)

private def treecertify2240_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x047338a198a495012566a1732a5698893456a0745a9562182023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5122 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5122] treecertify2240_5122 (by decide +kernel)

private def treecertify2240_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x478510899a302767a65a293586317a9a75802856497563112023410 (packedPaletteRows 2 0x134009820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5124 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5124] treecertify2240_5124 (by decide +kernel)

private def treecertify2240_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x099774a548324a6a5798361908373250794a6a34857561126023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5128 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5128] treecertify2240_5128 (by decide +kernel)

private def treecertify2240_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x02941578a8329506a498a977316a47a36850895a462563112023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5136 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5136] treecertify2240_5136 (by decide +kernel)

private def treecertify2240_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x089435167986574a9827a6013679a7403859493a825562112023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5152] treecertify2240_5152 (by decide +kernel)

private def treecertify2240_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0a78139437925a4286280599716a256a8097893576a564113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5184 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5184] treecertify2240_5184 (by decide +kernel)

private def treecertify2240_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a587089605a68725619247a3619397458602547a38961232034510 (packedPaletteRows 2 0x134009808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5248 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5248] treecertify2240_5248 (by decide +kernel)

private def treecertify2240_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x37854742903466859709258a2689298075469a42573561113032410 (packedPaletteRows 1 0x7820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5376 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 5376] treecertify2240_5376 (by decide +kernel)

private def treecertify2240_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x28567562347498a97186a305184a37037465a95a937a91241016280 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6146] treecertify2240_6146 (by decide +kernel)

private def treecertify2240_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a73184935846a0a2766785a9943a79378128915723560146023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6148] treecertify2240_6148 (by decide +kernel)

private def treecertify2240_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2796453a347785053a880925656908176394a468913691212014750 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6152] treecertify2240_6152 (by decide +kernel)

private def treecertify2240_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x14a76395874482729a83a59926157520a64838594a7560113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6160] treecertify2240_6160 (by decide +kernel)

private def treecertify2240_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2483a03776a47589608195665a29395480a79786513561221013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6176] treecertify2240_6176 (by decide +kernel)

private def treecertify2240_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x14a72867543679a65328a90759182854a97683a2657560113032410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6400] treecertify2240_6400 (by decide +kernel)

private def treecertify2240_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x120a39348a95465a89386507861280759642295678a564113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 6656] treecertify2240_6656 (by decide +kernel)

private def treecertify2240_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8910373767a48a2656a598098162078a4592239a467564113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 2240, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2240, 7168] treecertify2240_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_form_goal 0 4 [524, 560, 2240]) := by
  apply from_cover_form_goal 0 3 [524, 560, 2240] [2306, 2308, 2312, 2320, 2336, 2562, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6176, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 2240] [2306, 2308, 2312, 2320, 2336, 2562, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6176, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2306])).mp certify2240_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2308])).mp certify2240_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2312])).mp certify2240_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2320])).mp certify2240_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2336])).mp certify2240_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2562])).mp certify2240_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 2816])).mp certify2240_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3074])).mp certify2240_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3076])).mp certify2240_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3080])).mp certify2240_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3088])).mp certify2240_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3104])).mp certify2240_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 3328])).mp certify2240_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4354])).mp certify2240_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4356])).mp certify2240_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4360])).mp certify2240_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4368])).mp certify2240_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4384])).mp certify2240_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4416])).mp certify2240_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4610])).mp certify2240_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4672])).mp certify2240_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4736])).mp certify2240_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 4864])).mp certify2240_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5122])).mp certify2240_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5124])).mp certify2240_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5128])).mp certify2240_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5136])).mp certify2240_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5152])).mp certify2240_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5184])).mp certify2240_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5248])).mp certify2240_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 5376])).mp certify2240_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6146])).mp certify2240_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6148])).mp certify2240_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6152])).mp certify2240_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6160])).mp certify2240_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6176])).mp certify2240_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6400])).mp certify2240_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 6656])).mp certify2240_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2240, 7168])).mp certify2240_7168 ht

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x0943a8a83512a9275683704665478726089b897a5612413013240, (packedPaletteRows 9 0x158809a1035022e804710278420c12060857012)) [(0x13784b9465472b6b9207b981a9836b67983217865623041013240, (packedPaletteRows 9 0x3820ac041d202a811130099405442120901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x17347873b8269120b694194b67a8697329b5756423081013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38249789b52a9b3013b584b8796a4789978b656124071014230, exclude, color 0x7576a341a65386506b379a596449b2a595b3a8b212013017260, exclude, exclude, exclude, exclude],
    shareMany (0x3457861794237a85b2b9a425a9b042b5978675839b12013034710, (packedPaletteRows 9 0x78204a0154420618170902824341082028d012)) [(0x2b53678574186368a94625a774a07586439a9b289413012025310, (packedPaletteRows 12 0x2c101d402e9017440ba1025042e8091280a8810c30020289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4239652743669a7ab6094b4717083945942a77a013512512360, exclude, color 0x752154627138391a689244650864ab7163a8792314052076350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x27563716b4386a896ab9744ba850a2439b8941baa513021021360 (packedPaletteRows 12 0x8c1016021e880f4207a043d011e804b300594034441a2101014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, color 0x02378954a1778561068a78b54ab5801789a4556631223013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x458946725947865635735816014738b99b618a7123012023450, color 0x1573584a16297a685676a983085374297348a49242031015260, exclude, exclude, exclude, exclude],
    shareMany (0x325a577534486bb406782168ab2874265a91b6a49412031017530, (packedPaletteRows 8 0x3c0435022a601511088422412220481014)) [(0x3497356258a7b92b18b9768b6430496b275b281a5617031014230, (packedPaletteRows 14 0xf1009480aa202504228109402694054900a240f108a86044122a0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x873b8237a1396a209648767a9b27986a9862156414031014230, exclude, exclude, exclude, exclude, color 0x957328415694881936a6ba920a36589ba15b4b8263021013520, exclude, exclude, exclude, exclude],
    shareMany (0x8251837a9782b397a56483345a10b423a89436576712017054210, (packedPaletteRows 11 0x5604230105420aa084c902e24130c098244c10820295012)) [(0x70582a39143a2894695348b6817a5698270435679412014765210, (packedPaletteRows 12 0xbc0456012e811540489802ca02e211110238425c122a0495014)), (0x50a24983128b7b93637849398169765238043675b812014574210, (packedPaletteRows 9 0xb8206c082e022a6015280a92014481a1213084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1788a7452839a359024675976283a146789695185624015014320,
    color 0x50967a43219698a3a761544125732597840784a98613026425310,
    color 0x239894a77692a153051a686827a8a495367176545643021014320,
    color 0x9487356354569847890691723528a21049758645a812036721430,
    color 0x865a266384937535490453a62194aa794827a5194912013012860,
    color 0x945384275979a642396802455640167835982517a613012718340,
    color 0x478397723a142869a4a896a5827015a4983916a75623016013420,
    color 0x3767a45968825a46983576a6489028917542534a4511023023160,
    color 0x23542638a475649a09687a968727a49685187395a711023013420,
    color 0x2765383738569a6789a641465970824593779125a114021024360,
    color 0x655739a4416278969145688a7930483592a138a7a722031015260,
    color 0x74945829638174389a65278012896a27961a36595601345012340,
    color 0x325216689445719764a578234a60487a9567a9848613012052910,
    color 0x48923a8294a7837456276567189016574891a4685635012012430,
    color 0x3452566374467a87a7289178a39069428a581a549512031012630,
    color 0x52494a37713627a8890542638190873549aa67833a15012925710,
    color 0x482a94787512a54909a7346784a2a136875165985632069013240],
    branch [
    shareMany (0x86725b4392453a9450796b1483709487123b9738a312615018260, (packedPaletteRows 10 0x17020d4206a0404410a20530c048484c1202088b012)) [(0x68ab57437635132904937137429957462ba596a22812061014530, (packedPaletteRows 17 0xd8089c0245402290114408a104504228111404a9802c80ae2217108b8814c211e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x76126a9544389027863964a8580471693756489215013a37520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68575614927328634932a6a498104657835a4187ba12013094520, (packedPaletteRows 10 0x1b01078027a80452026480f108a8244c11260841014)) [(0xa240a56139b8b769803b471574676b0a993ba7265642113034210, (packedPaletteRows 12 0xbc1046042b01138022a80150822820920288883c21220291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0381974b8a8764967a0621a98073929427368562a3114042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3952a77442688934b5739aa69068951a417548366a12013017820, (packedPaletteRows 15 0x46082f02174109a012cc0164805120288814422e120f084b8282412020297012)) [(0xa9514765486179383472a929508269745b7a45388512013032610, (packedPaletteRows 13 0x158203c0856012f004d4809a015c80ae20490c048245c10820297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03979a154279b8422b70a475b85b03a7967a31545612351041320, (packedPaletteRows 14 0x2f04158083a1045011a8049240690144411a205108448223410a2028d012)) [(0x74908331235b85a9b69018ba6a06b5934639b4a55624112024310, (packedPaletteRows 10 0x1f040f8087c023e0092810d202a8421410a20495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2326a75a99b16057145b98a46b5389894736256183042042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23545672867a97b68341684a304a26587157482aa713021014530, (packedPaletteRows 12 0xbc0816022e821124098905c44221817090b8284c09020297012)) [(0x92604a4a137b38ab7680746b880b36a74ba547615613221014320, (packedPaletteRows 8 0x9c083e022300938022a401502228097202))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3236b7651a70a5b744586a947a5826874652356112083043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a74868221596a91785963526a70647185a935649514023034120,
    color 0x02378615a96973826475a5198479a3680984752a5634112024310,
    color 0x2146728a636981079251987a5a5396478435789a5631042042310,
    color 0x95a76858245a67a208249731798869a7153473654a12014019620,
    color 0x435297978265374105a463a2654a649577654a19691102303a120,
    color 0x52694a8a37594693085274456a908417627341897113012862350,
    color 0x82576a97236a6493a547a748905a4687931579464613021015320,
    color 0x23a6299a567454310a584a7820485716986913a47918023513620,
    color 0x2754a6697416480927a598536a48159767a64928853103202a430,
    color 0x4357966845856409284391427287a61953658197a712013032640,
    color 0x7257983964645908725a864a74935a18623a4859a511032032170,
    color 0x42521337694a935809a518846a27a89534637654a816021041320,
    color 0x13542765386796482a709484a95964a587864593a902113032610,
    color 0x2a6415793871847a0359a4689a947856257342a69612013032710,
    color 0x1364682a3796a153495884275759a40869a845175607221014320,
    color 0x786245813274a9a95861946a80536a92453941a74a12031035280,
    color 0x03591654a7498a7804528a169a730485664a57399023112726310],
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
    color 0x9563951369738568420481728527947082659645a221031741630,
    color 0x7068a54923355342a2978415798985371a0374656421014817320,
    color 0xa532342a625746890847597498a957148a3375468911026063120,
    color 0x6437542a1389986a07846282a957a08365937645a521014917320,
    color 0x748247957a035834a5805624619a7a03697a63195612912012340,
    color 0x589036789a4815a67867a930a79105a6798375649421223013520,
    color 0x84a7a39327286a61599487a2685079543a63861a5614021014320,
    color 0x7654a7289407a338918056a92688063a5743851a5614221014320,
    color 0x59679a12685964780781a349a278a56743937465a321021051620,
    color 0x4632589506989573708924584678790634537456a612112072310,
    color 0x843767291a53a1987014a9298670a79463896a855634221014320,
    color 0x8a83257354196a9a7627498049678a8953669a755601412012340,
    color 0x50542989631827943768a3297a473984a5037654a721016416520,
    color 0x937458892578a3183976a1246756a407958a93655601221014320,
    color 0x59a16264a873528703287947958867a519437465a821013034620,
    color 0x0496126a7a8295735a8973839a1283759a037456a712016586210,
    color 0x46355624a7388952086a7275a81148735a9374659a21016014320],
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
    color 0x46794552943861865103786978265a78294932752511023034160,
    color 0x4a53949256875a370365a9897a1624a9816278347821013014250,
    color 0x965387735468785a4379a121a690457988a94526a612023023510,
    color 0x3296678403a948a39042a815987a0369782739165671412012340,
    color 0x2a69326495528a738501a827485a93486a9576438917041071620,
    color 0xa366a7257a0593876940928745650984a79283459813112042310,
    color 0x38294748791935648a736aa9328062798756a8495621015012430,
    color 0x591798a7634568453604912831903576883456276912024723510,
    color 0xa3429518576362430968249716550679a4628a97758311204a310,
    color 0x7a598647569338a761045a235a403674846781238912021421750,
    color 0x285463879a313957072948a198773568a4879a255614012024310,
    color 0x34882a72512193a6839a04866497a016845476535317023697120,
    color 0x27487a57833951a85365a29445601a89742196789a13012042350,
    color 0x134a754a272569916396516542a08675a56a89377983021014320,
    color 0x79a486541365194539a167a397203746828349a58512025023410,
    color 0x348863572754571a7a09319347a056348658a194a412021928570,
    color 0x2745876449a3693a0589279a761a39876125986a5631012012340],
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
    color 0x3862676194745259a845317aa46041a5879875369712023031820,
    color 0x208137a6492187a975968a4569a84576063748925931012624310,
    color 0x6087419a2391942a179268465536974808a56374a231052786310,
    color 0x298a596a176475388602794650a478365632758aa731012512390,
    color 0x491846576a2538a87306873a791359a4761375646912028014520,
    color 0x36513892a786917a950782544654763892843976a951012042310,
    color 0x87418335492351a629976a45663a47958925a6845701012624310,
    color 0x468287396aa5925651437879607a581499a314768612023013a20,
    color 0x76a145a38481926308795647939586a7484936525621012024310,
    color 0xa9656a376754745808936a8493087529427a39814512121023760,
    color 0x80497586193a562727a498465a9453780935a8266a31012724310,
    color 0x096498583727a4641a7985613658a4793506439aa712021518420,
    color 0x4892346a2518a7387a746980974a83695a7536925601512012340,
    color 0x23775615389a5768739842a96438a9057826a4355604112024310,
    color 0x3645874271a198547361a58620842576997253682519023093410,
    color 0x3a78a956613a24734685975190564329a93457827812018025310,
    color 0x3273879a14926189a516379a803a8465979614585642027013420],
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
    color 0xa27365659475689287047248793564139a8938468411032021570,
    color 0x3144969a38a678620375a5781614759a88759a465622013013420,
    color 0x357835692467957a418aa86490419a58671a46896912032021530,
    color 0x8375134621396598a657917a50967a83474a53695642012024310,
    color 0x9476823695248773a5a983517a908574196463578512013016420,
    color 0x03423762591853a87579a08594270893593a68745641a21014320,
    color 0x38628a675354917163918a4560876a3944a31786a912052042350,
    color 0x24792a6859178356847a7965203a84679a4853965631021014320,
    color 0x78306a28565a9583a54069248409736a814a98765631221014320,
    color 0x56a94337278589670864a63593706415974a51634112012923780,
    color 0x7346a82915736589087a29658807a493593a57645641221014320,
    color 0x598815479223a869a20436a68793569a178463577a12014064520,
    color 0x8591a3369a254173450647951866953a8a8364956a42012028310,
    color 0x86423757699132a3757a4856406943785384a9564512012086310,
    color 0x08462738652167547894a27955783496096435814513021913620,
    color 0x09634a377625a5768964681595987412027941834a12013523760,
    color 0x143224976458978aa65785a720a79314871648a35632016013420],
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
    color 0x56a34593a4729546890174247860297815a859a3a711023823540,
    color 0x8a5364673974450948562497592518a6756879237a11023023140,
    color 0x45536734976a7407a96269815a13594682894a318612032021470,
    color 0x28573a97a592460463815624878026459973a8656911023453710,
    color 0x976a8945685721368407232135603917856734956812014534920,
    color 0x13a81494357a9667057a82a85613978a627983545642012024310,
    color 0x74667a84352531583982a4859036478959a48376a512012096710,
    color 0x7389248279296a654758495670548637aa1673595613021014320,
    color 0x08449772696a35175a809a425698057a4a8756195621321014320,
    color 0x67007338a0963584a692975484839a7602a958375912112624310,
    color 0x0493728a16833994a8608a96263409a87a8364915621721014320,
    color 0x7946922546568347075382a918738a47169375468312015019420,
    color 0x79748a15433267a92a569084175956a7862a43975603112024310,
    color 0x937a6984a66189750647328372538746953724a8481201a023510,
    color 0x93a65847291368a9746a246758340576975843915601221014320,
    color 0x73748936214885a59643645190643579893687525812012026710,
    color 0x6829395619727aa04578257460a87453698356a15641321014320],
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
    color 0x5688563797354239a7016479a42039746a2483191621051428350,
    color 0x6aa1433796953a0876544728173094a8282647395421016827310,
    color 0x3a762a14659864790843427190a976852863497a5421013832610,
    color 0x2588376a954a73092647a465387046193963a7487311052428150,
    color 0x76549837583684532906549365101374968a9273a812012412750,
    color 0x2670a5347236a3678a54701578a03a586943a6825648112024310,
    color 0x460804370a36a647186a5776852734980735a1249a21521821360,
    color 0x249823987a63613aa479a85620395a876356a9185614021014320,
    color 0x9854a6371794a902576857316a698504374635296821312025410,
    color 0x043389a876793681a059276a595743086689a7345614221014320,
    color 0x6839372904953a72615aa475659486320182a3594001741521370,
    color 0x4958a237574674160695412a6486709538256798a3120a1812740,
    color 0x3450a67398a68395a94250685916893a72a183565612412012340,
    color 0x6942178a386976a90a7865564573a4189a5983724812012052360,
    color 0x183a4594386a67a398712476578396054416a7955605221014320,
    color 0x78769495239aa8048571a84254a538796351a7895612021014320,
    color 0xa58637634593470421678579a79034268176a4894621051921350],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x3985a562974627a7a3851648342a91041758697435a861023014720 (packedPaletteRows 3 0x1e20268813420),
    share 0x2a348171948257a69658479915a70793685a48795a2563012024310 (packedPaletteRows 2 0xb0415480),
    share 0x243538687967a76148a954267a93015794865924187a41032025130 (packedPaletteRows 2 0xb0409408),
    share 0x3217359687a61a2980845791a8758679435a9453a82654012024310 (packedPaletteRows 3 0x1e200f0405440),
    share 0x725869a8a632a699457018347463283508746937456a91021413520 (packedPaletteRows 1 0xf808),
    share 0x29431755127a863845305698478a416849a76748a529a3012062310 (packedPaletteRows 0 0x0),
    share 0x8643295528a3479657aa9547646507a3619891367827a1012012340 (packedPaletteRows 2 0x234011820),
    share 0x86433959a8704957156074669287547023982738415a51221018360 (packedPaletteRows 0 0x0),
    share 0x826a28437684592457903a1953a70397486551439a8a61021713420 (packedPaletteRows 1 0x11808),
    share 0x09437a6268a5791581a7548a7249584396a084179a6653221014320 (packedPaletteRows 0 0x0),
    share 0x2934548374a566857a7615885367067342a97a86913911021023450 (packedPaletteRows 2 0xb0105802),
    share 0x0134647399a727a65a89051627a58549a037195a764562321014320 (packedPaletteRows 0 0x0),
    share 0x46043299275258a759683014768a79578461a937546a91023183520 (packedPaletteRows 0 0x0),
    share 0x629a48317583a69a5792845607416597486a8935a27560112024310 (packedPaletteRows 0 0x0),
    share 0x29a69a77238315953788562a4456048357a94a59687681012042310 (packedPaletteRows 0 0x0),
    share 0x153a4a723688369a9759841742656849a03591853a6560221014320 (packedPaletteRows 0 0x0),
    share 0x823425aa6786a52467834514a93707683459531678a951021013620 (packedPaletteRows 0 0x0),
    share 0x825a6a93747367653051749a7958394852a62364158981021021370 (packedPaletteRows 0 0x0),
    share 0xa20957513637889732084691746593584a673869725564112024310 (packedPaletteRows 0 0x0),
    share 0x438361867679a758a079542a91459047536834a5986562112024310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 0 4 [524, 560, 2368]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 2368] tree2368 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1060, 2240, 2368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1060])).mp certify1060 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2240])).mp certify2240 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2368])).mp certify2368 ht
