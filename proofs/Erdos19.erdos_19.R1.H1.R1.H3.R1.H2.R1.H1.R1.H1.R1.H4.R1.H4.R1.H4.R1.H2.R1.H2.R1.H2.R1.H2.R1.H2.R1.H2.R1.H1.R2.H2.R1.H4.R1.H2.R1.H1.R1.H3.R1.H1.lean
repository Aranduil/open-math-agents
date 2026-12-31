import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1092_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0751a386492973a23952654807b9583a5694a3985612164014320, (packedPaletteRows 20 0xc805e0203008f4804a010c880a0a17048a8184409119016c20a5405a8821241690474605a211d0916824)) [(0x3ba8ba0128a7939724609376b865a2897b4476b85613621041230, (packedPaletteRows 18 0xf04034804a014c882a2415110a8825440820a0f04848210405298416a8045100241251808848)), (0x3a887b0192b75392734056749b46b2b97585b98a6413421051230, (packedPaletteRows 20 0xae000d202684154108940448816404105078243c10820290c80861052a029441492004825221150914824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08432a73a9985295737350648653a8694685a56111264041230, color 0xa97591561742338529087546490345768643a70212801a81320, color 0x0a72819b152864326804a974567452ab927645a3130a1671230, exclude, exclude, exclude, exclude, exclude, color 0x07398297a12a634b7669b0aab918039769a7b56411436041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29aa183743507a397651679b24456b76a682ba355601542021340, (packedPaletteRows 21 0x58209a404d008e44152108890444422208d10218481c09060248c80b6104300855012a2015015a481d090e842)) [(0x3892a476134057a4579b18594612871a398b1a625606235021340, (packedPaletteRows 22 0xf00514808a1034a00a441721099015c442e120d084b8284c10aa0608c20b6015aa02d441692074812a302d090a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x734b8602b9724931640547892aa837498157656112639018320, exclude, exclude, reject 86, color 0x29837594b6b457b60342789867a793732816b60114502132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2638035487a9387496a96739a8789a4192a6865107241021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213088b65824a779a6a07b9312b7657463659ab89412053613520, (packedPaletteRows 16 0x2c20550406804f220889044410e20550904828241212085501495010244251812848)) [(0x42a8908631a32798347094358ab7a57461b45a92a615012725130, (packedPaletteRows 19 0x261013010d4802a1034a022405312068601c121e060f01236405b00a55000a1055014240951216842))] [exclude, exclude, color 0x2169063358286b9a8038972ab757467956ab148a12053713520, reject 85, exclude, exclude, reject 85, exclude, exclude, exclude, exclude, color 0x8410243a56678ba2604972892157467568391a6318053713520, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x07bb5a765848b83493286047a5926563172a99a214013236140, reject 86, exclude, exclude, exclude, reject 86, exclude, exclude, color 0x48a057293812567a83196a2b589678a84137506712043513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0729415a3168a94378258970b9137059668952745616432042310, (packedPaletteRows 18 0x2f0115480a94044300a121508488243410899010c02b5405a809d2096902b4605a21290914842)) [(0x047a462239118b8b3772b9509a7b507983987b465611352042310, (packedPaletteRows 16 0xbc022508128215280891054842a404d12068821c40a60912a0224814230210912842))] [exclude, exclude, exclude, reject 85, reject 85, exclude, exclude, exclude, reject 85, reject 85, reject 0, reject 0, reject 0, exclude, exclude, color 0x49512b087393534b7642b2947a3268682359756018165012340, exclude, reject 85, reject 85, reject 85, exclude, reject 85, reject 85, exclude, exclude, exclude, exclude, reject 85, reject 85, reject 85, reject 85, exclude, exclude, exclude, exclude, reject 85, reject 85, exclude, reject 85],
    shareMany (0x83a0975571246938a1a4980356b67129857247ab6012034542130, (packedPaletteRows 15 0x464023010f120a84854142e091501428093b202d8412a80b5105a482d2096884)) [(0x23aa91057124673b15049b73589b7b5a8928479a6812034542130, (packedPaletteRows 21 0xf4208a0154a02a440121089010c4122205708498243c091d900cc2066084aa019440ca106490324419208e884))] [exclude, reject 85, exclude, reject 85, reject 85, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 86, color 0x830a45a397754210289716ab94179a84475839b212503143520, exclude, exclude, reject 86, reject 86, exclude, exclude, exclude, exclude, exclude, color 0x369b0a89b146a2461408359687179a86b936a70213024a43120, exclude, color 0x759806a547316a58230765954669428a27684a0132013432150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24ab8678b31057362110864a759350689a4b78625615234024310, (packedPaletteRows 21 0x94807a100d042e4417210a9015440a2181504278124b20258412c0295404a8825405292074824a40ad1216884)) [(0xab87b1467a8053512a2054917698309ba427a5685616235024310, (packedPaletteRows 18 0x2e9007420ba0825009a500f22088823421220490c2096015aa0254416a1095014a44112086884))] [exclude, reject 85, reject 85, exclude, reject 85, reject 85, exclude, exclude, exclude, exclude, reject 85, reject 85, reject 85, reject 85, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3a6b7204a82558b1612876a87489351b7a56465024136014320, exclude, reject 85, reject 85, reject 85, exclude, reject 85, reject 85, exclude, exclude, exclude, exclude, reject 85, reject 85, reject 85, reject 85, exclude, exclude, exclude, exclude, reject 85, reject 85, exclude, reject 85],
    shareSome 0x3a87601ba9227927a681b95445669b387146875a5702431041320 (packedPaletteRows 19 0x1f002f10078203c015d2026441111008825c3022120d084680a43202d8416c0265402280ad2094884) [exclude, reject 85, exclude, reject 85, exclude, color 0x0a461b5673382b440791ab7a85a49b79246589a128602527610, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 85, exclude, exclude, reject 85, color 0x7a2406594bb6316789354722b9409a5639a5b651a5123034120, color 0x764240358a01b1a855647ab78a7b30237485956181235024310, exclude, color 0x25897636a73526993714867904857641785628b104132024530, reject 85, reject 85, reject 85, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8126304a752983a672705a934895a57464689572b713012465130, (packedPaletteRows 16 0x8d0046402301154801a100d008a1814c20b6085b00ad4400a10b50152482d2216902)) [(0x3b869078a4a492a45890215b637584ab812984ba5611532021430, (packedPaletteRows 14 0xf8007808694034881a405311008823c1226061301495103a481d220e902))] [exclude, reject 85, reject 85, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 86, reject 86, color 0x08a479329764637b51230ba59951574686594a4214032162730, exclude, reject 86, reject 86, exclude, color 0x483aa8769073294530a952765890a812785a656311542021430, exclude, exclude, exclude, color 0x387204294a78493a2098625956896a6a581375611a453031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 85,
    reject 85,
    reject 85,
    shareMany (0x268a77814b03734a194528b967ba892ba1b79a535605143032140, (packedPaletteRows 15 0x16800b01058026a401d081a805528018814421020a1704886104300954212a02)) [(0x71492829ab056ba3656371a5843b7418ba157b495606235041230, (packedPaletteRows 15 0x3e201f041742099105480a22041050a82134051a0250c80860142a0094404a02))] [exclude, exclude, exclude, exclude, reject 85, reject 85, reject 85, reject 85, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 85, reject 85, exclude, color 0x04a49379a8247b5939748a2567a580231879565118352021340, exclude, exclude, reject 85, reject 85, reject 85, reject 85, exclude, exclude, exclude, exclude, exclude, reject 85, exclude, reject 85],
    reject 85,
    reject 85,
    shareSome 0x28a4609b26b5813678a93b450278a049a563ba685615123034120 (packedPaletteRows 12 0x2c044d2012501521018904c301e0907042a8183b2029840ec10) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x67089216493873238a6751445a54a780a85790a121203536210, exclude, color 0x0594179b884136457239b05786b55782b6564a8122034762130, color 0x2a740946b637198a3896507b750578648759a56319182024130, color 0x870b9246553a63a603b5897356a18b529578a7a122014832160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07368994a718347ba3b1a50635b2a0b59a154b975622451012430, (packedPaletteRows 10 0x26900d28069012448222211104888114212a0856c20)) [(0x347189983b6042196ba8069575a04a58bba594835621253023410, (packedPaletteRows 14 0xf20178024a1055042e8043280a8484c211a090d042a8183b201d840ec02))] [exclude, exclude, reject 85, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x92437618a7853755a29148a9a5976842978a606101064542710, exclude, exclude, exclude, exclude, reject 86, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa178026537b94367702a89649ba4368512496a155615032412370, (packedPaletteRows 9 0x15c00ac405601224049104b8603c142e0850c02)) [(0x028a7b143b4759b83509a824536ba395762a318b8914102523140, (packedPaletteRows 11 0x6011b00454206a0154a01a404f1206881340499900cc10))] [exclude, reject 85, reject 85, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 86, exclude, reject 86, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x02796945a5832a6518650a9753684769bb6478237a11042821450 (packedPaletteRows 14 0x2f00474202a085d008e441320238905c40aa091504238120c05060256c20) [color 0x0683614a7b93a4545b90a67b4328451375a4259122017372160, reject 85, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 86, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 85,
    reject 85,
    reject 85,
    reject 85,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5609843812a376297325740a989a4475916457637012018365120,
    color 0x469a603987025a172428517a4985a843013a45765472136016320,
    color 0x9824a339484678267970a186255056a495a794836712103513420,
    color 0x1769453265849219a8a768159a7780a63a3487695603521013420,
    color 0x645809a382759576429056a38742a71483614a879012016342150,
    color 0x4239a47618293a72287594a68a7517a8017846536505316034120,
    reject 85,
    reject 85,
    color 0x85601769a934895704715a822a67135a9923a8565631248021340,
    reject 85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1288 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 1288] treecertify1092_1288 (by decide +kernel)

private def treecertify1092_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x093a5ba12a93782874347506846796907587538a5612461041320, (packedPaletteRows 25 0x179001a404d08228113402291054842e2417108b8825c408e180d084364043082d8104a808510524829211290424605a212d0912824)) [(0x7438b29b5730a6128735a9b43695790a467a56b96416241015230, (packedPaletteRows 24 0x8d003e402e90034204a042500a2500b21089011440ae108105038244c09160290c205540128825241090804824230151090848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69b755a23ab0177594645a46b28026373146848120431216350, color 0x68b1074a9787bb36429736a3298a0894724565a210136218430, exclude, exclude, exclude, color 0x4568013a13b8935968764a289569a4259a5640b210321451380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36798042986a1b45b1a7b3861a357b8a98214b6a5602432012430, (packedPaletteRows 14 0xf040d40879084c809e120f03078093b20158414c0876012a882d20528c0)) [(0x87137b923a8025a5923196786452845769b648155604361014320, (packedPaletteRows 25 0x11c00ac1015201e840f4087a0154880e4055120b8845c410a120908498210c0c2a0494c8016105b0095440ea0294845240a90914842)), (0x90153a63462b8512a89268177582645768a743956704301914320, (packedPaletteRows 22 0x2710178409c042c881e211510488815c300a0a0f048b8215b2009840ac0816015aa00d4414a02b4905a42192054842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x20464735794b17a5896a298a616879a5629875a101205826b10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97230641386857a98507952446b8957462ba7948b813012526130, (packedPaletteRows 20 0x9c400d201e8409408391054481a205503066045300a95014a10b50152422d20468c0a448521415090a842)) [(0x98b0334a6597a22a4b108347479a8574662418b9b812052719530, (packedPaletteRows 20 0x9c80452022840d402a94034808e240710868813c302a121508418283410959016c0865403230290a14842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x2a3860469855172989a02838765746376159410411023436520, exclude, exclude, exclude, exclude, exclude, color 0x45b3071238794975306973a632b565a5176b2ba214014652130, exclude, exclude, exclude, color 0x347a892834a47597a06b395a7864a7728951a06112032512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092342a138289b4b897650a5684b80624674b5285613519043210, (packedPaletteRows 21 0x178041a40550226804f21039015c411a204f090782854121a084f01476013a80ad211490474814a300d108e842)) [(0x072138927b93a543869640a4928680372b5623975615145012340, (packedPaletteRows 19 0x5e0092840f4081901544222204d084b8214c052e0256c8046043aa02d2112904746042212d0914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x01274293a2a97a8a850659a4480729378952456813513043210, exclude, exclude, exclude, color 0x35b705a91487546082a168b4426857987542b64213013273510, exclude, exclude, color 0x6390a314a357856489a7a194087643b27649595210215423610, color 0x01242a3b98646587950b5894690278379652b56813513043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273081095174636a9889a3546a957546817a5b76b712032642130, (packedPaletteRows 19 0x16201e8401210a8814c3026109105048242c09220256c80b6101b02155016920a4845a412d1216884)) [(0x9365410821746a341707a356ba587786a542a6586512032842130, (packedPaletteRows 27 0x4f002740139009c404e082702138089c021d02165001210a8905c420620910c048245b202d840cc08b5405a882d4216920a4845a412d1216884)), (0x5826910379b4624718067259a8b57736158ba3749a13024543120, (packedPaletteRows 15 0x2e20229011402691004841a4055108b88154122e0248c2026045aa02d2416904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2856016b827053b75854867946579b361a3b47629a10432142350, (packedPaletteRows 20 0x2c803e010e84114088a015ca02a404312018815c302e1215042a8093b080d804ea80b5104a411d2050884)) [(0x924a673ba83053275868b19446585961a1b586a25010342126340, (packedPaletteRows 22 0x278013a007c804e20270413802ba4054881e210f10418815c302e1088c8076105b009d500ea1075011a409d120e884))] [exclude, exclude, exclude, exclude, color 0x90b746238147b9230a9585488ab5471538764a6122103543120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26879304ba3a71a7b282699728b047865b3145875614361014320, (packedPaletteRows 21 0x58806a043500a2420712098845c40a60915042881804052e024ac8056102b0215500aa2095015248152056884)) [(0x7a9389bb364278a76302596528940785614596875614351014320, (packedPaletteRows 21 0xfa007c0455202284154081a015ca00e405310428605c242e108d04888184b20098114a2024905a42012096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a470556891462ba878212374684937635674b8103521013520, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x720a988179645845769345670953644365198a6123102423170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2158039b7378a9a658039847479a65746a6874956b12012452130, (packedPaletteRows 18 0x130105802ba400d08068057280a9011c480e21170c0b8484c092a0254c2056045288194048902)) [(0x29ba50378387b195b8408a9334a955746b8194a56a12012452130, (packedPaletteRows 19 0x16009e9007408794054882e204909048281c122e024cc2066043300994400a106501324819210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x572137b4628396875408792341b6466ab587189013542021530, exclude, exclude, exclude, color 0x71682087aa433a85129574398757469527a1869013092452130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4152798b763087a3825a6463847897463a2635480610215435210 (packedPaletteRows 21 0x174801a100d022a8045280989034422620570c0b84254109e0614c20b6045b00ad440ea02a4905a422d2096902) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x21557967a805a423798a538657a287738916406410321431250, exclude, exclude, color 0x714a83b795984862528b7952b66075b92817506310341521340, color 0x8194b7743035a53844646b9760387532651875a210261721340, color 0x274a53b3889671a46a218675a06785658243706310214524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x617a2b438942b9570847569a4675016a973b19628913203623140, (packedPaletteRows 16 0x5c020d082a501521079015c4216208b08498242b0215804aa208508224815210a902)) [(0x65072a439842a791084756b549717568993157628913203623140, (packedPaletteRows 19 0x36401b010b4805a105d022a2115104a8815c12260841014a6105b00a94416a10b50122482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4b7a8083b769739240b2a43503895792a376865116246023140, exclude, exclude, color 0x2987054a6792630a597a37868a374664357a256111542023410, exclude, color 0x38698496745694702b45827456b59816a267970113203523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4692b07548a8287b561a760992a5b307148b79655612546031420, (packedPaletteRows 18 0xf009142029100c8422241310878604c122a0847024380a5c04a59006c2036045aa00d4406a10)) [(0x429980a271359631758756027b568107583b86795614624034120, (packedPaletteRows 18 0x1310154802a045d00aa5013220b901543022121508438241c10ae0246c20960442a00d4414a10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x259b8841635a46735a09b8213a6ba5819452667013642021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x81aa79428164739245013596736a8ba7825981375604529031240 (packedPaletteRows 21 0x118203a100d022a4415210a9013c421a1817084082834108e0497014b64053080d8114c02b5405a882d420aa02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, color 0x479365241a19785089b349b6578796231768565102542032140, exclude, exclude, exclude, color 0x097a43428952a8186b734345767a606183ba9ab192102687140, color 0x6847b39b6927246890128b77b9a8a1b9357648a103413043620, exclude, exclude, color 0x293a63604556a947504829765387164172a69a8103214527130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x57a672a348806b459312a79846508617539258a69610342152340 (packedPaletteRows 19 0x5e082e840f4087a0134880e4057120a8420c14220903030b8120c04ad9014c2096011aa02d420ea02) [exclude, exclude, color 0x86947148723a37a0652785a1ab86299ab6483b7121403236410, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2943737698056528a6a744860a61755917328a8110342521340, exclude, color 0x253468b80a769530b976a3654a09b5957ba41a7112172052460, exclude, exclude, exclude, color 0x72b00372a6a935656943b49b68354134b159285117042621a70, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31774459a8b8798560219a26b750256788a59627a513403623410, (packedPaletteRows 17 0x7880bc201e00a6840340848815c3016120d050b821340c260492c80b60422a02d4208a02)) [(0x258144897b67aa9730a19696a780356877ab9638b512402632410, (packedPaletteRows 15 0x16200b004b4805a102d0216805128039084c42122047030a8125b00915008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x287b098b775146334960ba34761065789158a56612342032140, exclude, color 0x4870b62317a5536581415a4b0ba4675367249a8210263473210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24986094573861a753739a52b7649057864a297656181a2024130, (packedPaletteRows 13 0x5840bc045d0212805122018905c420e1813084382404052d9012c20)) [(0x7a2b4015793a69357128640a896b704786564a975613152024130, (packedPaletteRows 18 0x2a90134208a045ca02e4417210989024421a20470c028281c120a061302428095b20098412c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063b38247679a175a69b03a59764a05878247a565612142012430, (packedPaletteRows 15 0x550222805722089011c422612110429818240926029101236405b080d8116c02)) [(0x0b3a382476793971866503859761a0947426591a5612542012430, (packedPaletteRows 14 0x2f8017480ba10450212805528099101c4222090f04298183405119006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x730914684b8a2267056a4943567a6395b597a863b212102853140, (packedPaletteRows 14 0x1f100f8107c021d201640551041881441422090b042a81204052d8112c02)) [(0x098b1437b5624a4786495b436577a386025368975912102763140, (packedPaletteRows 14 0x380134209a041ca0224217202a8900c408e121105088185b2021810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09814284aa7335756478a437567a356027853b5612102362140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x60873493a57126b98095b743756598b4aba581962b12102468130 (packedPaletteRows 12 0x6c024d202e804f20238905c40aa181109048242c091d8114c02) [exclude, exclude, color 0x0ba48982766471563095436876053b836791439122431015720, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x5381437205b62576274938670796857954b689a410132624130, color 0x6702ba39463768169a4b86973047524928a1b7a120831482360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a06b327537088a97412895695b84689457357645910321461320 (packedPaletteRows 9 0x179002a4045082a8117120b8825c4086120f048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a0b875297108b58192a817445698b3a57429a5b6910432542310 (packedPaletteRows 8 0x3c101e00aa90174207a014442222053014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4708a92a366353765b3894b5a3710895692b45a78610412542130 (packedPaletteRows 11 0x26020a9013402990154482e211510428480c211a090d042) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x801a4b37a96b678a92b4815489b678540236974a7513203423610 (packedPaletteRows 12 0x8c015d08168105202588434412a181309058244c0c2e0493014) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2470a98a5103667981486952327685683a7654739510124374120,
    color 0x38a41682a7974492655391087a598893a21937566504621031240,
    color 0x6803922795a48361785a817454680745649763527510312462310,
    color 0x5649803a42287721398506a794604685793867146512351014320,
    color 0x97068524873956574289737a5366093455341286a810142362170,
    color 0x489680a32463217924a5067a52807685959a34716517351014320,
    color 0x93453946807528942783617a18404a57968a2754a610213723510,
    color 0x47a37589892612831026495869a06845734a57189a25361017320,
    color 0xa9803a69018923575867a127456736480168a4796542531014320,
    color 0x9806279a5a38936743710a34a9770a829a2741866518421041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1296 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 1296] treecertify1092_1296 (by decide +kernel)

private def treecertify1092_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a7844532963385986765908731348976b4b27965621125014230, (packedPaletteRows 19 0x5700030815500aa404d082a8215408aa01448092204f084b8215b401d900ec0845405242291814848)) [(0xa16830433b257964967650b9a3957ab564728754b721021415230, (packedPaletteRows 17 0x15c008d0006402b1003420894044882242131083860240c2d900cc08b5402242211810848)), (0x016958a36327a98378445a0936b48965647296547821021415230, (packedPaletteRows 19 0x6802f0103420ba041c8822221710888824440aa180b084a8245410a9a016c8035403a422d180e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a35630b274379595b6974ab31869359b29a665021124014230, exclude, exclude, exclude, color 0x39a08158861ab5b75454038a93275647649a840221031291630, exclude, color 0x7380a6ba67521481625706495b7a45b8a4b1950132031287360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60834a31176b952549857829b64568072a4b97587921301241360, (packedPaletteRows 21 0xda00ac80554002821740239401c88164207202a88854422a2051084580a5b40219016c20a5402a880d2416904)) [(0x037b67911365a7984a26a40295456245837597a48a21031241360, (packedPaletteRows 21 0x1a003a015ca0264417210b9013c481e21150c068282c109a0613024b6805b201d840aa8065104248152096884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x471b369375a5435b2a075842a7084376a481780162201621350, exclude, exclude, color 0x064a73118738439584284957649659209268b56721351021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x643aab223794a95ab4502749650765187b695b0121304517320, exclude, color 0x95a06a3247338687846057946573892a5872608121041215340, color 0x50267894597438716715349b56873650a684509112204326810, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a57620389a49617b390298436b467a5647982ab6b21051412530, (packedPaletteRows 14 0x2b80078081a1055041e50012107901144222180904258122b08214408908)) [(0x41587a0bb6903528a6979438b53985797b662b895621421041230, (packedPaletteRows 18 0x2b20098204c040d4006900f4103a0454442a211510468813c24020a0d04278185b4029840ea20)), (0xa133620446b7ba95ba3024983684ab65647652a8b721051812530, (packedPaletteRows 13 0x138208c040d080e50132200908144212180f04878214c090d8110920))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a023394b5a57315382b5a497769ba566297b98021104714230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29845678295374560a325683765aa8377384160119402132450, exclude, exclude, exclude, exclude, color 0xa01582339849753879073a284b8a7375a964597241102412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015b836a475a9326b2835a075438187031969a237921672018650, (packedPaletteRows 15 0x5e8012900928099105c842e405312048482421160914d00561023022d2408908)) [(0x0a647654315b73561530278984b75983624298a71921091284650, (packedPaletteRows 17 0x15c000c8055201e84154108a041ca012404d10298425c142e084f024b6041a882d2416904)), (0x036984515841b3956670295a745b9a7932b247ab8921031274350, (packedPaletteRows 18 0x32017820ac025d080e805722069084c80922209104684854211a0a0f048680a3302214416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5473981662828962075487684504357693476a0132102594380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05478863953a84a4675321476a763a10639a439221852017850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4196372827a0593a429b8963a798a37a584257a45601681041230, (packedPaletteRows 21 0x9a004c040d40069007420ba0834a01a441721069015c442e120105028215c0c2e028ec80b6105b022d5016a20)) [(0x2198334642a709a759808793a6b876398244a67856a1621014230, (packedPaletteRows 16 0xbc041d4006841740849011c4802221710878605c12020296c8056104b02115006a20)), (0x017752662348b7a352838ab506b84719b174b8a55641236014230, (packedPaletteRows 14 0x2b041542079103c808a204d0c098424c09260292c8076104b02255012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x386525912707884397478356a796835619465b6102412042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b34687369a84b94732964b084598502679287656213b1012340, (packedPaletteRows 17 0xf880ac203d2006840521039014c409e1811084a82854122a0857024a640530829500ea20)) [(0x01873853a96a98b46932489b6a4a56ba580925b75621341012340, (packedPaletteRows 14 0x1f40018401a103ca01e4405210688244408a1215042280a3b201d8414a80))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x078a356673126952b3068458b439b8a74a873ba112102427360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x413a05967885a3725a8457654668734a2a76479021031641350, color 0x01358735a2a47789260589445696843a796a889621031415320, exclude, exclude, exclude, exclude, color 0x643a072184ab659384850139ab2545872656498132021651430, color 0x89075a256164343269749082a536178598367a0121084541320, color 0x537497a9451832613a9625745637469a69a37b0021201614350, exclude, exclude, color 0xa73854890378932a947028645660837a7a63925121241061340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035788bb36517a416640a7b524a75a6583298b465921031218370, (packedPaletteRows 13 0x17880ac021d009244132026888444226205708428244c10920494c08)) [(0x045167993182878a3b79a206a4b13570a93627393921652061580, (packedPaletteRows 19 0x560212a0094804a102504128057210b8883c422e120b084b828541222060b024b80a1b202d8116a80)), (0x0954718836158aa497a53296b415336a98063a922921762071850, (packedPaletteRows 14 0x308178089a0424a0124209202b8840c4116181704878181c09159006a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x045816973155899842097b456435ba708b3ba4873921231721850, (packedPaletteRows 13 0x1840ac0225201a8117402b90154412e205508468244c092a028cd00)) [(0x0753168a3676845b994a08768427b274513b94324921056123580, (packedPaletteRows 17 0x15880aa403d081e8053210b9010c422e20550c098485421260a0d042280a53400d9014c08)), (0x05671578314987b962490568a489147a61363b453921235024780, (packedPaletteRows 16 0xc20560203008b420aa0444a01a405712098605412260857030b8125b4029900cc08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x075a6893ab172b17908a68425368b7a3368a559221091318720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06b157a3979718b9a0b27742a32846136893b39521065125670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x065436117875b3a82a8709b67495628ab9392b7a5921091381260, (packedPaletteRows 15 0x5e081a90174204910248412405712038841c40aa121104888215b40158408c08)) [(0x0869457a5187631b82a4380774295570ba9b93243921361012680, (packedPaletteRows 13 0x95008a045d00a6440912048825c40aa1817042581214052da008c08)), (0x045696ba38745379172b053a1492b283169ba3493921057172650, (packedPaletteRows 10 0x128409410690144302a10910501824441099a00ac08))] [exclude, exclude, exclude, exclude, exclude, color 0x621038779548a36b58047478ab8b4a76b6753a0132012462310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x035571169877348686945a42968643976948549221031751320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b7837a58394236592506ab874566897b22b8477921301461350, (packedPaletteRows 15 0x5e802b10018041a800d202a500b210290144482221130c0a8422c14260913042)) [(0x013783ab57894a7695250a74284566842a9a82972921301461350, (packedPaletteRows 16 0xbc40060106a0034805a081ca00e440720288844c302e121708458284c121e048d014)), (0x013783926b9b47756ba586ba29456987520a78256921301518340, (packedPaletteRows 10 0x2f0803420aa0114a00e440720248845c122a084f030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93246b4b57b537348560379a15310a4195654a0172206126430, color 0x86574775831099b1832506487456a65934a87a6021321914320, exclude, color 0x6170ab279338693a4578b46465b4957a54937a9021021641320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a67154b31556489b47239b53459728673096b737921901321650, (packedPaletteRows 13 0x17880aa8055202a8215408aa0134a01a440921088905c21120609014)) [(0x07a635b53492761478374a09b49a39801a64a8696921512028570, (packedPaletteRows 14 0x2b40178087a4045041e810b280389044440e2087102884814142e0905042)), (0x0a98b51835126a643375840b549a8174b5a4ba657921372021680, (packedPaletteRows 12 0xc800601229009402994034880e4213202b88414140a084d024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a8957b467553a744852ab9345a8263780749838921901312750, (packedPaletteRows 11 0x5680068417280a9014c421a1817084482834121a0849014)) [(0x085825493364a3b766740b987493b179843b39874921512072560, (packedPaletteRows 17 0x1840ac1006012a840d4108a042ca016440d210590154480a220510268480c212a0603024)), (0x0b3715965a847358450a8976947652678a4486a28921301431250, (packedPaletteRows 13 0x158400c020d402e8417410ba045d008e420720228823430260905024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039418512289734aba7b530967a94b90a244957a5621531041230, (packedPaletteRows 12 0xbc0245200e8111280791054441a2111090884234120a084f024)) [(0x0693828457a312873438ab0637948a4b659b7a955651261014230, (packedPaletteRows 16 0x9d00060106840d4086a0114a0264409210b901444122204f0c0a8423c142e0855024)), (0x03b31a5126897459389403ab47a9329a86597a825621451041230, (packedPaletteRows 16 0xbd0056200308018048a085ca01e4411210b9013c481a180d050682434109e0605024))] [color 0x417592793305682955a7483a94872487874a956031a21014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4326570598478a21792669a578a3795926a28a465601134014230,
    color 0x437897252364608895a0a685739a46159a4a82455611237014230,
    color 0x4791762135a6032869458046568a79031a7a23988a21452071350,
    color 0x47aa396335879a829570682934681a757861a4651021014246530,
    color 0xa6287957435a067893a24609759a8046718389455611325014320,
    color 0x31487a0928695a623578643a495867a54899a4275601231014230,
    color 0x019673a448983a923177a38506a879150a942a675621624014230,
    color 0x7568a249325356a83710657461a794037689736a0912102482350,
    color 0x319725a28560a7894065748346397850729974866421431015230,
    color 0x695a93854a83798214a07392867a3524871954561021016265430,
    color 0x2755731169290a38a6248a6379a9376a875864a56401281051230,
    color 0x0875a6113a7452a2984920847645638765a736a86921031451320,
    color 0x5198a72a83720473659862949248636498a459686401731051320,
    color 0x01946878569a723473589a069a354526794725496421831015230,
    color 0x6a27053349a7829a13246095371378959714a5468021016465230,
    color 0x014729a659a728935878570aa86458a04693758a5641361014320,
    color 0x07982366a3492858a3a94706a748384097545a965611176014230,
    color 0x047a1255163a98a537369804348a589076aa69845621271041230,
    color 0x501692339a74a563785093a27484573786495546a721102412630,
    color 0x0934485638587a12673a789205a79950784746a55621321014320,
    color 0x289470589a6172a312682709657480a94863678956413a1014320,
    color 0x036a2867284a795294a97308349a8890a76978465611231014230,
    color 0x2879839a33041738294a0786a5749067845462576451261015230,
    color 0x24a8a436270917832896073569748057864954865631251014230,
    color 0x12743a963a889798317483690aa748142572765a5601629014230,
    color 0x76075093485257692a8a187645546831a49431689812032421350,
    color 0x4a90596651828475209783a47683987a29635647a412014276510,
    color 0x15743286395a9872a4680793a934787946a249785601261014230,
    color 0x578460363792a386901985472694848a926347569a12015275310,
    color 0x36957284aa37128434539607879547a49685a7286401261015230,
    color 0x1908a327683a67382a6348097a4369054a728a675641291014230,
    color 0x6305339281a7921787846503a89458024592a5785641691014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2066 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2066] treecertify1092_2066 (by decide +kernel)

private def treecertify1092_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa3783256749205184794518a76b1a369a8268a735620145013240, (packedPaletteRows 16 0xac105e020aa007480ba043480ae210f084b8245b40259016c2076041aa02d440a920)) [(0x48398275754b066b1a8ba13954a9b671a89375965610243013240, (packedPaletteRows 22 0xb20098086a104504228111402794034880a241711028813c241e1097050a82434092e0246c80960412a009440e920))] [color 0x52617044359677493687b314538ba7b291486b8120356021950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x24b5a0397482a58792538b989a7b3a9b9385a65110241013240, exclude, exclude, exclude, exclude, color 0x7435a6185abb2964352967a297569a81a693106140203123450, exclude, color 0x41987833b290793b4778396b1a26b38667b4256210461012430, exclude, exclude, exclude, exclude, color 0x493827572a9066a12883459a94678a5737a9656110243013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x725199848b6307a28634785261697b6473417b595610325014320, (packedPaletteRows 21 0x158203c0155080a811522049084c482620910c08842540c2a0494d0056402b08298046a80951022808d2410902)) [(0x92b1583648a906325b96485271a9bb4587413a595610326014320, (packedPaletteRows 20 0x7c0145400a810f40249403c80a2210f102b842340c1a024ed0076403b082d804ea80751022809d2414902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x53097294689548614b0783269a6846723865474121503213590, color 0x42315908a74256917bb6295ba6756a385941756021934014320, exclude, color 0x34776546b980592a51528762bab978a93b76465110234024310, exclude, exclude, exclude, exclude, color 0x21369824a7805948266a285759a7618541a6956310943013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x271548393b806842b935271756a7563916b5856610429013420, exclude, color 0x5b2839645674286189143579577b69a63789207110203423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238a79458a5b452b6579ab61639b7739a1b647230610402123450, (packedPaletteRows 16 0xad004e400e9011280a9014c4806205109078422c141e0490d008610430221804ea20)) [(0x927346a54a55829b478a3965156b7b936ab397210610402123450, (packedPaletteRows 20 0x3d00460827010541089103c8422240310868813c242e1095042781844091d8406c0245015248212110902)), (0x50319b498744926717863a5426457a8b538127696710203523140, (packedPaletteRows 19 0x5e4017005750089405c482e2217108a8825c40a60494d00a6105302298054a2085015248192114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x70214531475b59263874a6164b6a949b3a7428a210503623510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41a73b9873605a384a76583179a986398452758a5610641021430, (packedPaletteRows 16 0xba8015008a4057120b88854422e20930842821340c0a0256c80261013022d5004a20)) [(0x872b404a5396981b9853ba74529a86228ba452795610135024130, (packedPaletteRows 15 0x3f001e900f4207a040c882e4053108686034141a0847030364053021d500ea20)), (0x21968ba84390b63a4b776231a993b68a8b648a9b5610241021430, (packedPaletteRows 16 0x2c1016021e820722079083480a6210f090a8423c141e024ac8056102b0215500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, color 0x375840498362917825a29745342a68856957856110637024130, exclude, exclude, color 0x312480ab5834989b53a7b81327359ba77428556210571021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26a9a749035352a471536299735a89764579a56110462021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23468b78b1a0949a24616945a8495a96373518625610832021340, (packedPaletteRows 16 0x2c203e00aea00748079015c482e2215104b8813c109e0256c80a6102b009d500aa20)) [(0x43a67b483940ba92b5618a9b64257a7137961a52561023b021340, (packedPaletteRows 15 0x46201308034103a0134a02644171028860442126048f012a6103aa0094410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x42138a783540766b7486b9454b98b57b6231565120351012340, exclude, color 0x6083b89a51742716a347816b25b68523467a557120304248310, color 0x412380b896a346a958a791b74ba7b39b31a7856210862021340, exclude, color 0xa49b80653694a23894249856ab3786821a56b56110532021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2437083914b45a87955b8a49b7897b759ba825611023a021340, exclude, exclude, exclude, color 0x387165593b0764579886597425918b2496781a6120234041350, exclude, color 0xa4826828977b3365b2931a45784257963475837110603542610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389b49b5a476584a5a583b1712657781b283a7460610203123450, (packedPaletteRows 17 0x17a003c40450822810520298884c422620931026860541412048501296404b0225804ea80)) [(0x593b846a7451498a6352716b29b587b6462843ba0610203123450, (packedPaletteRows 18 0x2f40158805c204d402684134109a0154a02a1807090a8420c1206085103078121b202d810ea80)), (0x47859b3975b6548a43b27a1512657a6172347a860610203123450, (packedPaletteRows 14 0x269011220b8845c412e204d0c038484c21220611024864043022d5012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x283965459694b7647316218a75b479374291b06510203123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x921702384763754b95714b5286a5869b938658175630642012340, (packedPaletteRows 15 0x46202b01154082a0144a0064215108b8825c212a0903030a6805320058402c08)) [(0x326a9b0b85904317354593267879b3a45766479a8510162712430, (packedPaletteRows 17 0x5c002a401500aa501522098904c412e181709048422c1406060b012a680432029840cc08)), (0x238b649895405743a757b28a4117428a73997a655610135012340, (packedPaletteRows 14 0xb80058806a801d00a25017220689034441a210d10488424c10a60250c20))] [exclude, exclude, exclude, exclude, reject 0, color 0x45390923712a8569737406a38b1879562a84180152014642530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x803a7921839547a613628473939527459846554120106762130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0283872a656979417aa290817a987086a961756431342012340, color 0x82373921a907657448627536a7b39a36a3689b6140412082170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x703a158297396b3466b23a458b2735267426b9a7b810104542130, (packedPaletteRows 10 0x1f080980269080c4096109305088245340259014c08)) [(0x367b489a2560579878356b4a74a582a8519283675610123013240, (packedPaletteRows 14 0xf10095006a1035022a50172024890543026060502418095b40118116c02)), (0x27483799a83057a3b654ab3943a58b847192a4675610129014230, (packedPaletteRows 14 0xb100d4107a04348422404d110986034241a0615024180943202d8116c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x3578208a8374b76b620a48349167b5642a64b06151032412530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85773219a240334663a9785a4876872b98174950121530421a0, color 0x0927954371286a438697b0548750a9371569265161342021340, exclude, exclude, exclude, exclude, exclude, color 0xa535129368874694746812a2679546574736508120301a71320, exclude, exclude, exclude, color 0x95451446835a73298a37478a94b8753a8579107120201321540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2069a4735b761a82983514975918a4675659738a7810203423610, (packedPaletteRows 18 0x2f08058082c01554022420d202588454412e1811090b8282c122e0849024b68033082d8116c02)) [(0xb06853834a761a74643a15b87214569752596a479410203523610, (packedPaletteRows 13 0x17c00bc805e082f011780229013c422a181504828094340298412c02)), (0x503248135b96948b767834121b9a7ab7582675497610203423510, (packedPaletteRows 16 0x5c204c881a4213120688824421220970c0a8425c1422084d030981253082d8106c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x287704495b738b950367592a356898b79642865114132024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa08b237724648a94a561628937562ab693837465b710501351420, (packedPaletteRows 12 0xad004e0817011342089404c8822404512018883c3006120f084)) [(0x2578a7265b2b94947361659a28439b6847b365740610301431720, (packedPaletteRows 19 0x56402f08058202c04554016840b408991054480622151088882544086120d084b8285c10a60487012)), (0x605419797867ba25486a9281438ab294ab737465b810501351620, (packedPaletteRows 12 0x2c1015082a8213280a9081c4092108f05078241c10aa0615012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8079263a46215952b6939a75b14566a749378b46b710203413250, (packedPaletteRows 12 0x8c804620230811820aa402d08164409108288154300e1203042)) [(0x1268a28435205779ba48759a41b689b853a915625640137012340, (packedPaletteRows 13 0xf820aa801d0092500d22069083c482a211510498425c12220611012)), (0x3085273645279852968a81694745619a4986b413b610203413250, (packedPaletteRows 14 0xf1015410a9084c80aa2205102786034212a0a0f04878212c0c060495012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x825a73869a345836519265a494526ba27a2694b80610301412350, (packedPaletteRows 14 0x23400f9008c043d401e220f108b8823c4092180d08418284c122e0483012)) [(0x654204213b97ba365a97b254b97a4234795ab7368a10615062310, (packedPaletteRows 11 0x3e101b010b4803910548412405310278600c24260855030)), (0x705b16298328373656918b54a2891235749587b2b510604742310, (packedPaletteRows 13 0xf8084c0155021280532803910544226180d0909842541212084d012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58476731a60845269375474b5aa4266341a78ba120123083150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5207a3965817a364a8795a8793403769a728484012651912650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x602873635ba684b391a7b432ab9479a7642761895710201421630, (packedPaletteRows 7 0x45081e24170c098422410a20611024)) [(0x47a6536359568b497157a4b2b289a64732a9b1730710201321650, (packedPaletteRows 15 0x26801308118204c0426009e81152808910148096240b10838604c1422060d024)), (0x802365b367455a98716794829683ba476427516bb710201421530, (packedPaletteRows 10 0x2320138088c012d082a20870c0384854211e090b024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x027187458b63a8955689b02a69b590869542a65134132024130, exclude, exclude, color 0x57203b364a5a728485491145a8b9758ba752398012013423710, exclude, exclude, color 0x624a0337854587268756447682b46a134657a79012013523180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x307292478a65159326194a8b8a46945675964a17b780201514230, (packedPaletteRows 8 0x3c401e1007040780869084c411a060b012)) [(0x81932b597094a17653256a744759a7a13623a7595640612032140, (packedPaletteRows 15 0x46802310118408c104602230057480aa100d00ae5013220b8605c242e1087050)), (0x4715b215603489674342976a68a75a6859a3817556201a3032140, (packedPaletteRows 14 0x1340098088a104d0086441320288905c442e2117104b8811421260847030))] [reject 0, color 0x3587a946501763a421683a778a569a4a7168565120432012430, exclude, exclude, color 0x7a5824a3206821a5053987449330599381a5665161246013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x387a278549680154a6951927632a368a296214786510435012430,
    color 0x4385207a7926a34a47964587215469658867325a651018a012340,
    color 0x4a3289628764055a914085a9633215770a895a826511436012430,
    color 0xa8264987395a0621a54138047679506287361a595645123013240,
    color 0x4317206597a6358a74325a36a89262785596a4786510481012430,
    color 0x249710a8835a4793764368792556a186a87295616510532021430,
    color 0x24958016a73a388732987a9594a75739a36198726510241021340,
    color 0x90732a1965444581763748522346783767a185695810205623140,
    color 0x051989643817a637a652378509a674880a224a566514935024130,
    color 0x129782796a404287459439851a5a84972a31258765305a1013240,
    color 0x04289363791785a687527a980445658699a137256511342021340,
    color 0x125a84983799044a653146897942a67583782a155602361012340,
    color 0x3952693476558aa8407a691581a57a7197429a636012403123450,
    color 0x80263466148235a79319a573827a5894576589745910102724130,
    color 0x842a74529670645376a9857491a28a639378295a6510135012340,
    color 0x42a2053976a598354a79823681974625736859a17810163012540,
    color 0x572aa153424637984489653a69a87897698657a20610102325140,
    color 0x72698492a8301448a515386972967383a1737564a510524073120,
    color 0x3592a737a68415689525864371456894a297168a0610203413250,
    color 0x19370358469a87753695a3689a78567a442a86975620142012430,
    color 0x697804821a945736587215949a47132475234986a710635062310,
    color 0x26946573557689a6435214977a9384a73a1479380810201321650,
    color 0x496a3823707a15426378945a91856a7687851a265620143013240,
    color 0x0823876a2513494a2815962873697489a47375647610105435120,
    color 0x063a78329a44786371998627544565a388527431a410102512360,
    color 0x044758229787635646857493839a4a3573a691529510102362140,
    color 0x89749272543648a966583a47a7349307513628795601256013240,
    color 0x055984146475a862329853679a7683a7962879317610201321450,
    color 0x678433927a14458a9749a50198a46286712956785603521013240,
    color 0x19023872571394a18a4956874a76927a365879a15630548012340,
    color 0x450767348a4681769197528498547685339812565620132012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2068 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2068] treecertify1092_2068 (by decide +kernel)

private def treecertify1092_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3249a873a5b3561a6b081467a34685b7a8bb68456012021514230, (packedPaletteRows 17 0x13a003c0415200a80532809910048426405112008883b40119012c1096044a441d2112890)) [(0x01437439a83569728625b6048389653976ab74895621512024130, (packedPaletteRows 18 0x2b10034808a040d00aa5017202488424412e20550c078185340219016c1046043aa01d4214908)), (0x0a34774168b913b23625863497394579b708719b5621582024130, (packedPaletteRows 19 0x57000320155006a4055082a8215408aa015c881240430c068425b20258114a805508524429210a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x768244b283496a37939a16508a980724918a756121536014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81497065759436b768203a7894564692543852a6a921013235170, (packedPaletteRows 20 0x8d000d202e840340299104c80ae240f0c04821140c29a014c80b6085b00ad5000a10b5015a442d2056890)) [(0x17538403a429b789ab074b96836a896ba29847515632127014230, (packedPaletteRows 18 0x740158807a1035020e500910848825430020a17042080a2b4015900ac10b60142a02d4214902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x4b136a0975b7254ab28603ab79a765697528405132014246130, color 0x02465491a78963a17892a75a657096875962456112834024310, exclude, color 0x03452894768712567b37965088ab90b498b5265161237024130, exclude, exclude, color 0x8147075259a37475aa38b425649845b3842a9ab021013238170, exclude, exclude, color 0x7248607153647ab456934589843982531286789021017523140, exclude, exclude, exclude, exclude, color 0x430735816929b7a52a605845648749a9586436b2210134a3120, exclude, exclude, color 0x044ba158a893785a930b4525649826b612738682210135341a0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1293843685b479b81aa568396439807649b4a5615602125014230, (packedPaletteRows 21 0x38082a4055040a804722099015c4802208f0c0a84844211e090f042b81854051d900ec0876013aa01d4056902)) [(0x97208ab365838239464190721748657462657918b431052617530, (packedPaletteRows 19 0x6802b20138809c0455402a2409110a88454410a204901226805320298114c02a5405280ad2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x123907b74539b3716659b6b937a467854796156402125014230, exclude, color 0x4719ab95387542725a1499ab81056732a5498b710323402a310, exclude, color 0x23580696179357628a5478145684ab4986273b7105213034210, exclude, color 0x934706834598b65275314a12796978756842958102413023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b567568378a8471b92430961493b8497932476b4912315025810, (packedPaletteRows 19 0x5f00030817500ba4034a00a421320258882c40aa1805050a824541099a014c0856015280992114902)) [(0x076572513a648593a6a40895845b6ba9613849b26912031241350, (packedPaletteRows 16 0xc803d401e900f4207a083d021e805322028841c212a0a17014a80933009d4056908)), (0x0a687b5154a187493a35b0266423997ba23b54a77912361025860, (packedPaletteRows 16 0xae005e40030815408894024880a4057120b8844c4116108304248184c052d804a908))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5467a1958399a21823b40a8538967075661852b9b724132046130, (packedPaletteRows 14 0x1701154204a0425009e500f22079083480aa2411084b6085280812216908)) [(0x749952a381ba5a48306a578963794b79414836720621018243150, (packedPaletteRows 18 0x1f400b420990114480a2105104384834122a0847014b6805b042d8110c0205080244292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0xa018423643594650839a7697a83794579a81278162501213560, exclude, exclude, color 0x3a49708278a598a03295725176859a4971358ba121043513420, exclude, exclude, color 0x93724058460a1965a27498376a92487089a7665112635024130, exclude, exclude, color 0x543790591a68952a705862768aa739148367206321014243150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a496bba958654065389289a1026749318a26a121403213450, exclude, color 0x456996a5858342308546a389750267a76184970121304239150, color 0x576098259a485435a068b7861518b7248376106312024143250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa38406416537b88793249a0731b328a57469a7680712051624530, (packedPaletteRows 15 0x56200690174088910148412404d12068840c300a0a0f04898211404959012c10)) [(0x68aa9451437206561835420897739680756b765a9712134024130, (packedPaletteRows 14 0x238011402a9402c882e404504828211c0c2e0254c80b608530225500aa10)), (0x31b208475a3b7663ab0429a1384a6325746a56879612051721530, (packedPaletteRows 15 0x45400a404d120088844422220970c0b82824122a0850c80b6084302215008a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x02397356ab7a94938847a031b59b7665a46b96b112024145230, color 0x073968a4b5589487974360aa917330a9b9a7865112648031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4915b4683780131853294a62a8650a58a269b96512634024130, color 0x684983736557a6535079214915a206982716aa0142403213650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82ab0a415683477b480385b419456579a9b3a5876712023135240, (packedPaletteRows 15 0x4e008a900f4202a015ca01e4413202a89004442620430849821332019420ca02)) [(0x324670886799a41a89503a41b7456b7a9759b386ab12023153240, (packedPaletteRows 19 0x1e202708054802a01348816421710488484421160a1304878212c0c16028cc8096014aa001420aa02))] [exclude, exclude, exclude, exclude, color 0x025b74657414ab5a6a70b644658b15378659196312023137240, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b137879545781402986345247918a5832967a0136205623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0523875a91648967a490657185792a3845172a7121304842360, color 0x039a8758623547b65650a8445664b914876a3ab221013432150, exclude, exclude, color 0x0b57a43875198a738a0b724456ba2923719858a121043253140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73504a62a98985b4a58297136318a574612859644901032712530, (packedPaletteRows 19 0x3e101b010f802aa801d202e841722019015c482a20951029824440c220294c80b6045b00995016a02)) [(0x9650443ba178b6326a243579a3b69574612759487601012925130, (packedPaletteRows 17 0x138808c2055021a8057280489024421620910c0b8485c210a0a1104886402b021d804ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x43a7902a2767896815801922158687468456760135043153420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3649931527728596783b448726a697875419606201053143520, exclude, exclude, exclude, exclude, color 0x2a1007652793b4b32896a791b45647b7569a1ab341052417530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0461973832a7866b8a251b04a954921b897a86933921043712840, (packedPaletteRows 14 0x12840b408aa01348816211710478605c2116090f0426818140515820cc08)) [(0x04663785398b8272b9153a069494b26a5b28165b2921043513840, (packedPaletteRows 13 0x178404a403d081a4403210a8821c40aa108305078183b40299014c08)), (0x349725ba758106b8560863745994187809b679815621246013240, (packedPaletteRows 16 0x3e001e400f1007808aa4025082a500f220289054302a121508498245340298214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x580643198751a87209618a4a425979a59782369312043523740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7929348568427b2ab27319621b9567415974b60601053413520, (packedPaletteRows 15 0x57000f0055480aa0835022a805328019015c24220a0d04888215c0521900ec08)) [(0x3b47609a52b976186745830989745057628653b75612123013240, (packedPaletteRows 20 0x3e0056202ea015480ba105d042e811528068844c3012121508448284412260849030a6802320298114c02)), (0x024ba6b376112875434805798ba435746691a8429a31052726130, (packedPaletteRows 10 0x2301074802a105ca02e440d202a89054442a2092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a8805493b0712ba994ba63569a8b680a695865121234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb3574811490728a70762a5848973aa06962985135631265023140, (packedPaletteRows 11 0x5f00132017840bc085e022f004f20248844c302a1094c02)) [(0x037a26479184564a45013b7994875b9a663175a88921203513240, (packedPaletteRows 13 0x7480a90834808a241710428813c2106090d042b6805304298116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x4099613247655640832945a79235678361795a5172108283640, exclude, exclude, color 0x0659b682b8713697a5068847567a5b532b1a9a9312123035180, exclude, color 0x9718a704385297b48b9055a389056745b9273b0123214534210, exclude, exclude, exclude, exclude, color 0x025a838b67548ba698301946b8b09413a649b79512123063280, exclude, exclude, exclude, color 0x364a87482073507ab63587ab48b0a4895716256152136024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5308b4a83b529618694a670913a692b7645947826012031217830, (packedPaletteRows 15 0x2e4017080b8084a081d02264057120b8885c412e20450c0784224142a0909030)) [(0x5308465a36529718676ba709139a7267a8584952b01203121a830, (packedPaletteRows 14 0x13200b8084a801d022a500912048882442122091102286044109a028d012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x03984164572695468784902791b4806ba178665123732021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63710b9345257a864478163786244a8b5478289012031261530, color 0x07768593a6a54643490271a864924a5624798b9512031217530, exclude, exclude, exclude, color 0x09ba655168b97572746035a457b369b8374a974123012326150, color 0x49a0376429889725180693aa7694642736574b01250135a6210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87b50745498a913a7820391a8b69746751b845379a21023135420, (packedPaletteRows 6 0x169017280284834122a0845030)) [(0x3890a5bb4781966a71476a013b57476a828364750612023435210, (packedPaletteRows 15 0x56402f10115008a101500a6501322099084c80aa2115102b8605c21120609014)), (0x370998b2496ba18a7460381a7257946751684a39a721023136420, (packedPaletteRows 10 0x2f080d4107a014c48162113104b8605c14160917042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39080556b4748236478926b8914675654b893ab121023135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b93653a82489b75893b750117843409821678595642125014230, (packedPaletteRows 15 0x56202ea0154807a105d022e8055280689034441a210d104a8601c242a1087030)) [(0x09a52786b5889737654103697619456471469b58b821032412530, (packedPaletteRows 12 0xd004d200e8415280a91054842a404911028814412060849030))] [reject 0, reject 0, exclude, exclude, exclude, color 0x681025a3ab589b6988063a934156479456ba10b421032412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b3746a26187839195610a376473aa73b732a9485912928086210, (packedPaletteRows 10 0x308095008a105d022e804912048882441261203048)) [(0x08275629578a4a911596a43764b91a06bb36a7283912548086210, (packedPaletteRows 14 0x30801810bc0125080a5003210b9012c4816210b10278604c211e0917042)), (0x0837764b618396a5652b0a435473aa15743b1a582912028587160, (packedPaletteRows 10 0x3401142099102480a6240f102b8605c211a0a13030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06835753479b49a679b05743b190a3239165aa9121625013270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a49b731a32983b92783054a94b3a57461b25a796a51012725130, (packedPaletteRows 8 0xd004d0212440920288905c442e2085030)) [(0x0a699b81742936452743058a74865574615784698631012527130, (packedPaletteRows 15 0x6802f10154802a0855022a804d28098904c422620970c0b8485c210a0605012)), (0x4805a731892636982743058a6853b57461624579b091012725130, (packedPaletteRows 10 0x1308098083a1045009a2115104a8814c30260905030))] [reject 0, reject 0, exclude, color 0x4373898510b274669a20385a5b3209aba867456121458043120, exclude, color 0x4275069132ba965078954b7569574616b94529b331012427130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73861586297a7253b12898a69b5746965783ab00210a3936720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x308a4793674186956409723a217a496a445691285a12108283670,
    color 0x79a05861a3514823493248069a497a66745829475011032627130,
    color 0x016a998a82973a28653472068a726674575384695a41013437120,
    color 0x08996457136749a238248059673a5564728a49767a31012526130,
    color 0x73556204a84935497a086a974384a726561798a2a912013236140,
    color 0x0734651842aa87391a7496089a571895a29a74356512623034210,
    color 0x4309a56a378586792895764a625477890a9821630711203423150,
    color 0x3279409a9368215876465a780378a450a49a45726511632024130,
    color 0x2643a6885a7a73536910783294731a846982571a4901542012530,
    color 0x4a20584968387a53822394076aa75674519576287031012654130,
    color 0x62314913786821a694895a739a584574675a86944001032725130,
    color 0x0249787318a465568930a67475639a69563945815a12028143270,
    color 0x092956a278575636a8841023a9a35416745a49874811032712630,
    color 0x2738a09546369834656132a817a854675852a7199a01042512430,
    color 0x37a8056521984739408a2697a9542674516958a39721013436120,
    color 0x63808764521691650572a394a391749785a27481791203542a630,
    color 0x20478a29172395785605981624a8536698a465735613401341720,
    color 0x09a823657494587a688654731945669a0328147a9a11203713250,
    color 0x08693622568437a739a7039494381574672514688711052412530,
    color 0x0887643365425165930a12744179857967a65298a912403283510,
    color 0x468567436a8595283207549a598a703762a719687011204324150,
    color 0x0857a837a46129453249068a7938a674594a1627a511032627130,
    color 0x2867304a693498869a0a189734953767645748a65412021a17230,
    color 0x68a504323974a895483079145a456795659267188712023163240,
    color 0x48728a6247313663a7a1357935149a09497542865601256014230,
    color 0x95a918381439361a27846a3973248475064a89255602156024130,
    color 0x05972612478556a3308546a764a53a8398376a214912401371250,
    color 0x74405196a8232a390839a5746594a57469a15842a631012825130,
    color 0x681458a95a014a86053a74623978470399317a585621296023140,
    color 0x4967aa41380637650a45397278693907615974285621512024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2084 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2084] treecertify1092_2084 (by decide +kernel)

private def treecertify1092_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x46a182b7793a0892b83b904aa746b809ba7b97385621143013240, (packedPaletteRows 15 0x35201a840d4106a010c80aa210510478602b400d900ac0855402a4215208a884)) [(0x4271a6537852069678348097a3978809325b83a65621146013240, (packedPaletteRows 18 0x1310098082a8055022e805322019015c409e1095048b8095b402d9012c08a5402a42252096884)), (0x074b56822387198ba7963a404735839062ba16355621541013240, (packedPaletteRows 18 0x2f400f4107a0114a0224413210b901344826220d10888124c04a99014c0855405a42212094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x823744056b1a5568a869315736a687953956ab7021412023410, exclude, color 0xa3b0371a42859b87456082578448b3578153490172021451320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61b49078a3475636b2258b90b7998627485934767021315254310, (packedPaletteRows 21 0x9a00ac400540069003408a9401c480220950c0a848542122085302428095340119014c02a5015241112050884)) [(0x3871809545b95726b7645b20b969b8637a4372697021134214350, (packedPaletteRows 22 0xf10158020a8045202284114108a0445009a420320208825440aa0845024a8095340299010a808501524111204c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x547b8138a953b3b9a62486ab260187842a61b90021354124350, exclude, exclude, exclude, exclude, exclude, color 0x70315b98947352b934587b07960372a46327960521164214350, color 0x483675078b256a2986ba017a0624782941687b0321143a13450, exclude, exclude, exclude, color 0x387a08316b7785462095ab155b7a68a5986b390221013623710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086674533a4986548727908aa49877a94132a64bb921123013680, (packedPaletteRows 14 0x308158085a102c880640530c038484c1096048ad00b6043a8095210a902)) [(0x0364725468518b5a8785b072a47659a36b31687a7921031214350, (packedPaletteRows 19 0x6802b01178023a405d00925009210490114480a2113104288134302a0913024880a5b402d8116908)), (0x036579544b8186b56227085ba48657b9483147266921031214350, (packedPaletteRows 16 0xc80560226a0074803a1055022e441311098844c40aa090f024a6805300a94054902))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x0155746998681263748073475978b5832415ba9621321034260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4186b237ba709256354067a7b8580957b753ab685621413043210, (packedPaletteRows 18 0x1301098021a404d08068113220a88414410a204709088425412220492c0896014a80a5208a902)) [(0x48537209b19976856348701973803682ba82b7655621415043210, (packedPaletteRows 18 0x130109802ba4055008e500d210390154409a121305098213c092a0254d00a6045a80a92114904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4139572a7682a79483b398677085ba68b234756021614043210, color 0x4650807593a463b26a79721613b659b63791479221054143520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83173647a5525ba2764a4b2760547895748634a021103613520, exclude, exclude, color 0x05748391a8b2643b0a66785129a85793a62b856121493043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0952856a349167b749487b5964b8587463071b433921231018250, (packedPaletteRows 15 0x56200308154809a044d008a5005220589054302a1211084b8121b20298110a80)) [(0x095a86743621652a95543970b483737a968817967921241018250, (packedPaletteRows 14 0x2b40178080c024d022a500b210a901344212109704838121b20158110a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x04536a3538a84b7489a76b32467a8746a098479121251016850, exclude, color 0x035264b73488aa19787a984a3797053b57ab3b9112251024580, exclude, exclude, exclude, color 0x0b527a5368761a865690823942688a7b815ba193210913b2560, exclude, color 0x035a8b93621756a5849a0b42692694b38136b49521841012850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3148b276a92708459b03694ab7839a37592b56185681241013240, (packedPaletteRows 17 0x7a003c013520224405120088834301a108f050b8243c10aa04810149640230229500aa02)) [(0x2177535649380a469a04a679b3a71a5739a312755691246013240, (packedPaletteRows 17 0x5a002c4046102f011740808885c421a181105088244410820290c8086044300a15010a02)), (0x019722764838b94b9a348b70b8a979b8aa7368195631241013240, (packedPaletteRows 15 0x56009a900f220a90114480a204d0c0684834212a084ac8056042b00895004a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0192386b4974a27a4a980a8b798367976321b564a1261013240, exclude, color 0x01983457749457868b540a7398869393652b7562a1261013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x913ab0654868a7678972089445627a34b389241ab021031412360, (packedPaletteRows 15 0x4e801710138409c022ca02a440f21078882c3016120508488243c0499500aa02)) [(0x09314a7386b25972a84829706a7870436b94768a5621139014320, (packedPaletteRows 13 0x178029a105d00864049110a8825c408a180d048b8215c048d8050a80)), (0x01396a629878b4678472b0694565473983792814b821031412360, (packedPaletteRows 16 0xd002e012aa015120a8882c412a20450847828441216048b014a640530095500aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095b56773861854a72645920246b78704b331897a921241016850, (packedPaletteRows 15 0x4d202684134083a015ca02e420b12058841c408e0851024680a34048d900ac08)) [(0x0764158b31858a853ba3b46024b316704a8946353921275026710, (packedPaletteRows 15 0x5e201e900f420aa083d00924415210a8884c4096181708498214c04a9a00cc08)), (0x0b6375193a42716479a380b45428b4837b287a391921961028760, (packedPaletteRows 16 0xbe0006100300975005a044500a65007220a90824412a0a0b048a80a2b4019900cc08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5874349927208a4585806681740654177625491132312067380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016b258a978b3487679032542939738ab83a76144921041316820, (packedPaletteRows 13 0xb408b91034842e404512078603424160913024680a2b40198114c02)) [(0x0651468a328772b397324084b935709abb39a7463921156016520, (packedPaletteRows 19 0x5e0092a00d48079104c8406404912048825c40aa181509058424c140a09170425812534011810ac02)), (0x035426761179b9685b8940a4218780342938b4578921635052610, (packedPaletteRows 14 0x2b01074203a081d02264057120a88414409e109504878125340118114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x015383b7465925640a764ba2a7564b53941b679221091643520, exclude, exclude, exclude, exclude, color 0x07b456a42686a83834250142a378034a3184639521175015720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0897156a31b268b438735a4064a313807ab48ba95921542027810, (packedPaletteRows 8 0xac405d081e821328099103c440a0a0f012)) [(0x08a645673951869ab36578a0b47a5270b59387ab5921321017260, (packedPaletteRows 18 0x2b40178084a80452022841140899101c80922409110b8842441122045084b8240c108a0487012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9404783728853386565072a594536948b3a94a0112021741320, color 0x05478594738a4832b5a9493ab57618906947339121302126850, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05825393b7865745b872ba47836704351b67449321142012680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95238a9a74b158b85306875445670b2a9381a6726421301712350, (packedPaletteRows 12 0x9d004e20270813802aa405d08028209108888254302a120f024)) [(0x0b263946493158864aa098b4456786a5253182769b21301512340, (packedPaletteRows 14 0x300975008a1055042e8045280a9081c481e208f084a8283c091e028b012)), (0xb07623767a315858a9a6985445684627039184729821301412350, (packedPaletteRows 13 0x17a00bc805e202f0817804bc012d0816440f210a88854142a0295012))] [reject 0, reject 0, reject 0, exclude, color 0x0769374ab686449b828a67958a912093a2184b812130412a370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x041695a8bb87ab5720739a6451337ba95738a2965921602362810, (packedPaletteRows 13 0x178400c0225401284094104a010ca0262107084b8285c122e0847024)) [(0x0b76459ab178389b80a3926451398a37b53782962921602365710, (packedPaletteRows 12 0xc0225402e811740279402c809224091104882244086180b012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x79164264395687b0358854360876545478926a0231102514730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01875aa74763ba26850b436286037b6375b1a59221531018720, color 0x0884571b364ba73408ba4137b7234a634782559221516068210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23657a3541a848750a86b7b718580a2659821b635641b23013240, (packedPaletteRows 11 0x5e0227005340269404c8082220f10478810414260853012)) [(0x41a73b5a92079827895034693a80392a7784359a5621514043210, (packedPaletteRows 15 0x56802f10034801a043d00ae5011210888834422e1811090b84234120a0851014)), (0x0783269321b7489b3b4a89b869a9a8b60a21b3865641261013240, (packedPaletteRows 8 0xc203d081e820f4087a0154808a2407014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31797a95b68466a0837845a908765452783a9a9201213643210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x275a48394732899867043a5669a47306857a68295611251013240,
    color 0x835976297a43052685486097473098673a3127655611245013240,
    color 0x48275906273a94a524a4396347a3a25871893a655601189013240,
    color 0x012733475898974a56698540a7594a0939836a175621621013240,
    color 0x713406298733959a755608a548754a9378a257640621012842310,
    color 0x01a85324732927686547a0a49657305a8982751356416a1013240,
    color 0x0346279987a1a54a76763549a953783a6905196a5621241013240,
    color 0x0734576394894268298a94501a58787a6a29135756211a3013240,
    color 0x84795063a266412a75038759987a38796729a3845611524043210,
    color 0x08295742936148a74598404a62738976273128655661531012340,
    color 0x59307a83914765456580791867aa4986242a65838021013263470,
    color 0x4a59032389a204942783547a7a85967925027a595611183013240,
    color 0x03a5849296aa84679a278017469920736738126a5641138012340,
    color 0x38200835914a464567a93216a78974a654a956787521013623410,
    color 0x8325906710a82875a9473614a87792a604372a985661413043210,
    color 0x0432682a7681928a6543a750958372a037835a865671541013240,
    color 0x082794385a6a244296394a76a896972a013682755671153013240,
    color 0x0538876249793a67a392601a258a203577981a655641146012340,
    color 0x971665a53974a2547032a584579a0346932689740821102413650,
    color 0x2748049a71969a28769a406357aa03975851a2735631251013240,
    color 0x08275821394a69a7459a701a795730958a9482735631214043210,
    color 0x09a456167427a835644897132578493a5706739a8012201391640,
    color 0x15783a2647382a285743a950a346752a797a28165601641013240,
    color 0x13a806745677a8589a8209a554664823737962149021031412350,
    color 0x288a73632459952a4360751479aa5267969a15285601143013240,
    color 0xa9247386758434656051a78579606437847186939a12201321450,
    color 0x35278487a1428249743a9069a48a2357893182a55601951013240,
    color 0x180533248a7925798654707a984907683637a2195641261013240,
    color 0x720a8372a8062759639547a8175152980935862a5641a43013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2096 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2096] treecertify1092_2096 (by decide +kernel)

private def treecertify1092_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4150a389679782348687350491a987654769275ab021021615230, (packedPaletteRows 16 0x4d0026022a8107108a8244405220256d00b6105b04158106a20b50832482d2216908)) [(0x3154709367584248369a408371789565476b2875a021021615230, (packedPaletteRows 20 0x3c045d00a64209202b881443026121305098184c05260256d00b61053042d8116a20a5083248292216908)), (0x72a30953675a943198095a7832849a7547618764b812012425130, (packedPaletteRows 16 0x6a401ca002221310498813430220916d0066105b0419810ca20b5085a482d220a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a03a376855752427586a197835698708674306112402123450, exclude, exclude, color 0x62097198575a4750745398235647469b9ba86a8132102326170, exclude, exclude, exclude, color 0x344958779bb585ba3034a79a73b99a7b1a89506212012524130, color 0x408756772a6956428a91643a2937927b3629709131501382540, exclude, color 0x4ba38b69632a36535210ab956a39074694b6779112542021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0365815a64a73238949540a7b49288732aba13984912061281350, (packedPaletteRows 19 0x6802f011740859402c882e210f0c068424c141e0905030980a534019840cc08b5102a4815210e904)) [(0x036571596a3a92378484a05b94527783492b14a74912061271350, (packedPaletteRows 18 0x340114103a012ca016441720288885c409a1091050a8244404ada00cc2066042a482d2110904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x03586716821743279a6950874a698a6797a845921243104a230, exclude, exclude, color 0x4729838a545159a302578276a801682a836416016a403123450, exclude, color 0x0268753b87a353a145082147ab871a6b6158749312462027630, exclude, exclude, exclude, exclude, exclude, color 0x50978433726b3b106859419574482697781b3a6212103497250, color 0x4996576436834a108b2756a38978459aab89310215102532460, color 0x0675732bb6a346265a30784b6528045b583a449112341051260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9132705a42556357466a408371b697a47a97a9428021031612530, (packedPaletteRows 16 0x9c404e082f0117408a9405c422e090d01468094320218416c10360442a0214414a10)) [(0x27518b9832b053914764395a7897b86a1b24872b5601435042130, (packedPaletteRows 19 0x16800b010f4806a0834841a22110c068484421020a13048681854091a028d012561053022d5014a20)), (0x78325055627ab38146104a83696ab78b857978424b21031612530, (packedPaletteRows 13 0xf8209a014c80a6204b0c0b8125c05259008c1036044aa0114400a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2694757849a54820578a3498a34731769a37256101265023140, exclude, exclude, color 0x5089a2261a94375406375a2345677b496974bb7112302436150, exclude, exclude, exclude, exclude, color 0x655278972ab4465017b95a389427a8722986448103613032610, exclude, color 0x7ab4a8618365138028539743b57a15764b85a56201462042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01698a563475b8495745839271b74274860724ba3921361012650, (packedPaletteRows 14 0x2aa01740899404c80a2241510458602c12299014c20b60852a0294416a10)) [(0x076376ba4598653924154873bab84483760936822921251017650, (packedPaletteRows 13 0x15880aa400d041e810f402a9404c40a2181508418184c04915016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x238975284a59796b364a721456a08359691a515013142062340, exclude, color 0x73609a7a97852386402594745654639a91a5665112032421370, exclude, exclude, exclude, color 0x046b7583255a14a38512b87a742847606847a79321361012650, exclude, exclude, color 0x0a688b738a65547365106a8b2817ab244563b39212375021780, color 0x24639a8a3709574602931ba356a904677962557114152062430, exclude, exclude, exclude, exclude, color 0x8996ab5b28464566a0b4973268058472b529830131301412560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3182789926a48b9782a3475165a47067458746a95a01231016230, (packedPaletteRows 20 0x3c401e080f011742099405c880a405712068844440a61813084a828540c2e0495014b6402b022d5012a20)) [(0x2a6031b591846b421a74625898367678b53387598b01024543120, (packedPaletteRows 18 0x2b800b8802c0455201e8213408aa015c8826210310438813c2426090f03068124b20198406a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x428276695a9415ab21278a39425b38468395406301081413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa865137874371989372858467a5916a445a9606201032452130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7654329143896ba93047a2865984a8a3729a71650612106253140, (packedPaletteRows 17 0xf8088c025d081244152022884444126180b048b81844090e0256c8006084302215016a10)) [(0x34559691438877bab0a732949782a2a7695a71b80612103253140, (packedPaletteRows 16 0xbc08254012810b220b9082c809a220d10868815c242e0a05024b80a0304158108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x92870413748b359013a9826654b9674559164b4127032651730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37584843a79b5804ab297579ab297685ba79306112103253140, color 0x90a6471a6b687490482359a5b28a85692b156b8312103523140, exclude, color 0x3579841438a7b7504328a478ab2876955a1b706912103253140, exclude, color 0x8370654647a7b56ba03123524627b548ba87409112031425730, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023a38782436b9718519b50375b48490a28b85975641521014230, (packedPaletteRows 10 0xa8053220a9011c421a180d05068245340298406c08)) [(0x296b07115a7465436a342857a38577a891687a696801034542130, (packedPaletteRows 17 0x5c002c4016020b00935009a104d0206501722089011c242a090b024b6805b202d840cc08)), (0x387920a495706b526779835a1834764b280ab8545612135014230, (packedPaletteRows 10 0xf040948049404c8826404d104b81834051e0254d00))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3548761a670527b1547036a9b3470a6ba86b565121235024130, exclude, exclude, color 0x0957438961a73129727849b68b934765808b556132152024130, exclude, exclude, exclude, color 0x30a77b81955798b453ba2ab74292a4702398760184103423150, exclude, exclude, exclude, exclude, exclude, color 0x03b289324879a7835350b95a48490a28829ba561415a1014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x395818a741905a7660475a932734a49061bb64985621235024130, (packedPaletteRows 15 0x1e20268413408ba0144a01a4217202b8813c301e108d050a81243402d9016c08)) [(0x5788b43a397644a2205476989748a39627a169a30612105253140, (packedPaletteRows 15 0x5e402b10175007a0144a0224057120b8884c422e208310268244320018216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x025ba184727989684790539178970b266b94356132354034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x59424313aba865706a452b74867862a33681b06812105253140, exclude, color 0x39506547b643aa526b3018ab922085b99ab4868121431025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037a764699543b6185630a42b4256283459154975912187027160, (packedPaletteRows 16 0xbc0406010e90114103a041d00aa4415202b884442426091103088095340298414c08)) [(0x02694715b68b35a8758b3a0684ab718a792a73293921356062150, (packedPaletteRows 14 0x320178200c0225400a810f2104890244412208910218423c0c060488c08)), (0x027ba656b4593a81856a03b75487a38ba24739411912136086250, (packedPaletteRows 16 0xac8006010aa0054809a105c881e4053120a8812430220a1303098124404a98408c08))] [exclude, color 0x526a69973683a75183a76b468907439278a2948021501312560, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b1826943576a5423785a902163a997481373a84a912052418750, (packedPaletteRows 12 0xd005d402e90174208a083d0086404710848604c210e0913024)) [(0x2a7338b6782054598a9031546b197890317b7928564124b013240, (packedPaletteRows 11 0x16081a9015410aa0134a01e440710838814c241a1093050))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5086793427b91372670854a394b7854195b8669212609418270, exclude, color 0x02368943a8a654b935307827a99761a465a49b9112072421630, color 0x29354549385b8b4062b9587839a38791789b360171402123450, exclude, color 0x177245389206852b6069753987a904786897156432135014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075ab7112384663a19320758269a7982a76a27698941034642130, (packedPaletteRows 13 0x1a00bc805d4016500b22059015c482e2217108b8825c40861095012)) [(0x7a1b20b852a463a185069357b23a75617b2692789841034742130, (packedPaletteRows 9 0x78208a40350086500121068814430221097048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x317480727b5395a329b48a845b493ab5b584a560218a1014320, exclude, color 0x03b781769a944326926087984a280379a19b765142631021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9853a453b4477853b27815a456017a4ba7b14b7102302a21350, color 0x30892467a2544632381954986a85097a725a4a6101671952730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86ab0581a79467862096745a965b7379b485b743b912012423160, (packedPaletteRows 9 0x118808c041e010a820b20238820c21120905030)) [(0xab37608983a462b90679a45853947893742168737b120164231a0, (packedPaletteRows 11 0x2e022ea017480ba082d022e8045220090834481621130c0)), (0x03b56a77983468742796045a93587149568569b3ab12012423170, (packedPaletteRows 12 0xd0036400ea005410b94044882e420d10858810c21120905030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x029876b834a537b4356a9b02b45a76709181a637a912312026150, (packedPaletteRows 8 0xbc042c8826404b12048603421120a17048)) [(0x0767b68a83423a45852073b6946a858471a1ba344912012527160, (packedPaletteRows 12 0xc803d021e804d280b8904c422e20950c058421c12220611012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa5892465366b9a18067944689bb0548a9b18201125102432560, exclude, color 0x78240258b74617b097581a33b958987b5656465132431049230, exclude, exclude, color 0x0b6785328a7365253b60aa483b2608b454a6749112741071230, exclude, exclude, color 0x0288639643a385254a2075467a1708466a45879312512046130, exclude, exclude, exclude, exclude, color 0x0a7961438713457564108546836809232843939721521056270, color 0x5a30493647a4790718435694a528653a7a83687121027516240, color 0x783967a1318470849253a95638408a562a16756124752042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0393785a2a61286369140387485abb7645a26b955641251014230, (packedPaletteRows 10 0x3008740889404c881e2117104288144212e0497014)) [(0x03a3815b9972186369240387b859347b85a798155642152024130, (packedPaletteRows 16 0xad005e0203008d4107a010ca02a440f20268883c409a120908468285c121a028d012)), (0x3697785964b18b460435a297b9457a01798278965621532042130, (packedPaletteRows 14 0xf10078203c0456012290034206a040c8802221710888605421020a15024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x894263187556a3075a48b27a84095a76a379256141263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x085477232943a6a92813a9056746aa8975497a485631251014230,
    color 0x237184058942695162469a38a38756a857179a655601234014230,
    color 0x68510271a294734a75024a9356739868a1797268a951034642130,
    color 0x0568271a43597397188490522a198a739564975a6513264024310,
    color 0xa4903983489652472078436a81a64571a89357a17612052123540,
    color 0x024a86935799843872793506a1576816172985648a12034146230,
    color 0x2983a7663475985a9370289a31a93864876476250611042152430,
    color 0x6239a57a86754378647018a592456816394491860912032421370,
    color 0x5832a96a2467348a310781659728a14286a659720631045152430,
    color 0x84994075a83066a7326a479827534738150a38656511256023140,
    color 0x48106745a7998365a873a80219a93272896756540512034214630,
    color 0x63291895a1346254a7476258938a7a758138a7397001024643120,
    color 0x0259a177a8663896560349823465743957a945878712102a25160,
    color 0x23409a63847672810693725aa8756753a985a9848911024543120,
    color 0x974836823575a853a70163a97274a93a026986546a12401241530,
    color 0x7819249425a063a1479067a3583578507916758256a1432012430,
    color 0x47a339578640525a9408a267928676a0389836755611421013420,
    color 0x4569367289a863750285a13457a89702369a64979a11401342650,
    color 0x96278493657658a302a56437a857630a518478597a11204324160,
    color 0x826077a31562689a0598324739687a398164536a9411025753120,
    color 0x4a2513674369868195327809a4a79867126827955601543023140,
    color 0x57094897534a9634a22013a867834847259367549a12016268510,
    color 0x860718aa52146543674207582a96772981667a599031034542130,
    color 0x2673309973a4642504867159581a76a25738796aa912014543210,
    color 0x3598764a508237a9501789a664259470382a86148912631021350,
    color 0x16945638275394a14a3501978596407845657648a821231076230,
    color 0x298073469a763a51073a4592754969a5876457685612132024130,
    color 0x457399a31086428528a30497a978480a796367155612562023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2114 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2114] treecertify1092_2114 (by decide +kernel)

private def treecertify1092_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x317400a57498b9b852a63b8597564b942289a734641201323a150, (packedPaletteRows 18 0xf0403420aa080d009e5001110b8823c302a121501456805b0825804aa2005084280ad240c910)) [(0x07483698ab53917625283b4709b9790864219b855615214024130, (packedPaletteRows 17 0x154807a0144a01a210d1023860542429a014c20a60853008d4414a10a5015248292214902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x014974837b6923986952087a6785b662759b456315214024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29576a84b8578a507295a86867a973347a6b160119402123450, color 0x0ab4935897b4281567a20468947a67457389b591160236b7120, color 0x4179805246ab638b2839564564965b3695742b5012013239180, color 0x453a97869402926a01623b736570a926794a5b2151432015430, exclude, exclude, color 0x08b93762966753419940a1b575a2b64a738127b11230424a390, exclude, exclude, exclude, color 0x56908247753ab1204a67835456857b6375a12a7112043236140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023a44873879ab512374950819a69047287b593a5612518024310, (packedPaletteRows 20 0xad005e080a8047280a9105c4812210d10448814c300e108f05088215c0c1a048d014a6105b00914056904)) [(0x719a5537b4996345690674526ab2605784a236b98b1231402a310, (packedPaletteRows 19 0x3e00ae90034201a0454a02a420b10858815c21020a0904286804308218050a2055014248012090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x396ab51548b964298b4a5456204b39183274689012831021350, exclude, color 0x0a47186b767943b9792806a89a29ba67619ab65312341021340, exclude, exclude, exclude, exclude, exclude, color 0x04b77814a65883b4a5b46a76390527163257865212631021340, exclude, exclude, color 0x837b037869a7498920b85465593427258397404112041521360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04637937318a6642a515a26987b9a287490589738912541021460, (packedPaletteRows 14 0x1e90174084a011c88164057108a8605410ad9016c20a6085aa029440aa10)) [(0x32784a94851b6193a5054783966847069829628b5612135024130, (packedPaletteRows 15 0x55400a8413202088854421e20970c0484204141e048ec80761053042d5012a20)), (0x0b61834231a8474a9265249b03a9b470518973ba5912356086120, (packedPaletteRows 16 0xbe005d080a500f220789034440e210d09088213c0c1a024cc80a6102b04295010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47570869349538624329805a168071962968756112435021430, exclude, exclude, exclude, exclude, color 0x08466793617414593589736ab887452053b9439212153028160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b27a7194506942b14053987679bb37a81396525652146023140, (packedPaletteRows 19 0x4600aaa01140219404480aa241510888815c21220853024b80a5320218416c10a6013aa0214402a02)) [(0x83714b69145067b89120589376a94482a69b27545652136024130, (packedPaletteRows 18 0xf80118023a1015040e810f22019015c442a21130c098423c091d9014c20a60152a0294414a02))] [exclude, color 0x812b3827b9486543b062a919a4769ba3916b8564013a2012340, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa39649682b95b38255184367484617285176956001235014230, exclude, color 0x0478a985947aa8254356097315289a62a975856114327031240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43a26b2745067b6a2053874b7a8319a81b75656151246013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75a9874556289344287530a96a371661a2349b6103214027150, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a35b5ab1627812731698454b6068547638ba525908312026310, (packedPaletteRows 20 0x7e003e00a6a0134809a10250226804728089105c48122117104a86054242a1088c8026102300915008a02)) [(0x5683b842918a5412739b572617506745873562b4b204312068310, (packedPaletteRows 20 0x7c014d041a810728049104c84222111102a8604c141e0853030980a4c04a59014c2086014aa01d4414a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa9640325ba48328b4b583265a9678450847ba8b11315206a430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2583786b475917a4603859b2a97193687432b9810615402123450, (packedPaletteRows 16 0xbc405d20168407280690844421220570846828340c1a0250c80060852a029420ea02)) [(0xa508926342147b867892365a9ba63b89015378640b12105453120, (packedPaletteRows 16 0xae0056802b100f8106c02560096840f41039405c881e221310878183c0525500ea02)), (0x6a023529531477980489625a86b39a8571b4a863b812104543120, (packedPaletteRows 15 0x57001b400d8806c0255201e841540829102c420e208b102986004051d804ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x32a780594a68a8256980749780963a9736a5256112735024310, exclude, exclude, exclude, exclude, exclude, color 0x07ba9224968763238a54b67b68476850347b9a9112103834120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24aa638786b058725410539476b3a3502ba9b5685614126013240, (packedPaletteRows 11 0x3d2026804f28089105c420e10930421818440925900ec20)) [(0x83bb6a4926a0579a5310549376a9b2504ba425685613126014230, (packedPaletteRows 17 0x11c008c8046201f04118047a104ca01e441721078904c30261083030281223401d9016c10)), (0x309ab724568971839a208659b4546869a576745a7a12103536120, (packedPaletteRows 17 0x179004c401e042ea00928029080c482e2111104b88124300a12090849821140c2d9016c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x21aa634398758753982954696740861779a6156041325014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3096a816757aa867103896454647982a9a34785212103243160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0832386a42998657a2794508ba949073a1758a365612175014320, (packedPaletteRows 11 0x562022810d220b884543026084d024b6801b202d8416c02)) [(0x094138263a7298579a719b06ab6b9041a476a5835621543013420, (packedPaletteRows 19 0x5e010ea0114209a044d009a501122019013c442e20850c068423c14220611024780a43400d9008c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x025a31739776891368b9564947a826986245756142385024310, exclude, color 0x34120b893ba158269985603b560784126985b65142639024130, exclude, exclude, exclude, color 0x7a94a6581b06427b809768b720975a96734b565121456023410, exclude, exclude, exclude, exclude, exclude, color 0x037387942826a54920a786ba49b71687619a356121843013420, exclude, color 0x8a6037475675b29458391986274586396b572ab102013423710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x215a78434790662990685271b964905ab87a63545631327014320, (packedPaletteRows 13 0x174081a0154a02a420f120b8844c1422084d024980943402d9014c02)) [(0xb094182976aa52793a87526454660785b8536a797612103538120, (packedPaletteRows 16 0xbe005e402f1007810bc01050412500920218814c3026108705038183409298206c02)), (0x0374139b98a679682a08b6475468b7249a4b7293781210324b160, (packedPaletteRows 14 0x300874803a102d022a805728058840c40aa084503056802b2015820ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x073846b9565b31a427905a959703ba284579665121634024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97a8b093557238540b3a5427ab1458691172ba986814032421930, (packedPaletteRows 12 0x2c103d401e810340209085c482e208b04266803308198204c02)) [(0x30761b39648b9a4828b79a5654680a524a48b2937a12103243160, (packedPaletteRows 14 0x2690014105a04548086240b10818811424261095042b8122b4015840ac02)), (0xa0991426738276ab70869543546b6548a453ba628b12103539170, (packedPaletteRows 13 0x15c0029103c8412404312078880c40ae108f05028125c05218206c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2b78345258971693b0a82a87068547136a9b59a715123063120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x569827b26847540a8169338608456773569b2a9117302432510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a756473a86514752250b841345ab872a99437a3912301218750, (packedPaletteRows 12 0xad000601228113202b8824c409a181708468283410ae0485012)) [(0x0ba716a53694a645239583410a8492804963b7927912351021b50, (packedPaletteRows 9 0x15a00ba805d202e841341069105480a22109042)), (0x05a826883ab351496575034612b6967a28b94b6a4912401217850, (packedPaletteRows 13 0x15a000c023d0416811522079084c809e220510288603c240e084f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37954987a46595250b73928a8728ab7148b7a06121403123450, exclude, exclude, exclude, color 0x048a68479b736a28523b641ba3174ab03496a69212376018720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082498673566ba57b3485901b4219048737914565621375014320, (packedPaletteRows 12 0xac1045202a84114088a0114a00a440720298904c422a0615024)) [(0x0ba438743278a95a82239b0715a79051a67314b5561245b013420, (packedPaletteRows 14 0x2b40175009a103500a6440521069011c420e208d102886044141a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2947018658a7386197539028750478591278665143269024130, color 0x08974173a8362961b26b771965073aa826379561429a4024310, exclude, exclude, exclude, exclude, color 0x014387a7988b25894b597b397903b194b157856321425013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9208a75538446b247036b1581683b67a2654937a8a12015723410, (packedPaletteRows 10 0x2720138809c084e011b00555002a015c882a210f030)) [(0x0a973a85473466a7b632015815b73582428b547a8b12016423710, (packedPaletteRows 16 0xd002e202a90154082a014ca0264413210990134480e2107102b8485c142e0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x59086b34b547a6537820659b6734ba297386486112019423150, exclude, color 0x63475a754b28b049a1367a84702a48b8a53428b112503263510, exclude, color 0x3a0969b8418526550683ab44ba56726a32b199b112043523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7215336872a739639584a1584476580946a752b819201426730, (packedPaletteRows 8 0x6c08554016811320218811c30220849024)) [(0x205986336176398b785a1462b654b9570a58b4399014201425360, (packedPaletteRows 16 0x2d003e040b004f410ba0455008e500f2107888444222209510238420c1092048f012)), (0x60751b83697b7539583264a146a8975a02a785b9a013201428730, (packedPaletteRows 12 0x6c1036010b0057420b91024420620530c088422c142e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4a768a6456954a1973286697384570273954a01123102532460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b7628a3506137946498a275456a571803ba485158014321b2360, (packedPaletteRows 15 0x3e802710138049c0145202e840d410ba043ca01e4043120288144301a0615024)) [(0x02456839b7519b789186b702b57a7043538715645642139014320, (packedPaletteRows 14 0x2b00854803a0144a01a241311068843441221811084982854092a0293012)), (0x7851a154b076a37b347a5268456b98a202ba87399802143235140, (packedPaletteRows 12 0x6c101e041f00914806a1045021a440b202a88414409a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x287a8406795363521749652a6a91a84679317a585601325014320,
    color 0x0a6384134879a2971a724a095359879688a527166513264024130,
    color 0x278875419340636917a59072a694067a8934a8566511235024310,
    color 0x3087a516436a94528094376191826498a65a894247125032a3510,
    color 0x0718679493aa83a5165329460898528017a4a2576512634024130,
    color 0x3728a81a5619829857103954a645662a764973585701423093210,
    color 0x493608239a77125784a682045155168378a657490712034156320,
    color 0x738504a93648219462a97148456a5973662781952601032157340,
    color 0x29a7856574341489032478a6834a1367936759216019502123540,
    color 0x273895639a6076a27441850293a488074567534a5416123018720,
    color 0x1463a9734290657a82053a768957a054998376516522146013420,
    shareMany (0x0634a274a8659928b815920a3569605b3259b4868b114320164a0, (packedPaletteRows 6 0x1f100f8107c023e009ea017410)) [(0x4535987a29b787260b1823653658a0597268a459691143201b430, (packedPaletteRows 6 0x131001810ba8055202e8117402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x091657a3587627843869042aa3645869129851677a14032421530,
    color 0x98577622a6885347980192a7364a96539a836574a012401341520,
    color 0x30957a36478534751906872593581692a296a471a812403216450,
    color 0x62399841a57a42478354167946550a918738a6928701302125340,
    color 0x09942a631785a36562a17984781853670482a973a716402342510,
    color 0x277a9354667a98245608a39146808756485a96423011203425710,
    share 0x38a69ba47281253b5478610946567198b852937a7001342126340 (packedPaletteRows 1 0x7880),
    color 0x265805164798373429309681a5a84973564546924912071321780,
    color 0x948560337240518a7941698a73a75785079814655623126014230,
    color 0x78896a2354a26976239142784a7a4091513579865601356014320,
    color 0x47a804369879456830249a6786a75632823917855612159023140,
    color 0x7557a693a0883465408239a19142805a764287353912613027610,
    color 0xa658434891585169279086a4456937a25793a2616a02031217380,
    color 0x84286953206127634058973a6a4790481a7145865631275014230,
    color 0x9428767a205126754058639aa947904818541a675631235014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2120 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2120] treecertify1092_2120 (by decide +kernel)

private def treecertify1092_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x485291873a7a973189695482b23a70657974158a5610234024130, (packedPaletteRows 20 0xbc04350422810d21029015c42022087090b824340c1a0256d00b6102b022d8054a20b5015a48212116902)) [(0xa266b3089738573189039485459a35647184a596b912012526130, (packedPaletteRows 16 0xae003e081301054202a0134a01e440121078902412198108c02b5103a809d210e902)), (0xb3a10248a466778b51024983975a857464298b178915032752130, (packedPaletteRows 18 0xf8017a00bc041d200e8115280088854302a120d0484821334019840cc086601324811210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96380a86671375605739847a85574685194a27a214012452130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2871a044b69a578b25354786b3a62648792926ba5610135024130, (packedPaletteRows 15 0x1d0422811140219400c882e2101104a8601c2426084703098091b02255010a20)) [(0x072a88414ab96b396526473839862479820652b95615135024130, (packedPaletteRows 18 0x2b40178207a403d080e810f402194054882a4215202b8904c302e0617024a6401b082d8116a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0675825549a7b327a3804a18436b67457a48949112032185730, exclude, exclude, exclude, exclude, color 0x5689333a12a921a695743794560675484951684120241065230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a79a735819316a394067652971479252789a5641263a024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46839198ab4a52ba14748639b7359076591768b25630172023140, (packedPaletteRows 18 0xb04098086a4015081a8107202b8844430221095048a8213c0c158410c0856014aa015440aa02)) [(0xa31b7299b744515624648739795ab067582a35715630261013240, (packedPaletteRows 21 0x15a00ac4056082300474088a014ca02e4417210b9014440a61813084482444109a0250c808610430211500aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04a2b879b6a774892980a381a6986b6231b8756113247031240, exclude, exclude, exclude, color 0x1482368a9603723a9145656a786457945826aa5309251014230, color 0x4912753841a6689063a74532798529793a61565102746023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73aa6b82349579468367528a456087a5989b75311510142062340, (packedPaletteRows 16 0x2c403e080a9013420a9014c482e2201104586044109a028d01226011aa02d440ca02)) [(0x3821007a9167567a9b29ba754569a5b46b53a9215614032421370, (packedPaletteRows 21 0x11c003c401e080f00978028a8045201a84114108a0445009a2401110a8603c122e0845030261042a01d440aa02)), (0x43a1904a574866317596271a72a278394b29a6755610536024310, (packedPaletteRows 19 0x26008e8057202988804412e20510c09848542122091104228125c04a19010c2086012aa0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93065a54371ba7925a78b48ab652749a014287630612103423150, (packedPaletteRows 18 0x2740118089c011d4022810d280691034842a20490c0584844122e084b03086405b02155010a02)) [(0x45795386831b5296803574a96b7706b8913287460612102423150, (packedPaletteRows 17 0x98804c04260116840b40899404c808e2107104686054122e084f024a6405300a95014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5487009478a3b2a83b2a93758b674529a518792131042157430, exclude, exclude, exclude, exclude, exclude, color 0x903124659784a59851628176465870547869270317203623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x438a2366957741294597b438874a5058276b276a5610193013240, (packedPaletteRows 14 0xe804d280a91004412e2051048b8210c0c260293012b6804320298416c08)) [(0x483672b294537a857316b439b7956058627926b55610194014230, (packedPaletteRows 20 0xac105e021ea011480aa104504228111402294034882a2401104788114300e0903030a8125340299006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x93450316a3a92a689879453729588a564587a65110264024130, color 0x4357098ab5896813aa9422196ba3589694b5856120214024310, exclude, exclude, exclude, color 0x04b2956719a83281689b0455299345b27382656141638024310, color 0x247806a3269469875a4733854a06754879a6254115132082630, exclude, color 0x37a02387491241975695a692a7a463879176356250541013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79b8342698aa327a137846b367802678548a6b795610194014230, (packedPaletteRows 12 0x9a104d02128047120088234302a090301246802b2015810ac02)) [(0x0963153b479582478054a643567a89657792a8636712102829140, (packedPaletteRows 19 0x5e200300974809a084d020e500f202a8820c40961817090b8422412160851030a8125340298116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x283b7494ba0631549205a86a5083b6a95468b65161239024310, color 0x709541a87b82b27a738435679a3150123a8b43021540285a170, exclude, exclude, color 0x8a234b49659a685492a2a965058376b139a6556130124014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0958762861a8936975243567875940257349892114302435160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0298b83786bab651576a98435673a967016b75a39512102a23180, (packedPaletteRows 16 0xe0026020a84094082a015c4412211710458481c2112090b01446802308258108c02)) [(0x0796153388a24ab99084b743567a87435572384aba12102425190, (packedPaletteRows 15 0x6011e900d22069082c8086241510418811c300e1211048b680330825810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6394973457249314a65a56348065737a265311b012102a26740, exclude, exclude, color 0x077829563658462ba87436579a671082a6713ab114302432150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa87b69b12695ab7a83293176982ab067598365744310321081520, (packedPaletteRows 7 0x56802b008d10808824c120a0617024)) [(0x64b793819285aa465b29317872ba6087596365748a10321061520, (packedPaletteRows 14 0x2f40095004a405508128117280a9105c842e405310808824c408a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6484a8b327911589326319772a98706836574b951032106a520, color 0x245b0899747331275a94b871b9a43b979872565130512024310, color 0x594a07368923419857a26a27697413a93657469110625045120, exclude, exclude, exclude, color 0x42a08a73b256169b236a59a8b46541ab356748b012013453120, color 0x392756463558489078b1578596a189628641360129403123450, exclude, exclude, exclude, exclude, exclude, color 0x43709a82956a2156796389a657a836957b21a56130241013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3687028b531177859a2951a44565a9837942a758a910432042310, (packedPaletteRows 13 0x178803c0135401a900d4206a083500ae5001104b86014242e1093042)) [(0x379507969581782b354268b12b6b86479a16b4575640321014320, (packedPaletteRows 13 0x79003c405e010f0051420aa014c8812421320208825440aa0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3854a3917a48ab5142a6738508b465764b8a167120123053420, color 0x5a7a766439372978a841545618b536932685a86012012524370, color 0x2a79b3569b4146502143987693647b357892660117502423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67b49382549a737516328489a7307b3695a364874b10512062510, (packedPaletteRows 13 0x58806c044d400a9017280b9105c8416405312008824c40aa1803090)) [(0x6b280755329a837449a37579a861294689a842568410315062170, (packedPaletteRows 14 0x1b400b880ba805d2012820f408ba011c880a4201104a8600c211e0913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x370b5049a55791a29a8b5456a893b48a39421b1120132824350, color 0x8250b773529a36597141a64864a97845a9673a7016013482510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64930973627746b318754285b64b745965824b69ab10312025310, (packedPaletteRows 9 0xb40299402c80a22101104b8424412060617014)) [(0x5a684693527976b81b9342794a80476588b24567b310312024510, (packedPaletteRows 9 0x15420aa083d0222804728069080441060613024)), (0x54b8ab6352769a3519a8428a54604968592843567610312024310, (packedPaletteRows 9 0x1728069105c84264041104a8814412260843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x84970415562674856a373694a56497319857469120321031820, color 0x24863159931787950265a6470765486574981a9184321075320, exclude, exclude, exclude, color 0x7280b5369748b978543b548313952654923b7a9012017325180, color 0x28354971569a7a097466813a906a43476a58206131702423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8923371679832a7689167398047865219867456450251014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51296827a437a932a47095386a9067548b4859a69731281016230, (packedPaletteRows 13 0xb8080c025e008684154101a011480ae20490c048245c10aa0297012)) [(0x1a73292646b89325b763a13786a057864481ba955640281014230, (packedPaletteRows 15 0x4d202a841741079403c881e405711008821440a6121308438243410a20617014)), (0x45953291764a37617b40a2b264706754887435b61a81321068320, (packedPaletteRows 12 0xbc0406010a900b4205a082d02264413210890154482e2115024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x391704a6783a96928303984556794574684a52672812012457130,
    color 0x2487a069453573918775a291648a7895483a45296510312024310,
    color 0x5a3982049173286165a9374768a0675481a925647481231065230,
    color 0x04329675491a7318a5854037786a997482aa27596512135024130,
    color 0x35a812498377217265a746534968a64a8248a7516500135014230,
    color 0x8a7963942813a7568a2475914560a8596693a2785110142062340,
    color 0x7926354518789241835426a879506745839658474a10321067320,
    color 0x29836a753494a46802748a87a36a18693753a9866019502123540,
    color 0x396804269374a817652a59435a47670654828a56a517132082130,
    color 0x472807496a512391a25a465a967a3587981369576520631014320,
    color 0x0969754482753a386a495734567873690a17624823121028a6150,
    color 0x269a087354771326386549842a6a5968256a41979710137025130,
    color 0x76328406145422859a59a273a9865059816365749a10314736120,
    color 0x5a78038619a25a9637825471456479856325467a9610312024310,
    color 0x867a39853241792a378261275a9046857a1794656540351014320,
    color 0x7405926812436364298a756a73948097656897a3a910512352410,
    color 0x7a384503527697a3827641a1495047685925486a5610312924310,
    color 0xa1926296508174824560a9748a960845785749a15833271016230,
    color 0x49750385273a63421a2589a787a656a7953365749610124048120,
    color 0x94a587a7832452914568904a3a5489a6313682755601261013240,
    color 0x4209950a396243684771a85254684a7965a683746810312725310,
    color 0x74a59a22864673644837a55793806837183176a23910512052640,
    color 0x56390a135674782629a843a24537836a583a69519510241021640,
    color 0xa1875287961124394250a69467806845775961485a39321067320,
    color 0x9a30682757319865a284972547608943663198a55641521014320,
    color 0xa863995648371a654718a93984a0427861749a655620175014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2128 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2128] treecertify1092_2128 (by decide +kernel)

private def treecertify1092_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3284a7ba49078b968a150396479b75150188956a6012326135240, (packedPaletteRows 16 0x4d001e080f01154802a10150092440f104a8600c24260917030b8123308158210c08)) [(0x947b6691890362431b350724897b682806a5b876a012143235140, (packedPaletteRows 15 0x4e102701094085a015ca02e420b202788444090e024ec205608530229440aa10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x316a7594604229846509b376a379b032593a670421715235140, color 0x549276a59847b35930458a6617450741386b770126203139250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07ab9277583951623950a47b834957464a9188a121032452130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08423a69b6498672491879450a3567b56b59a8235612358031240, (packedPaletteRows 16 0xbc01554022840341019085c809e20890c0184824122e084301418091a882d4214a02)) [(0x0b42362916498a7698187a45033567b5685a172b5612358031240, (packedPaletteRows 20 0xbe005608269017420ba0445008a441512068812430261209048a8120c05118410c10a6013a88294206a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0a485bb34278187a4a807454565a2b93178527b321013253140, exclude, exclude, exclude, exclude, color 0x82630754b674396601a9458b8358b3359b487a7112027431260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2980682763634153863498574b5375746a7159b2b901012752130, (packedPaletteRows 18 0x1301158029a404d08268115402a901244222209110268243410aa0254c2086044300a94408a02)) [(0x2b4033a937684167857245a3a5643574649162588a01012562130, (packedPaletteRows 16 0xbe005d40269017420ba085d022e805328098604c241e0a0f01276104b00ad4412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9014842966ab36a75319bab8718640362957ab4127302732610, exclude, color 0x423968845076a8963192595ba3b948126859a56301542021430, color 0xa0b7519282375768a9354345767830489a317b0121402349150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb1093284a18a5754a9b658136729b0467354b7925812305732410, (packedPaletteRows 16 0x6c040d02265013220a90854441a21090c068244410aa0601014a809030411804ca10)) [(0x3256b8748a105b97046891b37a15890a7a8b34755612324034210, (packedPaletteRows 15 0x1e021290054202a0134a01a440d20288825440aa0857024a8092304298112a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x38a580946905271637845796a3a730672318a41142124036250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35180748ba0982347b18579b51b89027459b356912324034210, exclude, exclude, color 0x450978596483638940a27634975746b72841520121032765130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016467b7a838ba3469253b064894287b27a58a678921013732140, (packedPaletteRows 16 0xac100d08268103402494054881a210d10458811424260907042b8125b4015820cc08)) [(0x0629487a54197b748124b76803358ab805a712855631352032140, (packedPaletteRows 15 0x5e081a900d4206a043500a6501322099085c481221150c028485c09298416c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0658784a6385931b56401ba54b6aba85a7b2319212043236840, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0856512a887693518602537749a1a7693795119421043632840, exclude, exclude, color 0x458074538617a9b632b7904297850658a327556912143032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b3948574839aa217b87a60927835605b14ab7825651214024130, (packedPaletteRows 16 0xbe0056082e90174089940548826404911068821c300e0a11030681244050d8414c02)) [(0x0139485a9739bb276a24067387a35795a64b27a95651214024130, (packedPaletteRows 17 0x1840bc100d08228103402a9404c882e240d102386044121a0857030b8124340298116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa89256a464853769402656128901a7b45791895132305132460, exclude, exclude, exclude, color 0x9872b4795024465823106573b8a59858217b965141397031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x048156684479b9564850aa319890862891a5b56321235021430, exclude, exclude, color 0x0298852297137a93b2408a78b57059b49358756451314034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036b17594558a7a8a5062734842674a6b237a9486912103832150, (packedPaletteRows 14 0x2b02134803a104ca00a404910418814c3026120b04878125b402d810cc02)) [(0x48b9a74376059b18203568747865b60591358b6a5621213023140, (packedPaletteRows 15 0x5640130809808aa804c80aa2415108a8825c0c1a048501296805b04258112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x035b8194a671ab5609b535427b7b641362a4749212a03732150, exclude, exclude, color 0x067451a8b3879b83409a729a757b561457ab256821294024130, exclude, exclude, color 0x4968a59625342a6308a15795467946a63128407181203431250, color 0x07456475a6892a8567809946a5805a1325974a9312123013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x639508549a197248367048a531a36945476867a9ba12021715230, (packedPaletteRows 9 0xd8407c081d400e9005420aa0424a0264411042)) [(0x5308465ab6b48138526ba703192a6b58ab5948a27012031216830, (packedPaletteRows 13 0x95003a0454a02640491204888244212209310228244c109a028d012)), (0x860a3799861b3234864053b791b6387547679568a912021715230, (packedPaletteRows 8 0x8c2026040a841740849082424120a09012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x730854b966138524a6703192b769b9759487260812031214830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x60b739457a8325a3ba5062817b8556478a56b90321042627430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x382948b73aa541458a50a7296b967b96867153940621013453120, (packedPaletteRows 12 0xac201e041e900d402294014881a4049108488254122a084b014)) [(0x3b8075145b1862971694860273594684aa76543b0621023435120, (packedPaletteRows 17 0x15802ba805d082682154028940448826421120278843c412a205309098280c10a60293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x50416456593a48790a38472a2889152387a5678172306236140, exclude, exclude, exclude, color 0x631a7a56424783951976a12a2546759547ba370012093236410, color 0x75213a87945b895908a537b348a872b9387240612410b423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a673883794b3a59263045848b9356472b75489b921012457130, (packedPaletteRows 14 0x3400f9001a100d00a25015210a9013c4226180d090682814109a060d012)) [(0x03b986aa67685128a3230895759ba57469b1652a4a71012527130, (packedPaletteRows 10 0x340074803a045ca02e44172108884444122204d048)), (0x7a30034937854281954895636a9835647168472ab421012527130, (packedPaletteRows 7 0x3e022aa015480aa1035020222110c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x375485a9b2579b798a315b2a7889a74a8936206101403123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0798564a8b876ba365248309246a3408a13a52473912517072160, (packedPaletteRows 10 0x26500d21099012c481621150c0882444109a0609024)) [(0x0b2786247538973b659b71081435790a3536892aa912516036270, (packedPaletteRows 11 0x4540129017408ba0124a00a441110888822430121213024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x27a40965105a37643a5b9629a3578450962b756117236024130, exclude, exclude, color 0x02868675437ba7357081964b589b53134b75659412021316280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a8859489276954640a37b47a567a813476a279521012628150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a329461958457b48b25a03b72a33017653b8795612845032140, (packedPaletteRows 12 0xad005e021e900d402994044882a404510218605c1206084d012)) [(0x2b4037a5a846a138034a9827873a9574619284759451012725130, (packedPaletteRows 10 0xb04174806a105d0422811740269103448022215042)), (0x0364784b49613a8628b5a904b7645a5b7951a8365621813032140, (packedPaletteRows 12 0xbc041d0426804521099013c482e210f10228485c120a0285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x38a475919ab5389904b8357289746a47b158256012735042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0a561986454a62437130429859847756a3698a258712103235640,
    color 0xa124823636567a38305798a4867a30756948a5625971412042130,
    color 0x75492a947580636185036748a229875a8798a4956511236024130,
    color 0x312946a247578896a4407589a37a85456a8537926501312032140,
    color 0x34796295a80877932a801576a4486a5892a618536511243031240,
    color 0x3291654a346a9876912a8753948a75746781a2494001032762130,
    color 0x293756a46859748908537a268a751a37937249616011402123450,
    color 0x0a544728979a626351637094283948576452854a58110326a7130,
    color 0x0457a893a6198723a13849068a736605794617a55621254024130,
    color 0x0179458936a852a623459a788a93667507452a965631214024130,
    color 0x38a05165956287640697a48369184479574359a1a712023431260,
    color 0x0228a674935726a8538106274993a48794a475633915301481520,
    color 0x9046274a89354839a60a681574456685952719837811203531240,
    color 0x4613081936a97325960794387a934574665784218721052421530,
    color 0x0753982a874164652a61798386a17647032586a47915302432510,
    color 0x307596a624569728075a14638a95754a84123789a812301431260,
    color 0x034a49836871568382590a3737469574676158a4a921012752130,
    color 0x24750839a4893639a5308697a1a7546478578a545612129014230,
    color 0x25a0783374491569840a6598714568a7464871a39712023163250,
    color 0x166803248379a35796309748a45835746879a4659021012452130,
    color 0xa6457483562974769701348a8a9240a8653789a26012103213540,
    color 0xa77801893a6295134023a8976549786a512947a65634152024130,
    color 0x1a832287643953a647503a983698a5746a9754827801012452130,
    color 0x147854a7098658a4807495a3372a49072a3952765621318032140,
    color 0x73087a86395951a36039478227596856a12986755641214024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2180 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2180] treecertify1092_2180 (by decide +kernel)

private def treecertify1092_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x064351ab86895235b9a3960447953980a6571a6b5621241031240, (packedPaletteRows 14 0x2e900d4087a0114880e40570c09842441422090f042a8183c049d8116a20)) [(0x014a5b729889773a2935680447853980a576375a5621241031240, (packedPaletteRows 13 0x15a001a800d008e4217120b8885c422e208d042380a53082d8106a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4108594b65a5b1636ab89938a10786358a63469221204534210, exclude, exclude, color 0x071b26a567989a387a9b6842ba6387b03826756412149032140, color 0x47150674b93283a638704a9b57301a7bba76556221546031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2346a1a46908a79532b9486a93745a56787125935601271031240, (packedPaletteRows 16 0xba084500ae420d202b8884c42121801050b8185c052e0248c20b6045b00ad4414a02)) [(0x213687846b0453a54bba348695463a8278b2a1655601b21031240, (packedPaletteRows 15 0x4e021ea01340878903c421e205508408284c120e048ec2076041b009d440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4187792b9a2494a074b9883a4b98ba6b2a17356301381031240, color 0x013a574a45658ba72408338962864bb75386a4b221017637510, exclude, exclude, exclude, color 0x079b824b67a232b38a906a946b28ab62a873456141613034210, color 0x0a978557844598ab46953538191670347ab18a9221304132750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6480315b759b25a1b7836079391a96432276983b7021047236410, (packedPaletteRows 15 0x27001704174804a102500a2421510498605421220a0b03058124405218414a20)) [(0x715935846a89ba43b62b60a8b930ab8233ba49256021415235410, (packedPaletteRows 15 0x3f001f400f8407c103e011f00434201a044ca0264413210a8904412220850a02)), (0x6470515b69285741389370a539b53649ba9867328021048236410, (packedPaletteRows 14 0x2b00574804a015ca02a4053110a8811430260a0f024a6105b00a9440aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b794a984652b363680b7a74682456898325ba45621713034210, (packedPaletteRows 17 0x1840ac0406012300534801a100d021e501722079014440a6180705068215c092d8112a02)) [(0x013794892865aba536a587a85632ba5608a967245621714034210, (packedPaletteRows 14 0x1f40018404a800d0806810f280b9101c841a181308438181c050e0246c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x41375a98a806a6937659869587857a279863456021213034210, color 0x6094b5249b7681338764a473937b4078324a9a012120a639210, color 0x4135648292959786375a85937056b9379286465021814034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086b451359a746395753a02494b65283ab91796b7921081421850, (packedPaletteRows 16 0xac2045202284114023940348812208910238604c122a084d03028125340298414c08)) [(0x0265651a4898673ba8b57024347a5873b2a1a7b64921041321850, (packedPaletteRows 14 0xa810b28059105c841a24171106884344126181305038244c1099840cc08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073153a68769834a678095497b68042391a8449221a41021670, exclude, exclude, color 0x07b5598784236599568b464b75463780a846789121201461250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015726932b479a3886502454b76b8476993861576921031451320, (packedPaletteRows 17 0x17804aa10448426405512028845c4112180708488282410aa0615024b80a5340298114c02)) [(0x0156263895983a494830b7b4a57574a3973b98453921218075210, (packedPaletteRows 17 0x1840bc0406010684034087a0134a012420d202a8905c420a2053048a8183340298116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01596863827aa739035342a878924a536724889421016456710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06945a738376147360524139680a34a37485259821215028710, exclude, color 0x893725643563a507984a47190a649396b14a210251102432650, color 0x0558a9b4768b637a0299467b7653abb3a415669221091341520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b9815475a673539b84a50b6a463826a843367488921021361250, (packedPaletteRows 12 0xd00560206a00f480ba043ca0124213202188114212a0905024)) [(0x06b8a5375647b237585436293491596731017b388921802126750, (packedPaletteRows 14 0x2f4015900aa8035022e4417210a89054442a2113104a8812430261083042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037159a68289634a726099438a46032a79a64b9821741021780, color 0x0b6154a7878947693480b4397b27043a6a94739821631021680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b84173986394684352a940b4687a0328a35b82656216a1021340, (packedPaletteRows 7 0xd4026900521018813c211e048f014)) [(0x0398149b7627479b588475064b663092ba5126895621531021340, (packedPaletteRows 15 0x56008e90074208a081d00ae501520278905440ae1805050a8213c09220295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x09a47486528963b9aba65484ba9a2035128b956121538021340, color 0x48969473aa326573220b5785308596589136407121104564320, color 0x75a031ba538729347475645694a352156394a6a021021941370, exclude, exclude, exclude, color 0x41538a76bb0a37509742b698a709252943b6a56921314024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082695a7b9182b51a9b347645233785905317b96492160136a820, (packedPaletteRows 10 0x1e901140229084c421e180708458211c092a028b012)) [(0x0478651ba5972ab929a3b8845233679501379ba55921801381720, (packedPaletteRows 14 0x12a0094804a0825009e500f220290834481a220d10868811c21260907024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0587512a6965b546940a3a486b89ab136974849321021381250, exclude, exclude, exclude, color 0x07815683726951b4597b8b319597a56049832a9621802b27610, exclude, exclude, exclude, exclude, color 0x0b6a5b48728a7816a237b4233785a0831a7b519521601365820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a922b7a38467539738a04456191905a683917a55641257031240, (packedPaletteRows 12 0xba40550222805328069104c840a2405102b8605c211e0a07048)) [(0x01a2797b3982386a8a9607b5687480a9b67382545641213034210, (packedPaletteRows 12 0xad005e022690034201a045480ae210f10448421c142e090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9640246375741858593165485867248532b47ab021013736210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x024175887b98234602b69a74328957a5b963856431651021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa3015925463547810846734768a86752a6897a527921103236540,
    color 0x0297326a4667598a24489503345788a02575782656113a1031240,
    color 0x073a7482964583864984563a9a15695206251a795611a23031240,
    color 0x72442a758990a361850a6487892830429a9358726511537024310,
    color 0x423352aa427a898175785319683807524675942a560191a034210,
    color 0x7298584a79605a6748307593a51027489345a9865611326034210,
    color 0x083578a4573966472926905aa2417973a58a96875611246021340,
    color 0x21980a863a74835a746708a746980976a93761a25641231021340,
    color 0x3a2940978a076516846a591468a6874a09a542835621315034210,
    color 0x01a556247456374898a035875a64876a23297486a921013632410,
    color 0x0237938a58289694a54650a78496575a629a27685611341021340,
    color 0x0934871936a8743a292470985a47a385612786355661251021340,
    color 0x82370476a9a95731a68a05156929057862a563895641314024310,
    color 0x0a9274349a83595a257098a786238972a65738a45611614024310,
    color 0x537a6245864349184097a6a879309567897a31521021102632540,
    color 0x07234896a8732a17469a057a391950a63694a2375611254034210,
    color 0x65a68079155787324549013a24a36389a67874a60912021361520,
    color 0x247519836868797563472098a2965592683197255601341021340,
    color 0x37792684a55a3a591360859754690768a832a9710812102612350,
    color 0x874a532346a67974609758795a30895a324a56919012102312470,
    color 0x246319a3679987134897a5a71657a0862859a4765601384024310,
    color 0x84a292761599321843560779158382a596a534285601674034210,
    color 0x1a095378809234a6a957487284698a57067391a25641231021340,
    color 0x120713a98076a3899864a2786a1a9685023978655641234024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2192 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2192] treecertify1092_2192 (by decide +kernel)

private def treecertify1092_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7305926b518134a7069458a26a284a849574a6939412103736120, (packedPaletteRows 15 0x2e801f0117480b9402c80aa2097090a8424410820296c20b6085b02254416a10)) [(0x0a88326651919b27362b57485498375483043569ba12106735120, (packedPaletteRows 14 0x3800f804aa8055202a8415410aa042500924045108b6102302254416a10)), (0x4086326158b9a217304259687698387463a53947a912105735120, (packedPaletteRows 16 0x4d00260813010d22069014c480a211705078245c10a60494c20b6085b02294416a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a6398b1479b581a042836b94a3986547579612a7803142026130, (packedPaletteRows 15 0x16082a900b40239102c8096204105058215c0916024ac2066043b00854416a02)) [(0x39b65b68524541a72a081953798560467a7234b61021301732450, (packedPaletteRows 18 0x1b40078089a804d0826804d280b8905c442e211510288423c122a0848c20a6084302114410a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xb6544a72b95748b09185336b57046789137b618221301732450, exclude, exclude, exclude, color 0x62014379692968783076a54456a21935748a157108423a13260, color 0x84a95678263715403965896587046743987a11a221301732450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3146825a657462b78509416a98509685757928b3b012304738210, (packedPaletteRows 13 0x7a003c105520068415280690114412a108f048b6082300ad4414a02)) [(0x8243a154699a3128790542ab67b076598b5917435b21304837120, (packedPaletteRows 17 0x18048c0155082e804f210b9015448062097102784834122a0488c200608328819420ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38b6494ab5b839a508296a6b206817962a4830a121403132450, exclude, exclude, exclude, color 0x48ab26a9608735238ab763569578a067ba85176113142052430, exclude, exclude, color 0xb865345b3873618240719a550a7826467b528a7121304264310, exclude, exclude, exclude, color 0x83a0287769a1794650a3845656892737965820a121043235140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa0928463755921656574b8b5897148670863b1927b31203423150, (packedPaletteRows 15 0x7002b4015820ac0456012b00574089910244812210910268284410a60613024)) [(0x6098751375745816a5648292675148670283a967b031203423150, (packedPaletteRows 14 0x2a8211280290124482a12150509824540c2a0292c20a6045b00ad4414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x509368257748156678459936a846708721963a0121302432150, exclude, exclude, exclude, color 0x7959378a30421656578a3816648973283765956101245023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34597586981a722b039756b82670675988915b647012304634120, (packedPaletteRows 19 0x27000f01078024a8025202a8417408a91014441621170488821540c2a0494c1056045300a9420ea02)) [(0x3871874ba6525a0634a5974569a9a2468a4976326012103234150, (packedPaletteRows 20 0x9c0245402290114200a08450222804328019013c421e209709098424c09020296c1076044b00ad4210a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3ba7b66719586803952ab275460978a669ab7a8125103237150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067946ab161a345285ba74065431a2803b172b433912537057260, (packedPaletteRows 15 0x560822820d40899404c8822421111048824424220a11030a8124404a9a016c10)) [(0x0978a6426a753a62150384676435948351ab81393921207178260, (packedPaletteRows 17 0x159000c024d4026900b420ba0144a0164415108a8813c10920497012b6805308158216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x38694a4baaa48b0349872289b40789567138a65121263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x563934a7844891ab0b9a5426457b819571a9b863a021203523140, (packedPaletteRows 15 0x5e0117004d5006a40350802820f28089100c80ae1091030080a3b401d840ec02)) [(0x5b37641384487a19097a542645798a75b197a863a021203523140, (packedPaletteRows 18 0x2f800b8026a805d202e8401410ba045d00a2440d12068883441261091030080a1b4029840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0469a9a857295a882540632a4554091a8746965131326034120, exclude, color 0x0524942a8a7615886b57a4b8b85420378a65465131326034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90423b267947a58a967b52b38a7579a801537864a012104543120, (packedPaletteRows 15 0x46042701138026a405d0222420711038820c40a2120b08488285c1219a00cc08)) [(0x147b20b76898a63427a50b63975085a76a9134685652314034120, (packedPaletteRows 13 0x3804ac012520228417280a90114480a2113050a8211c0c2da00ec02)), (0x3602165a984ba4098623575a29774865a8735a649812103473120, (packedPaletteRows 16 0x3c802e021a840d408a9405c4806204904888215c0c2e048101456805b042d810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0987365a435432b1258a0b7974a8918a974b92a36912342078150, (packedPaletteRows 10 0x300935007a0444a0224047108b8810c21160917042)) [(0x097826a176b436b865b3184a34576574a2082ba7a912351031260, (packedPaletteRows 11 0x6400aa0134804a104d0426810922058425c1222084b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0787641a669325a359a17465437a8370a297849212531051260, exclude, color 0x04a78b97678362758ba64345682645b06394759112351031280, color 0x9824a649808a663470589a237430865a7136256151259023140, exclude, color 0x08825aa3b9132476548197498b67958059b8749312401716230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05a746296b62374bb5927a318a718376034b15a67912405315420, (packedPaletteRows 10 0x2b40178105a404ca02a441110898425c141a0917014)) [(0x0918a6167a75382425a4890bb7847081384b75a639215960b6120, (packedPaletteRows 14 0x2b200d4809a104d00964403202a89014442a2115104284824210a0a17048)), (0x0a975643b8714728659401b3b3828a467438629a8912315075210, (packedPaletteRows 13 0x18045a8055202a840d41039404c882e210b102684834141e0909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x098561a64343a2757a36869a273860745a89289121405325410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a893487ba4b2719047956254679716a81897a625031203623140, (packedPaletteRows 10 0x2f04154081a0144a022441712038815c0c2e0481014)) [(0x3827942a730156a7640972b958640659a78a93155612351014320, (packedPaletteRows 12 0x3c105e0226a0114808a105d021a4217108684824212e090d012)), (0x273894b8a701586a640b73b9436a076b8476a8155613251014230, (packedPaletteRows 15 0x16800b2005820bc0456010b00535007a103d0226240d11098824c40ae0915014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5349a8765778a920953b6497b5ab4297a1368b970612013243150, (packedPaletteRows 11 0x56402f00955003a4034a01240551026842140c220485012)) [(0x5b3928775b86a940953ab89785aa3b8271438a720612014243150, (packedPaletteRows 12 0xac0225042e8117402394034881a240510848284c1212060d024)), (0x5749685b3aa26730859674876a514b892934826a0612013243150, (packedPaletteRows 9 0xf4807a015ca00e220d104b8480c21220913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x539987b57875b08395227b59a4218b1398ab706412013243150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b5139797a61559ba02638354a06854761a9254ab74132062130, (packedPaletteRows 8 0x8c0406010e9011408b9405c881a4051048)) [(0x48b11348a52b7925960a83697a3068547786ab249a37142026130, (packedPaletteRows 12 0xbd00260203008b4202a0845020e500b220b9080c481a2103102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x094aa6878317665a28b0437824b5a7285176356141356032140, exclude, color 0x908674b53b65a084269637484598172a59b43a8121302132560, exclude, exclude, exclude, exclude, exclude, color 0x2039586848217759482a6695b437195045673b6101628749120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x856924739702a18673840a65a935740857974a526511236024130,
    color 0x48568a99a30a27157069385423467768a391a8625611245023140,
    color 0x2930594a6474a895872a054645656a31938a62516011032182340,
    color 0x7a88a9163542694a409a589246750791613578620531203623140,
    color 0x8463705a95797854a963022a83503985792317686511246023140,
    color 0x396a89a685542165a508374927546701486436720811203423150,
    color 0x70343a69864591a76a475862457801a691579863a821203523140,
    color 0x61a479387a47853807495a52467908516a3981620521203623140,
    color 0x54690725734851603a8492a29658a567113769259821043136740,
    color 0x563892a879273816670245a94a278a01648465730911305435120,
    color 0x5796426652a28319830a19744567084653a857460911203435210,
    color 0x689517a75442a9844a895652467805617a3719620931203623140,
    color 0x0a3762849574658621a79393716584670256a784a911302432510,
    color 0x306751a57482a9a95874639584a2486708a732910612301431250,
    color 0x27749a85486a146023a459534679a5678385a2670511302632140,
    color 0x967380735605a392278a349168a9345678028a76a912152016530,
    color 0x34a748689507a123205376a8657a8075992865745613214024130,
    color 0x644608235787583a50a16492793a936472a984739312152016850,
    color 0x57a932a26446a1294507937835a06754885974169413261017230,
    color 0x306a2457954a7909643a585846795a8678329761a612103813240,
    color 0x143252769a16735038a4694596a06854769a52718a73241015230,
    color 0x63154481739752a42903565698407654821a49679a82132078130,
    color 0x7a403286538a26a46397059745a0675486279a418913281017230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2240 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2240] treecertify1092_2240 (by decide +kernel)

private def treecertify1092_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39476a89514a727645019683a83791504a7b7a655621236021430, (packedPaletteRows 13 0x78808a404d08268051280b9014421020a09042b8095b202d8410c08)) [(0x04279b647b19883a15a9630237682280a7bb86745651534024130, (packedPaletteRows 14 0x12a00740889104c482a221310898820c301a1095050b821440c2a0246c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03634875348a94a76a903a56937904582749556121251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096525431b785b731539680a3489667098484697a9212410712b0, (packedPaletteRows 10 0x26840b202b89034210e0917030681233202d8214c08)) [(0x0763a2839b67298b1537840a54198280149b4a964921546061270, (packedPaletteRows 15 0x3d401e900f4207a045d00a2500321039012c422a2097042b80953202d8214c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x016924375b79859540186a4b8668b2492965b59721041861270, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0734823576847b958a10454679a6098b83976b9921251061250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5783ab14247432966b0a25878a67b07468195ba3b621305135420, (packedPaletteRows 15 0x6012aa00f402491034842a2411108a8820c301a0a0504898213404818212c08)) [(0x9a5846146a72437970b425365b7a4075681386bab621203135940, (packedPaletteRows 12 0x9e004e10270095480aa1044841e22030c068243c048d8400c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x04657b9a472756819053a649536b73961ba976b321204143250, exclude, exclude, exclude, color 0x035869b374295746b7105a34564a71b979b54a5161023431260, color 0x5868a14a9723976039524346710746814598696721305135820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a68b739528664795456b9102b499704b85824a3921571021760, (packedPaletteRows 8 0xad0025042a501522049083448222117048)) [(0x0548947469275b375865327109a561603248b69a392183b021870, (packedPaletteRows 13 0x178209a802d009e500922049015c481a2213108988254120a084d030)), (0x0596a9748a4738342615a83927b4a2871a0637943921653021650, (packedPaletteRows 9 0x18405a402d08068213220190844482e2117048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba48475a1498679b5269b5a321b7187940958a75631235021430, (packedPaletteRows 18 0x2b40018408a803d201a84174027940148426404d1208888444212180904228183409060285012)) [(0x0482a91437796b361536780297ab22809746b45a5651135024130, (packedPaletteRows 10 0x2f04095004a044488224055120a8823c10ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5746138bb8a9182508367b84b7336b5796592a7921102326180, (packedPaletteRows 11 0x5e10030089500aa042c881a4049120488824412e0847024)) [(0x04b8a723b66799233507481b5468386b75a189b67912201518230, (packedPaletteRows 12 0xbd0006012aa0094803a0825008e421312058842c12260613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x028463456974a95b70286a487b8791b419b4ab9612012582160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38489671106259a70475ba93b945aa70b16637b85621523034120, (packedPaletteRows 11 0x1e102f01158048a80450822810928049014c411e1805030)) [(0x0964a681387153b947a95b0223b89790463b4a565621125034120, (packedPaletteRows 10 0x26804d280a89024442a210f104884844210e084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x41987a70793895b08513765392930b4a7b38956221541031420, color 0x4688a163055b62345097aa9376075816753a856921924034120, exclude, exclude, exclude, color 0x4380874a38295740269786537b97b6358796356121451031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x392a4587a176919876206945a35a37856a7476286801132025130,
    color 0x7036561679524a8514304758924984a72969843a8921103237150,
    color 0x483a5212942086879471659a79a833a9758958a35601471031420,
    color 0x3209a6418667259706745a8279345847539541a3a812102534160,
    color 0x84270976841a2357825039618a93647648a17564a921035154230,
    color 0x013969946887a482755a71033a7857205a8a85295621431021430,
    color 0x87474695310a631530a58429629a8190a862869756a1534024130,
    color 0x483a795aa099278527450683692850847693597a5611123034120,
    color 0x39704884a1a59267919736028a5a6726197855640812034264130,
    color 0x07a846149685a7924a23159768a879278606879a5631431021430,
    color 0x07a54694362873924a325a067a895620579859675611431021430,
    color 0x02184a648929a325854673093a587a705629675a5671134024130,
    color 0x5928a3363477243606a974589a6586085a147a628711204521390,
    color 0x0889973a158a3216345276a96a98272a1802a6985641634024130,
    color 0x391545a34727878a26648a0593927857652829675601134024130,
    color 0x8596497462085a3456302a5941a862703966719859121740127a0,
    color 0x12840449512a7683758a760297a68708a19a76945631632024130,
    color 0x8508766327978a6420951a6754791368154a34584912032152370,
    color 0x9778468451a138a5a2460387352766987252a5795601134024130,
    color 0x34a5797208923a76906485316714549068a859675612213034210,
    color 0x82971348795a5618203569a737946085694659285641132024130,
    color 0x329a135609885716702a346927683680a25a97285641154024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2306 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2306] treecertify1092_2306 (by decide +kernel)

private def treecertify1092_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x5846791639275b2571037a649839a56476596a82a810132024130 (packedPaletteRows 16 0xbc1045402290174208a045c882e240f108788104142e0617024b64013082d8208c08) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x729041a38547a854120a48665a834675962a786310162752130, exclude, color 0x729839b6a3a414b3a2a73b9a38b947655427865010162712430, exclude, color 0x3296457a4971a39025a86749a6751a698126356470312032140, color 0x387476193ab79a38626a9380bb5483841756459120216024130, exclude, color 0x287a96b48369943b7793281137ba47658b276b9010142612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12797548a5649a246b0b61a8b56878b75391ba875630321031240, (packedPaletteRows 14 0x2b04178082a40150092501322068602424020a17048682154091d9012c02)) [(0x1783a19b474062795406815363a78b287825967a5645321031240, (packedPaletteRows 16 0x9c400e008a8407202a8900444261813090984224122e048101486404b08298104c02)), (0x184b92795367838b9507b45a45a79a27923958b15620348012340, (packedPaletteRows 14 0x780038401c100e0222820f280389034302a108105068243410918414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6b4123b567935615720a8479284547984395b69812036472310, (packedPaletteRows 13 0x15c00aa8055082a8111402b90844809a180309018281c09199012c08)) [(0x32776b145905686a49a2738bb2497ab9698361255610143023140, (packedPaletteRows 16 0xbc04150826804f280790144481a211508408285c1226084903088123b2025820ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7b28619460575a949358743576638a9875a36a6210142082140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2881b469b5a835695a734a4286957b63a759875010143632140, exclude, color 0xb79ab463857382158730a89a56475656873b96a120213029410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb1458735936498b6053794a27295b675127b9158a810243021640, (packedPaletteRows 10 0x2f0203408290144422618010507824530811810cc02)) [(0x624b13a9582758a20a63987443576936532765ab8b10142063140, (packedPaletteRows 12 0x7c1055200a820f22018900c4096181508408283c0929820ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x53b66944a27625a417308b38468a4912a45b6a92105320b1530, exclude, exclude, color 0x0299476871481a52a890765874a896137829556341362032140, exclude, color 0x360a4b85892793841762a0b8ba7297a8475637a120314b34920, exclude, exclude, color 0x2993457a6b47507562a93456878164612b75878130312062190, exclude, color 0x640a389557ba97269a40343576376515a637bb8210142762140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47275b1a46825b3a89065382b7958a7685a35764a910314034120, (packedPaletteRows 10 0x2308178207a404d020a440308408284c1222084d024)) [(0x40b96b25a852b9b2481082a7367a628865936574a813401341520, (packedPaletteRows 9 0x98089a103d022e421720298900c441e2103090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08627364586a173580ab26434567945775a13a7121302452160, exclude, color 0x84923629a54815a287893267a649a1953756496010713573120, exclude, exclude, color 0x260569ba873927b1a6492b894b637860457638b013421341720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68b95325977aba3b2410a5836946501679b2a13437124036a1250, (packedPaletteRows 13 0xd8806c012d402290114208a010c8416241310228603c121e0855024)) [(0xb8597aa42103527548350a978645668a11268b749a10423761250, (packedPaletteRows 14 0x2f4017880bc205e082f0207410388824420620550c038481c0c0a0487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38946428a1b547968a0697a447b19a6b812978635610723031240, (packedPaletteRows 11 0x1e100f04054808a044ca01e240d108b8601421020a17042)) [(0x82b3963a45108647134207a5728a50289a9582765615346012340, (packedPaletteRows 12 0xbd003e0226a015402b9405c882e421520298903c42060903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x48376612902378b234769a5479986b2916b4856130781041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b3399732784456a47b13264830a7841b759289102501a12530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46a753239675b3560b23a794b957315769274b658610412042130, (packedPaletteRows 9 0x15a004c0435022a501522099014c40861081050)) [(0x2b74621378876365068592a4ab67445715a438b79810312042360, (packedPaletteRows 11 0x1600aea017480ba085502168047120a884041422090b042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x42788137660a356792834a9b47897bb63478a9a0124130b2610, exclude, exclude, color 0x265a087497a63656b2a349ba641275435a7b950014913732160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29481b368b57a83650a79412a578607566932578b713201529340, (packedPaletteRows 11 0x26800b010d8029a043500924403120a8840c408e1815048)) [(0x268373359a65982b10a98473a879407654596182b714201421630, (packedPaletteRows 8 0x2c043540168411280589054421e20470c0)), (0xa82543360659b68a630a9472b4968574112a9b487810213423560, (packedPaletteRows 7 0x56102704158088a805d022e090b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5b033547662b9a32749114a9227489b6243579015013425610, exclude, color 0x84578379355ab69029b54a8b96a816734a6b7ab210214024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x738069a9212174562890183547456869a53497866a12053743210,
    color 0x376a4219459024792a8396455a187286782a75316501563031240,
    color 0x870375a1492986840298476564375467a95216435a13102623180,
    color 0x2369725187a8683961074892359a73449764567a6510152042130,
    color 0x028a8461a89247569a47095249568a78617359685633172023140,
    color 0x0689a2769845127653064279345769458871352a2a11302438160,
    color 0x027978565a49213563074a983456789454695312a811302426170,
    color 0x57386a4927a25269580142986793628861a465737a10314034520,
    color 0x9a0543a629718689a7835167044562519327485a5710423813260,
    color 0x0a4985159797472851480a2968475a86721739865633162023140,
    color 0x266379a5280864565104a79349a579478378a4528a10312732610,
    color 0x7583494606591627620a5384a836737892a893475910214723160,
    color 0x0183279576a147a54a87063959278a18598a46526532416042130,
    color 0x5864433798834a5296096752a1267857548457639a10123017420,
    color 0x9346a879622485871660a973544560a9835284718a12103513260,
    color 0x47946a259a8177a358185649a8246386713867925602531012340,
    color 0x2a87053894495456607a12839438751747582469a612036172530,
    color 0x28a1761a74832a51035846a95638765478749a529540132026130,
    color 0x657847458263921620a68397a6957075497841a55a13102324160,
    color 0x31496489a719371609457a3878a24175285271965620683032140,
    color 0x136a376875a829a1083579642a789917aa9173825640246023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2308 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2308] treecertify1092_2308 (by decide +kernel)

private def treecertify1092_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x465a73b6845713b7542807934a8ab1057869b6310321203126540, (packedPaletteRows 14 0x13800d4089a0154a01e204b0c0b8485c2122090b04228180c09159012c20)) [(0x6735b8a96b2b51ab693507689245608a25b8953a9012103238160, (packedPaletteRows 16 0x7e003d401e900f4204a043d00aa5003120b8815430120905042381823200d8408c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x758ab863449565479408921198205786978b50b312103213740, exclude, color 0x3805649366717615a894752254947a80a798305121203423610, color 0x49732a5646a79ba01465397ba52049585374a7b126103513260, exclude, exclude, exclude, color 0x40753198a3a2a372179635495465a4908697a06212103478120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09324b6571a848249616597a7a9b97a3037169525641235021340, (packedPaletteRows 12 0xc205e01228411220889034301a109504288184409060286c80)) [(0x083b97354718967185a5610b29749083772694585641235024310, (packedPaletteRows 17 0x11500aa0845022e500d220b9014c48262215090a828540c1a0495014a8095320298406c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x25b0958418466974576829a927a74b813765446101026871520, exclude, exclude, exclude, color 0xa943a372567183987543263898756a524689107104012524930, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb0a42713276585863865a927a577486108736ba19021b03153420, (packedPaletteRows 12 0xbc4036102f020928049011c4406180d04858125320198212c02)) [(0x67a5b6239619b8b4380495a645604819ba53b2419b212031a3260, (packedPaletteRows 11 0x3f0003008f5007a403d081e82094087a0154808e2200c10)), (0xa0542613267b48b73875a926b8667b81056374819021a03153420, (packedPaletteRows 8 0xac405600a2240711018603c12160852c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x709b15622644a39890734a825638369753845796a412104835120, (packedPaletteRows 11 0x3e102e4417210b9010c48262203102884253082d8216c02)) [(0x5038154269a286a7378b4629a987b693096438bab012104734120, (packedPaletteRows 14 0x17080b8205c082e0117005540829104c8086240310278421c141a0908c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092853b427a6513759458073968a73749b269b8a7912016462150, (packedPaletteRows 13 0x17880ac202d402e9013408b9401480aa18170904828240c060489012)) [(0x05867b647318a934a63521a948ba7273810a24374912654012650, (packedPaletteRows 11 0x61016900b4203a082d0226441120278901421060913024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07586a489173439615302679a83691a423549698120a7472180, exclude, exclude, color 0x038874357b791489b590813ab8763254934ab59212051412780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a86ab69579a14693865127456539784952173a0701102425360, (packedPaletteRows 13 0x15a00bc4016080e9017280a91044442e1811090b8424414120911012)) [(0x2ba98a16939347481665b879456589734357b4820701102425360, (packedPaletteRows 18 0x2b40058402c105d202e84174083a0154a01e440d210a9013c4816208710218482c21260913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3691ab808224ab6720638b578b1495a53174956412653031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07571864322893879524610aa9746089383a9417b912531054820, (packedPaletteRows 7 0x35201a500b22059014c441a1815048)) [(0x06a653834718249825a36907b9a9706347485a913912541016820, (packedPaletteRows 14 0x2b40054106a043500a2501522029082c4826208f10288425c121e0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09673245863b91587b934ab9273560849357249612418082610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x462957ba87938a4b903846b579a15829aa3879620612013532140, (packedPaletteRows 11 0x26102b004d5006a1035022e500b10288605c21220903024)) [(0x0784a4422981593837ab5602b67980ab463ba9585612315034120, (packedPaletteRows 11 0x3d401e840f402690154481a2053084b8243410860493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x46794982a585a26654297a8b305418189576a57012716034120, exclude, exclude, color 0xab704288347436507856968a157682582a67396412013532140, color 0x4b9149220a5a8832a0b69a6b079615385169456612354034120, exclude, exclude, exclude, color 0x41607abb7453846b047598b6258671791a53660321023531240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x23a608852aa417369a69875145697538a19754825801032192360,
    color 0x503346a129274846409857a27868975366a51483961210a735120,
    color 0x03a28594857862978a13476a05465a50168712395661243031240,
    color 0x02a795634884a3895758492a465a98160721a3965611362021340,
    color 0x82474935840a13a590168a27769a906846239a855611532024310,
    color 0x428774a510932915951308a68a7038274a9346575661625034210,
    color 0x6750987a2423831987084a596245789416747653a512013634120,
    color 0x3456078791296415789a3012765a8642575693a86012043253410,
    color 0x98543465788392637821947a4567a5396a7936251001102625340,
    color 0x2a4535a9786714670891265398370835a53276848611402342710,
    color 0x9780a84662571a950527934649838674a2a534785613012423190,
    color 0x35a86a2319894a67264987a546557691082953617001342152340,
    color 0x95063674155732378580a3124943a6879a587426a912091281730,
    color 0x72973a8a16285645391948570a46a7986a3916725601342021340,
    color 0x37642816a7a84536a928695445695438a8245a717a01032152360,
    color 0x4528386425973a9570941a23a7486417553679180912063178620,
    color 0x362784a2164659a75871093445619678a93842767401253031250,
    color 0x9485782a09837a694057a938a6768075223791565612143032140,
    color 0x123473a8a91879362067958195708795a65798245641352024310,
    color 0x8269137a08975863a027865496a2908a13751a695641345021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2312 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2312] treecertify1092_2312 (by decide +kernel)

private def treecertify1092_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa7b9b2328553a479b3253741153ab0874568a5796410182012830, (packedPaletteRows 13 0x15820ac0225081e8113280491024482e20971022809332019840cc08)) [(0x02b496a736851748516a78033875a1a0b65b58645612432042130, (packedPaletteRows 15 0x1e0226a0054802a0154a01e241310898824c40ae084f024b8091b20258412c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x418893a48016b56a3a2592957872658b9ba7856630341012340, exclude, exclude, exclude, exclude, color 0x3859462788747a6934951149830675484a297ab210162012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7098b4a6242599636875344356730987b14758b95b12102378160 (packedPaletteRows 17 0x15880ba80552002821528069085c482e2103102a86054240e108d05048241410a58114c02) [exclude, exclude, color 0x5ab95244738b4169ba3643ab0639a7734ab9538120215075210, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x360b45624278489ab6391819a69a27509a3580b125103513260, exclude, exclude, color 0x28095a5247318b45697a2694a83619a84765347110025a86120, color 0x5709a41ba823a9725b7414567a35493b2547ab9130012425310, exclude, color 0x9303554ba2b868a71944197a784952a52b873ba120013823510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097b183275aa4b6986a5b74357668495026a85395912102462170, (packedPaletteRows 17 0x1c00ac101d2026811720218900c409e180709038424414120911030a8125b080d8114c02)) [(0x609ab4923871479a78b4a643576803ab927681935a12102362140, (packedPaletteRows 15 0x36012ea00141079085480ae2111104b8811c3022108904888123c05158116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7089351864a92346798a974164a870236487540121203563210, color 0x375426b28a7986aa58472864b3b18536476530512001a374120, exclude, exclude, color 0x324a79858a4762984b381a97094751765324a6a150312032580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x784815a623059546732761899238669758335674ba10421041520, (packedPaletteRows 11 0x3e201f01114809a0454a02621150c0a84854210e0845030)) [(0x5b0817429664897214a53b782968b7b3169376548610025453120, (packedPaletteRows 13 0xb820ba805d082a8213220a9084c482a12090846828540c2a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6a72674b545283124b36a853a5815876915640b120034817230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92baab32760785b439197a464656479a873a45628610312042310, (packedPaletteRows 14 0x2740138405c104e008aa00b420b9402c882e4217202a8840c2406060b024)) [(0x5b061834a7728a76128251944566a45b793587462b10032465310, (packedPaletteRows 13 0x13802ba801d202e8213402a9104c80aa241310238423c12220611014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a74821a48953365293674436ab0945715279648b810812092530, (packedPaletteRows 11 0x3e801b080d804aa082d009e500b202389044420a1213048)) [(0x75b89a62348b935629357449b5a054a71a4762581a10612072630, (packedPaletteRows 15 0x3e801b100f8082a0825022e5017220b90854808e241310498814430120915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa9bb94889b3577025a427a4505376843ba579501214017a1320, color 0x3276238157ab7865b437ba68068457b8762915a910231016230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b06a63529742a736934b8538948a46919478ba21810012426730, (packedPaletteRows 11 0x2e021f00974205a044c809621111043860442116090d012)) [(0xa4578a3606523846673429796b81497ab9b2874ab510312027160, (packedPaletteRows 13 0x15a00ac2016082b01095004a044d0096440b21059014441260843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa2495b171554330b96a96174604a97538769404172302632510, exclude, exclude, exclude, color 0x64579a3534ba55894679256b174682b924a730b210013732150, exclude, exclude, color 0x839ba6707324b6342a742756a37b56713a6b556150421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4015643589896754268179629749a54607832654a013203723510,
    color 0x4a9a03716993a28531328509874965078642847a6516152024130,
    color 0x14873153299582a648a749829570674587458961a960321061320,
    color 0x7a06518173235526035984345769a863749873166812402947150,
    color 0x076551a897223a768096543457668391a41268a3a912402348150,
    color 0x2901a348698417528437a2565a86367831937564961002457a120,
    color 0x2708a9358963791345427a864657a368986a32455910012642310,
    color 0x36240a574a8927a23886059854a405867a1873546512361014320,
    color 0x2a7645847398a3576982345789601a967396427aa510412062180,
    color 0x458734366957a2352654795197408974192746a8a610312028350,
    color 0x9578432614782795285a915a498068547319a754a760321016320,
    color 0x5874473625a39276839a1865629850567a4465738a10123014720,
    color 0x4894a6792301a8a76413784967a58762a251a8765630921013240,
    color 0x9609422374748683578579144565781963a86192a510032162340,
    color 0x87063228a49434566175a35a6874396787258469a910012372410,
    color 0x31a8251287963724965341549860674588a491574970231068230,
    color 0x29057a46365a28454783218713958973a63578a99a10012327510,
    color 0x713497a58344593663817aa867504867519875625620291021430,
    color 0x3889932a0a87934525714642865a4378965a91385610621041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2320 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2320] treecertify1092_2320 (by decide +kernel)

private def treecertify1092_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x036a24135668ab83852439b694a6547a2507953a5921198082160, (packedPaletteRows 14 0x308174203a043d0086501522028843c4092108f04248123c04ad9014c08)) [(0x0a6b832359571945659478a3748591894a0374614921206168250, (packedPaletteRows 14 0x38015500aa4055022a8057280b9105c8422204704268185b202d8216c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x06a6893b82843275946188493b17b240b497349721306176280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x290b68153748957972981684b76394680a7653240631502423510, (packedPaletteRows 15 0x56008690134089a010ca02e4415202a88124301e0a15042780a5404a99014c08)) [(0x5407a7386594782463b417b394629316017b35290621508123540, (packedPaletteRows 14 0x2f01155008a1034442a2115104a8814c302e091103068094320298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x30943679a1457487165a5768598460286457306821203523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x568ba51424792630a9258b839b60786414ab39167621305135420, (packedPaletteRows 12 0x5c013540124055108a88224408a090703098120304258110c02)) [(0x3b0a86144575a46789b53226578084671943b21a7921203136450, (packedPaletteRows 12 0xbe005d202e84174089a012c881a4211102982104051a0240c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x58a9514247367062589832760786414698a1369721305135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0798455396a62b45652a087934a8517946387a942912012378150, (packedPaletteRows 14 0x340158407a1035041e811722068881c422a180308438245c0c06048d012)) [(0x03264793ab1865b3856a3701745b36705a9a769bb912251017280, (packedPaletteRows 13 0x95009a4045040a50112102901244412208910288485410a2060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05a77a134228686345362a0b93ab6074834b16576921145057120, (packedPaletteRows 11 0x56802f008f5005a1044882a404f108b8825c21260907042)) [(0x0587b943b538278325193a64a699658b0643b8171921741075820, (packedPaletteRows 11 0x61012900b402290834808a221510848421c120a0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x05891464273272b70438aab98a75b1718ba59b7135032421530, exclude, color 0x275388496471b29087396968694b8a586392406131502423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2154b63587b986753742bb735a309746927634a0691102423150, (packedPaletteRows 11 0x56802b10158042a100ca006404910868602c14160611024)) [(0x481557635779a926b3a827a89653a498627a89640601102423150, (packedPaletteRows 18 0x1310098404c041600a2a00d48019404c882e420320258881c412e121705078244c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073a548464598616097a8523587a8694247681a3b912301231450, (packedPaletteRows 7 0x6011e8407220a88234300a0915024)) [(0x90b584644ab57620876a53386b71475a9a7532617621302132480, (packedPaletteRows 11 0x4e802708078089c015500ae4417210a9015440861089042)), (0x0863542b49837a18097a65ab5827a698294681a3b612301231450, (packedPaletteRows 9 0x1804aa044d009a500d220a8844c4092180f084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x045827496983157960aa8675976548297658456132231041230, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x08a2361495798a58437a960295486280a6573a285661143023140,
    color 0x379865843615a584023567a76822a719842a79810691403123450,
    color 0x3a790864975a158036a29446298752861126a3759821043153740,
    color 0x42878994056a56706a382493a576a038532756895611142023140,
    color 0x3a6296153a784897507986a4a784249a762417630621103423150,
    color 0x3947655476958a68108539a78977a819282397160621403123450,
    color 0x39826a9536a47547048a62482912a716917695230671503123540,
    color 0x6523478967a15507865394583a470346a34986719a12201413250,
    color 0x23a982515a6784940372866895430679a17689350641102532140,
    color 0x4a87185939464a067342a5a397670563852316799521102632140,
    color 0x4786086495a92357503a91647a635285367a96729512041271840,
    color 0x80986a5367759256123598a7a9751718037924860641203123450,
    color 0x9526a653280864a730458721859870459643195a7912143013620,
    color 0x30925463a42a7a977a39861768479612085267910641503123540,
    color 0xa32a35489576489426038785679728695198765a5601143023140,
    color 0x84254596985569760812a3a328707648939147656012301731420,
    color 0x288773a1a5496a309648755749269a582123958a0641103523140,
    color 0x12a637987469856039845248759894167231698a0651203423150]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2336 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2336] treecertify1092_2336 (by decide +kernel)

private def treecertify1092_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26803797b3a154a16270ab6485397195673b3861564524a013240, (packedPaletteRows 11 0x162026901128089103c8402209710298604c242a084f012)) [(0x675b931564289a3961340b6a584560a485984ab29021103a24160, (packedPaletteRows 13 0x179007a803d201e840f4107a015c482e211710488811c240e0a07012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3789054735a5b126780b4a23694b8b468572b7655681132024130, (packedPaletteRows 16 0xac201e022f00935007a04150092500312098884c41262041050a8245410ae0481014)) [(0x9a60a534b52b8126784a6703b347a704a5b82b755681132024130, (packedPaletteRows 14 0x2720138809c204e0827010f8043a4055082a804d28049080c480a0a09012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0345687349685a5925970843b457397314a1749b8912218027150, (packedPaletteRows 13 0x1840bc0406012e8107402a91054482e210d0c0682834121a0845030)) [(0x04b268937568aa8935a6081b8465357a639153b77912271015280, (packedPaletteRows 12 0xc20060112a0094803a082500a650152203908144826180d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089163b348a7398b256b873aa459b3745106ba195912256026180, (packedPaletteRows 13 0x19000c2056021e841140899403c881e24090c0b8422414120845030)) [(0x09b1652458a43b52750a3b49847a93749a6a48716912201371250, (packedPaletteRows 9 0x18049a80450226804f21058601c2116090f030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07154a5389638b969234784ba597b4a02a3b849521102372150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2936a73503178291857a0423ba8361089ab4a5895641572024130, (packedPaletteRows 12 0xbc044d0222420d12068885c421a208d102a86044242e090f024)) [(0x2ab3983705167139732506b849853106459867245641782024130, (packedPaletteRows 10 0xb0413480aa1055042a8115402994034880620930c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x873479152790632a51a50438296a7045867a46595661123034120,
    color 0x489287a7360153a5305894679a1677609815648a6512234014230,
    color 0x9a651287075749383245096a4386a20765885937651a149032140,
    color 0x05567224364873169893a80517a97457698425648a12031412630,
    color 0xa67107934508a25a69628a4753456498670526798731132024130,
    color 0x28635a149aa368925107932a7a369074865967585641182024130,
    color 0x69927a5276359375805a31644826a7a9362a81790114401342750,
    color 0x70a593374853569a217364988a9739486706517a0612201421530,
    color 0x4780935aa971267825a678037a96308965468a295631152024130,
    color 0x71a83519a34766849795364802246a8971a396575602215023140,
    color 0x6092435984471869570a571384456758a193a956a812203163240,
    color 0x498356a2871766471a5a2489981752a05817a8965603346012340,
    color 0x659362a387085a87204a891684759470295519a77912341012380,
    color 0x38783415946a9261625a9387476a39478502a6945601152024130,
    color 0x95736174078632948043792554a8928037aa89414912651021650,
    color 0x4569291884a718943267549a98a67178650a27685603312032140,
    color 0x70a8497565198a61206853a4a4978816a59153975632243023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2562 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2562] treecertify1092_2562 (by decide +kernel)

private def treecertify1092_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x2b80859b6557373246173249a5479649758374654910021318620 (packedPaletteRows 13 0x58086c025d40269017420ba085502225011202a8840c142a0903030) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0xa906a642353b26324b1a887b51451ab33746578110029594620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6950a3832914a78a19361495456a27548294685ab510023863210, (packedPaletteRows 8 0x6c1036011e840f22048840c301e0607012)) [(0x19830ab54a7b347315657209ab80427682ab78515623145012430, (packedPaletteRows 14 0x26a0134806a084d00a25011220290134440e210d090b84234141e090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x64b7299b24843375a6375457b8913a56929a846b0510012362170 (packedPaletteRows 12 0x8c2036021ea00940899405c88221815090184244142a0605012) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x457346b5a8743752063b4b671a08916aa3827a0121302621840, exclude, color 0x5416597267913747865a3725280563846b93160012481932470, color 0x95273637a8374806725a5796038a69689b13ab0121502851370, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9b5789378a54752663a47926749145682a2843650510013623170 (packedPaletteRows 12 0x9c024e00aea009420ba0815022a8055202886044140a0903024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x84057377956545364a9928a61486726794328a3210013628150, color 0x3806a4751a6b453246764b58a28659952a7387b210013532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0192678a389b1a67a95263856a779815042586a75634412042130, (packedPaletteRows 13 0x1840bc105d0806805322099015c480e180d08438245c0c2e0495014)) [(0x08a695b8784b15792657b442376193680371b85a5643215023140, (packedPaletteRows 15 0x6102f04134808a08450226501522068903440a618130901842140c2e0485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x02841376a3934798a072833456789a56462745a95a15102692130,
    color 0x264097355a6978a3316482469a3a81769712689a8510042321740,
    color 0x82905a5198a923a8266327892658474961a374654710013635120,
    color 0x385427619279a2a386a4985145686049797548360510213634210,
    color 0x14908339a87044a96765815689387a650a2514676523152012430,
    color 0x54608782593a7375962a54479a671946326a8347a910012362150,
    color 0x26a043378565928667849378a9331a572478352a9a10014524160,
    color 0x01993786a81437a6165948859167a829064a83975622374042310,
    color 0x6830428a15729437289532a62597857931837564a910016465120,
    color 0x928687a347456376a41a290571598a59729315765604136012340,
    color 0x8740439825357265875613894566294177396814a910023164250,
    color 0x52a64026a47854758197a39378605786437852464a10312632510,
    color 0x75a84238462291834379a6639a712057897826155601654014230,
    color 0x62508547a9585a4329634746793347698738642597100123261a0,
    color 0x2764a863157938567589024295884951639187645601327014320,
    color 0x9a38784367949385052a37357988075a914956a85621142012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2576 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2576]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2576] treecertify1092_2576 (by decide +kernel)

private def treecertify1092_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x0ab563436787514775280a693479a2841539382b6912016523170 (packedPaletteRows 10 0x2aa01542049404c8096210b10248602424220913042) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x57867435b37a28a60a857b34b6a84261ba31409121023614250, color 0x08345692a7a39a686a501a59711208592598756413624014230, exclude, color 0x6047a5658796b21b80a97ab7948964a53756470124012982610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x305173657bba3968708a649b4568b4a722457983a821103425160, (packedPaletteRows 11 0x362026840d28059081480862051084782824120a0853024)) [(0x675ab3235619a86738016b7445607941ab58a2499012203b13260, (packedPaletteRows 10 0x2b20155007a403d0096421112048840c10a20487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x68173b3762b8a68ab6492456704ab834829a798021103423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x78a14335699272565b9a47437560a74966927ab3b601102423150 (packedPaletteRows 13 0x115008a40450822811140239402c841a404310238422c14260905030) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0672693a487134a5731498948a187359053487a6b912256086210, (packedPaletteRows 9 0x19000c2056042a820b40228811c302a0615014)) [(0x05496a69b8278315430a793478aa72b48239ab468912316076210, (packedPaletteRows 13 0x18400c022d4016840b4082a0124a0262113104b8285c12060615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x069b415a3978b1a72b630972a362806751576a245643154024130 (packedPaletteRows 12 0xac08350826500320288903c422e2097102a828440c0a0495014) [reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x2546789854a569160a2b836b8a0895b447563b9103321431520, color 0x2a7395706849b9370861546557926b682537485101423643210, color 0x69819363587894765b3437560734585248179a8201142572160, exclude, color 0x364477965762190835a9745806758485b4937b8102213524610, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x74254819306951067498522a37883047a1965a7365a8126034120,
    color 0x57690886253474372150698aa963278a193375640a12014945720,
    color 0x076764538945796a3a940618456829a5729a7385a811023513240,
    color 0x287143357956a65895782343657a0947697236848a01102429150,
    color 0x6390974197a455305a869485a6757486228453677a12013623190,
    color 0x0695a347a767542876135935a78438560819564a6912201821470,
    color 0x0a3279585719642506834a4375686a479642a387a811302462150,
    color 0x7808914398a47365672a019495a782a4678376255012031421390,
    color 0x3861358479925729a9470368456877652279a6855601143023140,
    color 0x08a243379449a67996a718544567581a08a697135012203163240,
    color 0x658394728a17597521648a21a79a409874a178655603325014320,
    color 0x248123568929a7679503a843657389754795a842a501162043160,
    color 0x3670527a9828492085736aa496547a56963591745912148083120,
    color 0x32a4746128a8956078395297a63057864495786a5613192024130,
    color 0x8403796305238913a58497a8973672a509472a865621164014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2592 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2592] treecertify1092_2592 (by decide +kernel)

private def treecertify1092_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0b7a631748b83a653589267b642ba274a109b73a5912518082160, (packedPaletteRows 12 0xc8006101a810f22039084c4092180709048283412120847014)) [(0x0b83691aa76436b5657429b8942a3284310758935912517072160, (packedPaletteRows 9 0x19000c201d402e9009420ba0434842a0a15042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0356129186a37895923a67468597a510b639769821302572180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x675ab39a254b9471309267b8456078b241a847958421103b2a160, (packedPaletteRows 12 0x6c101e04164415110488454410e1213084382814108e0607012)) [(0x6957468718a238710531a476456a086493a56248b712203435210, (packedPaletteRows 11 0x4d402690134200a084d009e210f10478810c300e0855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x89716a68374253b7063a5443756a045685b64827b421102528130 (packedPaletteRows 11 0x46022b00935009a404d0812811340218900c408e1815024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08b96a7b289497657a014314537574ab9a325b683912318085210 (packedPaletteRows 15 0x6100300958029a80350412440d21098842c4126204d090584254109a060d014) [reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x9426375a73375ba02169464792038967b376880121405641320, color 0x8424b547a6375097362b4b79978b61659b12aa0121502691540, exclude, color 0x4813ba959a8205ba98368493075864b58942656321162024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25716a067b465837b0248a43765a53b7689267359801142352140, (packedPaletteRows 11 0x5e082b00894088a015c88224043120a8820c408e1207030)) [(0x79a0b33481ba35235b86078ab3760758448671ba5621162042130, (packedPaletteRows 10 0x2690134209a08450212804920228485c211a0485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x57326886a29432610a92458768a9790a786475637911305435120,
    color 0x8656473549723a610293a417a3690564875328a6a711207428510,
    color 0x27a6433549676145a594829847a5017861392a578501203623140,
    color 0x0863a77959347541a026739726425946883654a9a612013482510,
    color 0x63970445687946092a843524658a8951731852765a12013732140,
    color 0x283a7257864597850a964343756096487a6978129011302432150,
    color 0x8a646735756a3652270a84915823a90578347a350912104314620,
    color 0x67519345846769289208731a2815a67543a87495a501203423610,
    color 0x0862433a971497a88097154645676981aa5697835a12203163240,
    color 0x09787397584652a1864a97436573068451458923a621102423170,
    color 0x8650579427597360a92318a428338975473186954912041316720,
    color 0x299327a36156385687024943567689743874613a7a01152042150,
    color 0x6a7223326158a75843a70643567874a39a4763829601152084150,
    color 0x2a82978924a95102583a767489a607584176a5495631163043120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2688 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 2688] treecertify1092_2688 (by decide +kernel)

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
    color 0x5a0736893648567a5812830a79a4996a745375640421021913620,
    color 0x4a263416242837536971295a896a4901a46375645a01705971320,
    color 0xa87109638446981672603a895978a94a175365740521023a73120,
    color 0x9268038a4a7637825180793aa749875a496375640412013965210,
    color 0x96a38273704358741860a9522456857869445763a601321451720,
    color 0x2a694665984275389787021a361972884a9375647801503431520,
    color 0x367256437956874538809275a1a9798a263a13940912105812670,
    color 0x4738a216726985294768192328a94975a8436475a401301531720,
    color 0x489a03637424587257a061397598a967258365740a12013596210,
    color 0x93416a79451832972a580641a2695574a6946573650132103a720,
    color 0x5862547567373691408732953496a98764aa19460912102382150,
    color 0x519885364699425a28931706a263863518a376547a01724041520,
    color 0x878453683972a716a425091862a38179a36475639601024314720]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3074 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3074] treecertify1092_3074 (by decide +kernel)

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
    color 0x37a498825901694a8506a753578270a68a8946726516431012430,
    color 0x034716a839965365279831a45974926706a428158512801742630,
    color 0x9a0486377566a725318504a98a926358754a67320712014324610,
    color 0x31696529708287a15a84731945692a750a4973568701423543210,
    color 0x4983586314275a453950971a868760647827a6947912301621350,
    color 0x3837562a744766297aa18649059389387192a8535604125013240,
    color 0x26a438897417a92a86379281a7638067a7451a965601429013420,
    color 0x3569578459083a38608a412973a2706534362a57a912918026510,
    color 0x61943792547319a6a7380695785259a748a275615604126014230,
    color 0x368257574798493a50a934619630643727362958a912815082710,
    color 0x31692758894a367452a089714566a73849485a267801032465310,
    color 0x5179a481839327869647051a4562a469869248737801023634210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3080 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3080] treecertify1092_3080 (by decide +kernel)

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
    color 0x59461726417a8364a8379547a210283743897a528910605352610,
    color 0x582645379a6a96472914354793806853731a69787810201321640,
    color 0x83432967a157238a0a843196a484078651a452766557261014230,
    color 0x7263a94365829542819182766782405687457463a910103473520,
    color 0xa183592974476628a4876305915a8789a73698515604126013240,
    color 0x56478236478a9437969812456450598172985316a710302152340,
    color 0x8546244798a9356329756473694085673362185a9510102312840,
    color 0x26945a32845936a87269a58a921140678a7513945601375014320,
    color 0x78364156a94326a7428365263580837495789a319a10201421760,
    color 0xa349873695228793752a06426576379a819576345601481041320,
    color 0x2093685395a72685a97201879a630879643a56785614124014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3088 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3088] treecertify1092_3088 (by decide +kernel)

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
    color 0x9604753734554a86a90412a5768728635183a9670a21021817340,
    color 0x2489a68397537615a072347a95680395654362896301412542810,
    color 0x6087515397961a1620a58473348a5879a46463a94912042328150,
    color 0x384127584297146569810753732984372265784aa501635062410,
    color 0x80695664784733a42054319797578a596534782aa912012326810,
    color 0x74a5692945176364a23745842a962837998672a1a501501312640,
    color 0x6452645278637513968a7494a388a73607983a42a801512092510,
    color 0x78526987a75365680912344a682093675531478a9012401341720,
    color 0xa4a282696853752695710454869179a68937684a7901312042350,
    color 0xa793278364937512560a749578a83a56946952385801012462310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3104 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3104] treecertify1092_3104 (by decide +kernel)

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
    color 0x2405377859a754a65834925789613768069238a78401412623150,
    color 0x847247369a57548309518436539a460579aa5972a812102312740,
    color 0x634a73469a52845616029387728534735537914a8901201a21460,
    color 0x9466343558784a3570812496584a5769327389a50912102712a40,
    color 0x92586a374765276339148aa3849789546146a7526901201421730,
    color 0x047765355464639071248a859436987532368975a812102312640,
    color 0x26a86a357a29451807342649378530689746395a9701412823510,
    color 0x63554727573894189a6302567a89486578a26745a901312026410,
    color 0x8483372469574a5a9604727349aa9751312a35986701012523140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3200 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3200] treecertify1092_3200 (by decide +kernel)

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
    color 0x706965285833245827914a06a98344359a8547638410127317520,
    color 0x81832163745475a969a57803934a85764a5741925602162042130,
    color 0x2675a839067458177465a2895648394a032984519a10132412360,
    color 0x1798a1633422a387843576437a9680749974218a5602a61041230,
    color 0x6958728447656429107a53369a8046578a3482965a10312732410,
    color 0x415781943296a134290785567a9078546625794a98a3162027130,
    color 0x304a565742398142a583076847986475979215869510132726130,
    color 0x9a61458277819509678a323574610986427a86955643512024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3328 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 3328] treecertify1092_3328 (by decide +kernel)

private def treecertify1092_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x670a9523498492581932684075a8247373814957463a01016367120 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6146 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6146] treecertify1092_6146 (by decide +kernel)

private def treecertify1092_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4371326847a986a78256a5903141598a956729a6758560243013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6148 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6148] treecertify1092_6148 (by decide +kernel)

private def treecertify1092_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9083a7278544923469102869a75456658174267a3515a1302168390 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6152 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6152] treecertify1092_6152 (by decide +kernel)

private def treecertify1092_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa37530462934a598142695a0354897067458295a614871281016230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6160 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6160] treecertify1092_6160 (by decide +kernel)

private def treecertify1092_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x80485a23241769574249a765395638a395606975138071102382140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6176 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6176] treecertify1092_6176 (by decide +kernel)

private def treecertify1092_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x716a246395871289543970a86a738185967198417a5560234014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6208 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6208] treecertify1092_6208 (by decide +kernel)

private def treecertify1092_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6278307454579354a268043915916aa49675879652a0a1012326710 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6272 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6272] treecertify1092_6272 (by decide +kernel)

private def treecertify1092_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x49656315a209a4281523408a983a950684571a89576987132026130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6400 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6400] treecertify1092_6400 (by decide +kernel)

private def treecertify1092_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa98343a74049982a7653708144715620a619726598a561523013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6656 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 6656] treecertify1092_6656 (by decide +kernel)

private def treecertify1092_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x81408193598a3a69153a79402a79530478567654a28652162024130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_7168 : Classical.choose (branch_form_goal 0 3 [524, 832, 1092, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 832, 1092, 7168] treecertify1092_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092 : Classical.choose (branch_form_goal 0 4 [524, 832, 1092]) := by
  apply from_cover_form_goal 0 3 [524, 832, 1092] [1288, 1296, 2066, 2068, 2084, 2096, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2562, 2576, 2592, 2688, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [4, 4, 0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 832, 1092] [1288, 1296, 2066, 2068, 2084, 2096, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2562, 2576, 2592, 2688, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 1288])).mp certify1092_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 1296])).mp certify1092_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2066])).mp certify1092_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2068])).mp certify1092_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2084])).mp certify1092_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2096])).mp certify1092_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2114])).mp certify1092_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2120])).mp certify1092_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2128])).mp certify1092_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2180])).mp certify1092_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2192])).mp certify1092_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2240])).mp certify1092_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2306])).mp certify1092_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2308])).mp certify1092_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2312])).mp certify1092_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2320])).mp certify1092_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2336])).mp certify1092_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2562])).mp certify1092_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2576])).mp certify1092_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2592])).mp certify1092_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 2688])).mp certify1092_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3074])).mp certify1092_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3080])).mp certify1092_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3088])).mp certify1092_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3104])).mp certify1092_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3200])).mp certify1092_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 3328])).mp certify1092_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6146])).mp certify1092_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6148])).mp certify1092_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6152])).mp certify1092_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6160])).mp certify1092_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6176])).mp certify1092_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6208])).mp certify1092_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6272])).mp certify1092_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6400])).mp certify1092_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 6656])).mp certify1092_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 832, 1092, 7168])).mp certify1092_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 832] [1092])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 832, 1092])).mp certify1092 ht
