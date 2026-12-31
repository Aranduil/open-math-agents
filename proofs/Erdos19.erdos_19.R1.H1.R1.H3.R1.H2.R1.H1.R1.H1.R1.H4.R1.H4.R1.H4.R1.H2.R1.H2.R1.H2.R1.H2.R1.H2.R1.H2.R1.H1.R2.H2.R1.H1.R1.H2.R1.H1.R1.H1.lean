import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1060_1090 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 9,
    reject 9,
    reject 9,
    shareMany (0x4a2190ab32894817467368672b949b67a3675b5956031a2012340, (packedPaletteRows 18 0x13800f8204c04552022480114038424414220911044864042a01d4812a20a4903a42152042848)) [(0x14a7b346228b5034966587a8547bb75a8987582b5601361012340, (packedPaletteRows 20 0x1c10152012810730008a01c408a1205084a8285c122a0612c8076044aa00d4812a2094a022481121068c0)), (0x46298097b234a714a68b731a28b4a7b493675ba55603162012340, (packedPaletteRows 16 0x6a044ca026440114088903c1425a00ac80560442c00d5002a4055104a48152042848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87639913aa97065524624067865a740458a4847132152023160, exclude, color 0x3654704221785468398170894768623960ba679121335052140, color 0x94137635538408a47b26a279a6446587637ab65102582021340, color 0x125374aba372b8a368956b8914a68767507b256021361012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b370384623ba4968798a94714892b87939ab56201661012340, exclude, color 0x18732b34920b93556472698719756485b6a9865401351012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x359761769987325401a5408546824a94035876a8b413221027390, (packedPaletteRows 19 0xd4016811522018814c242da016c80b6045ac0195016a40b4a03a422d208e902b4605a21150916844)) [(0x293a917a08643701b54655049ab51326a97833b80416224523610, (packedPaletteRows 19 0x462022901340889403c902a440d10488483c141e090b014768043021d6012a4074843a40a91080844)), (0x038b5439282479147aa957b830195a82709ba6ab5642113013240, (packedPaletteRows 12 0xbd003d0422501522048843440a2109305055402a900d2056844))] [reject 9, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 10, exclude, exclude, exclude, exclude, color 0x793a834819b4b604ba0496a86a74605378516ba122132023140, exclude, exclude, exclude, color 0x87531794164542867971b8523859598307ba36b041226023140, color 0xb9a2385646780973158103534b98504ba9a1765122341024a80, color 0xa3b2924a739465246557964b456960357885b97011231013240, exclude, exclude, exclude, color 0x237b3865a71a82b4655968098b1780a367a6779014234143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    shareMany (0x3278a6495a257b378754a1429849ab60186579835601362012340, (packedPaletteRows 17 0x78806a805c901a2401104a86054242a1089048b8220c0c2d900ec08b5405a882d2116884)) [(0x734459b8329a61753ba97a724661b4903678582a5606112012340, (packedPaletteRows 19 0x3e021f00535002a40249012441311008824c40ae061501486804b202d600aa8055105a412d2052884))] [exclude, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 9, exclude, exclude, color 0x321a98638a75075476899871545657068a65a4b123442021390, exclude, reject 9, reject 9, exclude, exclude, color 0x50a237b637ab56895a298537b512680417b69911032a3827650, color 0x1436063874578165970596297846723908ba189242135053140, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9],
    shareMany (0x2a4651087839093a6731b4863ab93a962b9809745611224024130, (packedPaletteRows 9 0x11280691024241e0616c0855802a90154416920)) [(0x4789330a8864a764929a60291a8565173b9061a55612472021430, (packedPaletteRows 20 0x4c011d401e900712038885c412a0915044b80a5b402d820ac08b5805a900d4416940b4905a442d2116902))] [exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 9, color 0x3485b61485262a0bb46870a548315b940756aa7213213031240, exclude, color 0x7825685939a034a8498b904652a4a5a0982a365116312021340, exclude, reject 9, reject 9, exclude, color 0x80a9148a6452085319403675826537756a957a7311224624130, exclude, color 0x2743036893957a956a4a5b703a89520869b7956111224024130, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareMany (0x2a994031854a4b0798ab57ba84b85423798a01566013221721340, (packedPaletteRows 15 0x5402a810b28099105c42161807084781833020d600ca4065105a500d240c902)) [(0x7109b3a67ba324608a85b085746254943875685156132214213a0, (packedPaletteRows 23 0x3f0027400f8207c043e00ae901330099404c880e24170c04842540c020292d00a5805a9021441494094905242252092902)), (0x4187380746a807ba439a696b582ab58a23760b515613521021340, (packedPaletteRows 18 0x1380098204c045e00a6820540869403c8826221110488814c140a0913014b6045a90254412920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a32846368a79349b55b96a752a1802ba3ba836024116012450, exclude, color 0x3296048984aa575283a5704981a270138915667413a25021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    shareMany (0x21b89345683aa4b95953a7398106ba86207b98545616221021430, (packedPaletteRows 17 0x18047a0834a022440714078881c4202208f09068423c142a088f030b6405b04298108a40)) [(0x267a404395818375b1ab739b8702783b9b0941a45612552024130, (packedPaletteRows 13 0x178046a8035201a820d408a9804ca022480709088221c0c258216a20))] [exclude, exclude, color 0x38972049148b75b7861b6870565793a05869506212331531240, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareSome 0x139862a5628ba4397789303b79519a78bb5864565701421012430 (packedPaletteRows 15 0x15400e9007408a9203c880a2109102686004142a0884c80b6085aa011480ca20) [exclude, exclude, exclude, reject 9, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x9b7a2a768392589b1a5b182793498a57067b286031231013540, reject 9, reject 9, exclude, exclude, color 0x805493a36a16457a26267540842a89378969157102135823140, color 0x09822145aa346bb6544a60257394b7570b27565711336032140, exclude, reject 9, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x265783a4179394a084a5909b7452a8b80b57ab355612312021340, (packedPaletteRows 17 0x178026a800d201a820d40899203c880e281110418424c1226089101476405b042d5010a20)) [(0xa1374875358a07b64b2642b406a846590318768a5612512021340, (packedPaletteRows 17 0x15c00ac104e0122600728079105c482620870c098424c11260292c8096084aa0254812a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x21a8b4993ba346b86748874ab48770a196a9656012312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7a1832934b628974a9579658195b43875012565641236013240, (packedPaletteRows 14 0x2f8011500ba0854c02a50152404910444222205308478183b022d5002a20)) [(0x0743aab441a82b78969b1b96488237a1893079765631226023140, (packedPaletteRows 12 0x7a4045022a2415104a8815c242e028ac8046040aa015480aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 10, color 0x3ba8685183a296a94b045362763a50648794a6b415221021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    shareMany (0x168a29343b760476a4883409b795b7170b296b755622113013240, (packedPaletteRows 9 0xd408a9804424220a110149680432029820ac08)) [(0x165920a379480745a488374569a49b1387290ba95622116013240, (packedPaletteRows 10 0x2f004d5006a4045041e500708488285b200d820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0792546973b8061a431b8966ba358492b0a1756322551014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4977023838a4b7929b5658b704a3b4880ab291a95615135013240, (packedPaletteRows 13 0x9c006a084d020a440d11068481c211a0a150486818340509a00ec08)) [(0x1a4b20696394985498b0854ba18ab3637580975a5621231013240, (packedPaletteRows 10 0x2a9011408694014409a120d08498241b20218208c08))] [reject 9, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x037961457a5628976a8024586439532809951b241213a0a3140, reject 10, exclude, exclude, color 0x1a80946727a892ab0354ab757681287b09ab665342113013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6a9898403740915724a2507439546380b567813bb712162326140 (packedPaletteRows 13 0x15c006c8055202a820b40879104c4226209310238424340158212c08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x7509637a561462532684507b435943b6791b79a01213242b150, exclude, exclude, exclude, color 0x04567688b6a92a4b92b1a0713a84a9035878545312632023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a8b3273488057b653a02b5a47495819705a82a95643112012340 (packedPaletteRows 12 0x7a4055021e500d22068901c4126109304468184c052d8212c08) [exclude, exclude, reject 9, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 10, exclude, color 0x0b3a381149572746827046a75a385a7b0369196482152023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0xa55673842739941084276809246a396a708965756a12132013540,
    color 0x9342865a2846147055a973764a98a179827657936502113013240,
    color 0x249630788a5343769571a68a2709645059481a257911342012360,
    color 0x43398562529891073764a537481a896270486684a402115715230,
    reject 9,
    reject 9,
    color 0x58348137754a60329a612654876549773461997aa602002125381,
    color 0x25a645698791835829748723051a9825362797493706114014680,
    color 0x24023aa387903546849791428a457613789a08a75616552012340,
    reject 9]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1090 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1090]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1090] treecertify1060_1090 (by decide +kernel)

private def treecertify1060_1096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa2bb402a379a9086563943157885b4792a01897b5663521012430, (packedPaletteRows 20 0xac1056042b01158021a013ca01a441110848424c14120883042860122a011480490884810a1405060e502)) [(0x08b432467a793980461a3928a77a518a670b54965631912012430, (packedPaletteRows 12 0x2a804500924405102b821340c2da00ac024490224121108a842)), (0x1b9a52374643076983a9880a569b54805a97256b5623112012430, (packedPaletteRows 16 0x1c200e022ea015280684224110e0612c0275202a880d221690844603a141d088c502))] [exclude, color 0x27b430437986b9a8731b6893a6ab1ab6a762456021812012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23b4857a9737688974b48a31a6013697a682363024a12012540, exclude, exclude, exclude, color 0x0564176719860a7496b954a2148a397035491a3223185085720, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x207b49636b35a384918a53a802b989a718a064565021412612430, (packedPaletteRows 15 0x4cc02e440f10478423c112a0847030780a3b201d8208a80649032422d108a842)) [(0x2a8930673b648409517837ab823559ab15a704566021412512430, (packedPaletteRows 20 0x3a403d04265013220b88244301e121104488214320196016a8044a0324819220c90864825a30290a14830))] [color 0x19a4bb27634805a49843a728a19a96357627b56037162012340, exclude, exclude, color 0x1b8720643965a85797632348a958a76a8745654023119012630, exclude, exclude, color 0xa901b2433b54307985910865472959028768ab6151324a82310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x045572638a48375298169054aba9a7490869a24131223016750, color 0x286703638ba147594b94a7253a18679480456ba02311b912630, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb478308552a9a079491433675819774a8102a9486523512012430, (packedPaletteRows 21 0x17c00bd005e402f1017840bc105e042f0117804bc0154900e121505098183b008d50109086448321419060c814)) [(0x297a53a4b843109b764790368b8174b0967796845623112012430, (packedPaletteRows 19 0x16200b0057480a94054901a440712086402ac015500aa4055105250292414908a4825240a11086830))] [exclude, exclude, color 0x254089341579b684873b368797a6607b91465a9103225125430, color 0x8135a0974b239465a783728a9b453b702698b65147512012340, exclude, exclude, exclude, color 0x3b99207b768648241618509a5180ab924a59b56132773023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a9335b72846078937148b6295aa961476629a45601512012430, (packedPaletteRows 23 0x1d400a90114108a014c8802280712038881c422e121705078185b40299004c0255805aa02d4806a2054842a40ad180e842)) [(0x7652a8473b395014963b8aa2b85618295a842b675603116012430, (packedPaletteRows 21 0xfa007c403e081f0111500aa0825008a500114088815c302e10950503818234025900ac02a5204a88252808920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3284770a38452b953a1b6014a785629b78ab865124351012340, color 0x217783084639aa965841946a875a925795a7156014326012340, exclude, exclude, exclude, exclude, exclude, color 0x28964867473901392758a9a487216565a37285a304112016340, exclude, exclude, exclude, exclude, exclude, color 0x4817025a3529387794bb94a582a9a7b99873b56104325012340, exclude, color 0xa3459553780267498b646825187a14686183976201273013950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26884073a49751095ba2b952873a6738640b51465612931013420, (packedPaletteRows 14 0xb10178024a4035042e805124089104c4421804eb0074843a40ad1806884)) [(0x725a669439a68307258470854648a14028753784b211325019360, (packedPaletteRows 25 0xf8807c044d20265015240a91034481a21070c098484c2125a014c80b6014ac02d5016a40b4a04a42252092902a46052212d0896842)), (0x8734b3068625a1a7b826a08546a74562907b5a749412421015380, (packedPaletteRows 21 0x118087a405d008e600714038901c410e204304296801b200d8052b00b5404a9025281290894814a21290892842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x214a7458338613b7576b570466a196b8b65a18b01232502a340, color 0x173b620a5376a49b8a781798969a3b7648b9665022431013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45130967185841325608546ba8a245078963a96712326027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82317027b458a73ab9a64ab45608b486032873565616125012340, (packedPaletteRows 20 0x8d004e082a820928099104c48121813030a80a4b400d9012c1095803aa01d441291024844a41251212884)) [(0x61498a37bb95a25085b18309146a8290561784657a13224024530, (packedPaletteRows 23 0x36801b100d8206c0455402e9013240991054502a211510448815c300e1217084381823400d600ea8075101a481d1212884)), (0xa7213384727565b288ba96980375b6a0469ab4659513128016430, (packedPaletteRows 15 0x57002b10158100c023d00964807120b8841421020892c1035105a48012208884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x1472930ab6523a6792754b2a1ba7a8495776956039351014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2377409584a8b83a2b39268249ba1565370ab9769614612017340, (packedPaletteRows 17 0x19002c011d200e8041140b8903424161091042580a53201d8216c02a5402288252116902)) [(0x1a22a483b39567854b49a03497688b796856572b5609113013240, (packedPaletteRows 19 0xe022a90154106a0124c00a500524029100444122117030868013201d8054a8045103a4221204e890)), (0x14b87098b269aa4389a24683749bb4a567073a2b3526113017240, (packedPaletteRows 16 0xc800e020a900f4028910045016208b084a828340c160296c80958032a0252112902))] [exclude, exclude, exclude, color 0x1a2b73848493085765974529b79b92ba28b9a56034115012340, color 0xb872903598643a92784357a8915662b05a286a6414a13015240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2385706a4a58a94165a94368794778958391765106223023140, color 0x9213a064b3898574ab654573108568095645668123421021930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a49835346970814877286945a7435708679365215612012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x124987256a36543a96943839253ab058476b79465608112012430, (packedPaletteRows 22 0x701178027a8055200a804f300a9403c481e220f108088244242a109704288185b201d8050a8085105a42092056884)) [(0x842a73984257618749a2563298b1a046857735b95606113013420, (packedPaletteRows 18 0x2301118024a0154a02a4813220088214301a0612d00b6404ac015500ea2094844a412d2056884))] [exclude, exclude, exclude, exclude, color 0x28764938136771a54535486a6b0b54875817bb51042230231a0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23768357594a73a8a598489638a691074a465b6109225021730, exclude, exclude, exclude, exclude, color 0x05294a93316a79175628759658a8176076a528943141202a430, exclude, exclude, exclude, exclude, exclude, color 0x182b047a7ab34836597b928932a2857b8726b65305451012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0499337185ba12b088419a85b9432657a90b584a6a13224025130, (packedPaletteRows 17 0x178024a40550416500f0441821540c1e028ed0096013ac02d480e94074903a4419210e902)) [(0x4a093371b5ba12098691a089435b265b0a68546b7a13224524130, (packedPaletteRows 16 0xaa084500a6500d2203890444086084ed0086083ac00d440e94074903a441d210e902)), (0x059b34718a6512968946338b09472657b056549b8a13224025130, (packedPaletteRows 15 0x5e802a901528019205c882a180709078220c109da010c1075803a501d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x39a54942b37208748196476b95a65a6076239ab121513053240, color 0x457396ba968a078b82b30849a16520677a94361132124024350, color 0x41873069a9407a4839572b39a6519ab02a5b656813412021430, exclude, color 0x31847a9884a4269b5276a4583a9625705237a65015613031240, exclude, exclude, exclude, color 0x71394956b40782365765408399a1056782769b8215213031240, exclude, exclude, exclude, color 0x49a305946874a538940273a9675667052a59656113a12021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b7748039a5b1834762870856449a2369073b6199612125025380, (packedPaletteRows 15 0x2e00aea015480ba0854a006480d220888454302a108ec02a5205288292116902)) [(0x7541390363674297a69b1085642b4a6b407b57a38a11225025310, (packedPaletteRows 22 0x1f040f8089a802d202e804924098884c4226209310238422410aa0288c02858042900d441094084904242212090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x317843a6996a746ab8086548b529b807b459357012321421360, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x546b40a675aa791828075648972346081a98468912125025370, color 0x5933808aa5779b2b670756476b4236088469369112125025370, exclude, exclude, exclude, color 0x549406783378a4826707564a68234608ba53168112125025370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3754a84366a8057a271109538656b2805679b8a4b712423023410, (packedPaletteRows 17 0x78026a400d041e804928088904442262053042a8184b04158052b0095104a48252112904)) [(0x71560a394468857b21854a13099ab2805673b8540912423723810, (packedPaletteRows 18 0x1b400f8207c043e008e804d300691054502a2415104a8812c0c0da016c026490324419210c902)), (0x957a41386437087629b3094651b6a2805678a6947b12423023810, (packedPaletteRows 16 0x5e004e022700835005a010cc02a5015240a9100c421d804ab0055102a48152106902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2395674b8ba9137a6a58304753866789a650b465b812124024a30, (packedPaletteRows 17 0x58200c081601229003240a9103c4802220f10418604421060a13044980a5b20258206a40)) [(0x68750a033b16287647ab813b4705b250478964659513221421a30, (packedPaletteRows 15 0x36081b01155008a084500aa600b280a8a05c422a2092c8096084aa0214812a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03952a2914587b602b7a443786a98a6275096a736514613031240, (packedPaletteRows 13 0x118081a402cc01e480b220b8904c10ae0612c80860122a02d4804a20)) [(0x01a5493aab6986b03723447b852ab8538a0238b56514512021340, (packedPaletteRows 15 0x4d4006900540289203c8826280f12098884c4226204909076084b0091500ca40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2945726b8067433741537849a489875161538b9101623052640, exclude, exclude, color 0x16732a4385a0a9b494572567a5b6a75b87b3665401312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x915b306947868673ba28470a591b5287506349856a12324029310, (packedPaletteRows 14 0x2f40138041a403d042e6015220a890243012121105078183b20118046a80)) [(0x09b1a74385363946b249a62804ab4b85a01a31b25615652021340, (packedPaletteRows 19 0x3d402690134109a013cc006500f14078903c441e208f10288601c111d9004c1076013aa01d480ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x08a474513782949b7a27985044680b71a92385631b3b2021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034a2954857148679b698164027162706586981a5a32153023940, (packedPaletteRows 15 0x5e0826a0074803a0154c0225015220b8904c41060a17030b6404b00ad5010a40)) [(0x82b5a9a4a35909b7447383876a16571b680b476a6523912012430, (packedPaletteRows 16 0x8d0046200308118088c0115200a804b24059100450262113102a8425b2011804ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x164b3a672430874583ab6b5978a458975ab2665203112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x214073099675a8174466394805b95806157753a95a16223823140 (packedPaletteRows 16 0x2c20160206805524049105c422220950c0984254142a0896c80b6082b00ad5016a40) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, color 0x2188435534a716463a6b74575890a158a6b786b01a223023140, exclude, exclude, color 0x26040373a97a6546368a405a857586495a74889111223523710, color 0x517aa36972849a466347805a2489547a9438570016223523160, exclude, color 0x235038795688410b4689365b646951ab1ab69ab015223423180, color 0x7914835382570a46a0b7485b290ba71938a499a514223023150, color 0x088633269175045b635782991b4987b075b98ba243112016430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x147683b28a99567904825abb54a354b9395a856202118014320,
    color 0x908a8301779b24b930425674656b7809b356457212183643120,
    color 0x18974b3245638773590572846a98687359b6956206112012340,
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
    color 0x3864a5296457a72a8394641029b67759689a110252307b540,
    color 0x17929a328696a8406a87987a487698763a564302113013420,
    color 0x4a6935b6278754a6453882b081467b39843a1105223021950,
    color 0x482427ca7c6acb60c3821b893a847683ba563a02116013420,
    color 0x46927432587348159a8716983075689569561306421012430,
    color 0x5874b634ca5a4c50a68768cb1874c26c7b791207612021450,
    color 0x8a9391c4275435a35768cb7549a8075984b71203712021430,
    color 0x79451329453c182760867c4b9a72894645681302521074530,
    color 0x2b96937b461733745029a69a87a9ba274b564306112012430,
    color 0xa952c77b9a5414cba0156753a9478c7b49b91203132032450,
    color 0x98a36767b12b964014754ba749a68a67b4b91301223023610,
    color 0x8ac3b8744752ab77a36897c081629b3c48cb1201413023470,
    color 0x12a7329a7648b1903ba29aba967b163b41564702493013420],
    color 0x784a0593816998342496a85b1aa986506532a56234112012340,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x834229b56b847334798345a9b5017962b7a68a5601513012640,
    color 0x13479b62975378b25203879865057486b35496a402113915420,
    color 0x86a5376644739745538971a7b8024586a4315b1102123026470,
    color 0x648ba192aa9571842375869b575a8b409452887303612062430,
    color 0x718334259a44931a7b04ba2199b5a2985787a65207351012340,
    color 0x0a4b9262497a5b619b7569a567154a6072ba489331712012430,
    color 0x14592866493b4573a237586375034859682948b706112012470,
    color 0x2b78b43769a8a53784a65b26153a8170b73a656104612021340,
    color 0x0479583937b2464b563657a19b29671490645a510322a127430,
    color 0x74a33b725868434b56672845a9845760b65275a101312012340,
    color 0x742a93665a9473a952b36a25755647803b57987102113016420,
    color 0x7839264849a4769168392a7a271a0796672a856031418012430,
    color 0x58a447239a52966575632a46290687198a36597104213013840,
    color 0x95b83657423673a952b73846b809157a8a2b9a7101812025930,
    color 0x183272b986b3796401b6478928a79682836b156404391012340,
    color 0x78923427a658a36424865a7b573786108965756104512012340],
    shareMany (0x8627093a47859384a3810a73652a5a52908b49675611426012430, (packedPaletteRows 13 0x118088c0135202e804928099205c40a60a17042180a5b40099016c10)) [(0x13ba94756a57078ab784086935b83250897894b55636114014230, (packedPaletteRows 17 0x38401c04160126a007480998034a0262413108288224240a1085044268013202d8204c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x97a032734a94026825285a98a978a6905164765165431013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x845730a8b23aab7276509725681369a480b648755612135013420, (packedPaletteRows 13 0x178808c0425201a805728029101c4126109505098225410a58216c02)) [(0x2ba840579532397793a0792a58146ab3406637ba5612145014320, (packedPaletteRows 12 0x2c1025402e90174106a0144c022501308468214340219010c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b49a5983623a044a6110a6598624063784598b67b11225025310 (packedPaletteRows 11 0x46020e90174105a0124882a2115104a8812b401d8208c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x3750a8b947ba58b7120378a6154a8509ab39107292153813420, exclude, exclude, exclude, color 0x3755774b2649894a6493b052694086719ab63ab115223021750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x098484b976a5803125774695b85b6615870365b92731312016340 (packedPaletteRows 16 0xac205d2012500924049105450222111102a8605c212a0a15044a8215320298210c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x18a45842770ba36548b2a06572a9072b6897856334115012340, color 0x4980a3856637541a9607a95a797182069564a56221415012430, exclude, color 0x07b9a6229a0532764395768ab7612b7075a9386144513031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x194902a33427b768965a4285ba097a5809537a755634112012340, (packedPaletteRows 9 0x38401c045c901a24170c088425c112a084d030)) [(0x0ba824539ba41397847b98a9064172a69820b3655616321012340, (packedPaletteRows 5 0x55008a0854902a4411030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a045873676495689a91304a58a3596708318041724215217a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x289447b6a945107a863a9703683a2085249b5a895615721012430 (packedPaletteRows 7 0x5e0092240710848813c242a1083042) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4063197359b864a2352875958b85a6046754279103712421630, color 0x1780483924a39565970867397229a405a475856321816012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a4b534a3629364ba5982905b7671168704742ba9815312021a50 (packedPaletteRows 9 0xb9008a083d0092440f102384844141e0851030) [reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x985047a0a386437b2487b96b1917a8b0a8b2756324912012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x784a0939b810634a4b6236ba89b1a9846b06b78a5629112012430 (packedPaletteRows 10 0x1f400f8807c203e081f020f8087c021d200e5005090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x840a3519635892407586a7098163267476985645a913221721430,
    color 0x98a53274492661387739614605982a5a3578739a5604128012340,
    color 0x3a744786561960198295a0591a38582075698534a312423027410,
    color 0xa298834a5983146073a457625971947269a269786503115012430,
    color 0x6495573a32780872a64a0184658a9790643438612615221013750,
    color 0x52a421793a616377958138654a85a670259463589801423042710,
    color 0x847330786527614a8460a9538246995a70452a496913112025730,
    color 0x98235662a87542941a856234a93a919438084376a701615013820,
    color 0x17429a24a590486619705639a88a5a80751795615633426012430,
    color 0x78097a315440687a4535386a291659a18508794a6523612021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1096 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1096]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1096] treecertify1060_1096 (by decide +kernel)

private def treecertify1060_1104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23743840ab489176368575a92319a3870a658b640520112612430, (packedPaletteRows 20 0xa9404c9012440b11098602c241e10930449821340c1e028ec8076045aa0112408904b4605a242d1094830)) [(0x2b88710479134b93853a831954943520564786a5a670221521730, (packedPaletteRows 14 0x2e901340848214b20118100b00b5203a882d28168c094425a122d0894842))] [color 0x8a27a64593820549731984256174a827a3b9656031586012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x790a90813ab32056b5648679326a5867904b76a131223728510, color 0x18b5963729624093938b357b7328057468a6748051221715630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b84174582390a3955b8390876a6b290b85175b46521427012430, (packedPaletteRows 15 0x1e040f010928078a03c4826060ec02a5200a882928148c0642452111d0856830)) [(0x14367a8982949503a39a7704615462b0375ba7510628621512340, (packedPaletteRows 25 0x3c00ba0134c0225007220a88854412e204f09088424c12260893042360142c01d50109208482424095181688444245a11250616814)), (0x2b49809a13847038b4a733567881a671a40ab6495672912021430, (packedPaletteRows 14 0xb04058021a405500a6500d08468223c108d900a910b4812a2415060a814))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8293647528ab054971a63a25b476b8786331ba65601571012340, (packedPaletteRows 19 0x4e802f08094083a0114a02644011406888142111a012c80260413008d5014a2094a0224815090a842)) [(0x289370345783bb5496148b46576b728a723915875601621012340, (packedPaletteRows 23 0x17000e4401140a88224242a1095044b8215340259012c08a60152c0295014a40a51052500d241490834815230150914842)), (0x82aab4278639404397315ab5a7796389685178b65601421012430, (packedPaletteRows 17 0x118202a4015021a501524008a024409a120703036402b02158056a80b5202a88092108842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a763429a9830876985a8026365085ab7965651137a2012430, exclude, exclude, color 0x83a41037a469254596ba5b27b49a965b27b1665109132023140, exclude, exclude, color 0x23759648489190473b3750b59456807b7a19565112662021340, exclude, color 0x2a9483695a8701a76457436974a265943618985105223023170, exclude, exclude, exclude, exclude, color 0x12a828465a0376b57b47b289415a8a75ab67865304312012340, exclude, exclude, exclude, color 0x054a473892816047398a96417a69937a698a356227118012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a587047a9326209847566983982ab837504a9575621431013420, (packedPaletteRows 23 0x5e010700554803a04149022441710498425c111a0296d0036402b022d8048b00b5405a902d2816908b4815a302d0916842)) [(0x7a438836529b4109486ba0b59a52b420659b51965613821012430, (packedPaletteRows 20 0x7e003e801f200f8807c203e021f008f8022a404d022a804728039104444222111102964023008d2114848)), (0x36487052648a310a9779ab8229835a249809a1765613551012430, (packedPaletteRows 25 0xd4806a044d00925011220b88824302e1215014b6805b20258108c02b5805aa02d4816940b4845a412d20568c0b4425a122d0896842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x07983274598a4a6021b6583a623b34a75615965421871013420, exclude, color 0x17497032846b20a68b498a7a9ba8734939a4765221661013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024856b37568a798b126ab397839716980126465a710524124530, (packedPaletteRows 18 0x3400540848812c3026108704878220c0c2e0288d0046404b022d6014a80a4905a422d2086890)) [(0x2359a084b5473b738895a1379b678927b1a58465a010224124530, (packedPaletteRows 19 0x36020e8101300992044881a2101104b8600c241a0903030658032a019440c9206488324111120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5183a3277b45b6a9a7944ab9278420b67946569013521012530, color 0x2780193653a847814535a46876456059a7a579a160223423180, color 0x32b7a68b85165ba231197a89873a60a72b46554013521027630, exclude, exclude, color 0x72b660aba3093b34798954ba39729286a056445117124026130, exclude, color 0x47752038938209a58a4738571a9547b19a80b561242a3013240, exclude, color 0x293854b0346b85b563461788a6920ba635946a0110221524380, color 0x2579a33874967aa784508611346286190a46564013225125730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a4632794328598364a9605847896a57b96b835a5601521012340, (packedPaletteRows 19 0xe08070045500aa405d0082220510828821c2126084ed00264023021d6016a8035103a421d2056890)) [(0xa3b72439898258b24214b04567b94656738156a75601531013240, (packedPaletteRows 18 0x2b800fa00ac4056082b02158083a043ca00222130c098484c2122091104276403b022d8046908)), (0x197a2435928b684ba79ba046586ba793897ba8265601631013240, (packedPaletteRows 20 0x1c100e0092a0054809a0144901e4409120088824420a180508488241b401d900ec02854012880d2108890))] [exclude, exclude, exclude, color 0x19347273824506a3758667339a51b865a824756048112012430, color 0xb8a0995a631b286a4535486a2685105758b3170140223423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073143249295b580497a6ab86446568b7a0b6879851215201b340, (packedPaletteRows 20 0xac083d022e804730038a01c482a220710438815424160893030a6801b200d804ea2024901240a51210884)) [(0x2597837a4648a8503ba9605917465908764a34191612162024350, (packedPaletteRows 23 0x16080b00475005a401cc01e481722038901c41261091042b8183b40259006c02b5805aa0214416910b4823a40951216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x739014076865759a81a38b451984a7656b534b5120223423710, exclude, exclude, color 0x4b9363898b47780965b7a045850a563997365581212240243b0, exclude, exclude, exclude, exclude, exclude, color 0x86a4758034456736745196891a0b153aa7938b0120226321740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2849530b16a3197a57385a8479ba78207b5471985613224024130, (packedPaletteRows 13 0x178086a4034a00e210d0c0684804112a0601014b6805a88012800910)) [(0x2b49570134681965b83b6084953a792680ba79b85613224024130, (packedPaletteRows 18 0x2f8017408aa013cc006481322078a03c481e220f104a8810c109a0294c0846015a88292116902))] [exclude, exclude, exclude, color 0x013944258ab68179783905627895b608a5b8356124523032140, exclude, exclude, color 0x173a604bba7273376248365896510987945a656529114014230, color 0x294a186788072ab364460587819406573a57657513213031240, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3794988a340659a8532a056756a806a96294756113412021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a57310393b448a756758564964520b4a67b48a38a10221621350, (packedPaletteRows 13 0x138081a804d021e500310238424c122e0852c02058042900d4416904)) [(0x217704398835ab354659b564b8579390b8794a170610221421350, (packedPaletteRows 22 0xb08058088a405d021e501524069105450122109104a86054122a0890c08a60152c02d4814a2034905242292086902))] [exclude, exclude, exclude, exclude, color 0x457682838673421a54957763a5056478a1476b2031221018430, exclude, exclude, exclude, exclude, exclude, color 0x182879ab53204646b16595b439056478b952894031241685230, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7491a0278a351849b398aa835b0564782b89a94320142512730, color 0x0a89a6326982569a45586b9654410587325a18b130243143260, exclude, exclude, exclude, exclude, color 0x0b4791a782840373a46a84286a8a56b715a8756315221021340, color 0x487330a697407a53895b6872a548a2789059656114321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0827413694982a5b5643b059685a99a7608a93865614123023140, (packedPaletteRows 16 0x7d00550086600f28079203c882e2403102384814120a0884c0876012a882d220e904)) [(0x0a314786a958470b5218a3b962b95295a80378495612453023410, (packedPaletteRows 20 0xbc103d40269015408aa014ca02e440f12078883c421e208d04888185b021d8056b00849042422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0962173a44b6a59b795b4b37a928397087b9556412135023140, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5137479b3ba52a8480a4bab417b938474275698012532023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71b680a5b4393249883aba03179a56b29860b49a5616421021430, (packedPaletteRows 15 0x3f001f400f8807c203e021f0097280392034882a120704888185405158106a20)) [(0x2b49336aa7810589469b47a0651895280b5a14565613226021430, (packedPaletteRows 15 0x5f002a9003408ba014ca00e240f110388444411e060f01476401aa0154806a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x528975473489a16b391065a3a78682a97b465a6013125028930, exclude, exclude, exclude, color 0x287831b497930a947630978a31820a784169856416226021430, exclude, exclude, exclude, color 0x79a3918ab208469a73b4876328678674904656b013221421930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42aa29b7395b031566748752a9b194882711b7395604365012340, (packedPaletteRows 17 0x98802a040d00a66007280a92054881a240f09088425c12220290c8016044300a15006a40)) [(0x1a26886bb53a04391279a495867a4185760365729b37112025340, (packedPaletteRows 16 0xc2045402e90154026940045022240911088815c3012121708428182aa011480ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32a56744198083967495a287695a9a758763565104312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ba04653831a30784a86775b644651607985b7a69712312821340, (packedPaletteRows 10 0xb0405802ba4025020e085503096404b00a55012a20)) [(0x2596784a731430876ba5606b5946514089795734ab12312021360, (packedPaletteRows 13 0x58202c012d400e481722088904444222052c8086011aa021480ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x21836a76a784a397457095646559817483549a5012312021360, exclude, exclude, color 0x2798a4573043863a47950484656038718316a56112572021340, color 0x0847998533920b65b31a5492b473b180a216556417285021340, color 0x9aa4b43361903b745b7a4205967910685779a75216312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x37589247649201467a73b1b5b82954285979b1585603661012430 (packedPaletteRows 18 0xf10158203c043d021e8051280891054480a205704808220c0c299010c08a60152a0294812a20) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x238506881b64754735a72697b3057468b65427a130112428530, exclude, color 0x47098b16738105267aa1518546056478b28745a332162428730, exclude, color 0x438b42678b91359a381368396405746861298a0520142612530, exclude, exclude, color 0x2601ba73565a14a9469714798b78460a547988a102562b27510, color 0x144988792237059a35634586490574687b894a6321251018730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x285100b67398a87464537546b96726b85195413b9610223423170 (packedPaletteRows 16 0xac203d20228111402194054902a2801104a86054122a088b04236402b02298054a80) [color 0x3687039a9515464627685b6978108394847519a210235423160, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x935a6ab54b7409511706573198027368ab647b6212435023410, exclude, exclude, color 0x2935514b7691784637b95a68927085b6b81658a010223423190, exclude, exclude, exclude, color 0x0365b84b91840727796189b536378590a289556412632023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2358701a71b993aa8b36a7894b89719b380b37865642612021340, (packedPaletteRows 11 0x16080b0049408688834241e109304256402b0215804ea20)) [(0x2a77695383b51a65ab464279316ab056478b92754803112012530, (packedPaletteRows 18 0xb10178029a8045202a805330089403c88262113104b88144301a0601014b6403b0225804ca20))] [exclude, color 0x46b5146982763a42b69a872a8b08ab91835b4a5103723031460, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x83697a4978b5b2854316964b3a0564872a78b51102152027830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063325a7ab42418069478351b286589b37014b8956a2561013420, (packedPaletteRows 13 0xf8101a0124900a24150c0784844212e090904478183b200d8106c02)) [(0x82390762347b40a926b7a562b283519a5b0a15465651437013420, (packedPaletteRows 14 0x2320118808c2046042f01118048c015d022a805328049201c211e0616c02))] [exclude, exclude, exclude, color 0x2b87647ab04a966830b87982ab15028aa984756311427012430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38a95924a71803a608479472a510789a6573a56246316012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b563492726a8a9a187975862978118047b4a8655632315014320 (packedPaletteRows 13 0x17c000c085d402e90174084a013ca00e2053030980a2340159014c02) [exclude, color 0x0ab4795326892a6528283b17b889051a138ab56145493013420, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6878575b9021a379420869a47650648731649b9143153035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a48601a367635428944b95ab297805872117b395a10324721360 (packedPaletteRows 11 0x4e012a9015408aa0134c01a240d11068845c12098108c02) [exclude, exclude, color 0x39517458a6096945054a8b4a85206849ab89178213123032150, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0a567698461a294b9b0811348ba89304728a945312632023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317a744836b49079a3509a24612ba803a1725b635625615012340, (packedPaletteRows 14 0x2f0809280b9203c481e211110478815c301a0911044880a43201d810ec02)) [(0x1624a5384a7094594872907ab5a810769a88a7265633112012430, (packedPaletteRows 12 0xbc0435201a811140279204c482e210509078244410899016c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8a7a17302a8497856318a2987340a5671546756345221021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a8b9274b931806637aa278998645b962701595674861012340, (packedPaletteRows 10 0xa810724049101c502220470c0a8481c110e0855014)) [(0x297435b6a872075a46137490588a24bb0863212956315a1012340, (packedPaletteRows 8 0xbc024d40269011408a8424412120617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x37a925989b4310746ba43620758b504758a475695613612012430 (packedPaletteRows 10 0xaa015300a94054902e440510298484c21060897030) [reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, color 0xa5607839810492237492a75365745a8048a278b613912016430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x780850963562174b64a943612961515478aa35894a10223723860 (packedPaletteRows 12 0x7c103e041f010f802aa015c8816240b11098485410a60613014) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x274085608947a9534679881a659758303a59665132612021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x276a4b194808795b43a356788b913917b40a7b865632612021430 (packedPaletteRows 14 0x308058202c010d201e8115402498034a002280910238485410ae0613014) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x745803564a8932a16a539698372637990a5816458710224124530,
    color 0x3a9859472493834a717a346058728692867a16856501521012340,
    share 0x72560a53634839b81a59b9865264540196b2b89a8710342124350 (packedPaletteRows 0 0x0),
    color 0x9a43652aa23734576816989a7983a270586186495601421012430,
    color 0x347890656374829716447385259a40689a1a98165a10223123640,
    color 0x9479a28638a239513a747369863575107682a6486501254014230,
    color 0x26073049566481348a55287983769a97451758a29a10332127460,
    color 0xa86447327817524539a41568295387685398516a9a00221316740,
    color 0x1732a923577038981a6085a9a96459608a75a9766544321012340,
    color 0x29835a46a3387097416027859764aa025615a7916514368012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1104 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1104] treecertify1060_1104 (by decide +kernel)

private def treecertify1060_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 27,
    reject 27,
    shareMany (0x1846902538b708495482b9a3b3761a749604a2b55636112012430, (packedPaletteRows 19 0x4502228047280792034882a208f0c0a8423c142e090f042a6014a901d209490274425a1415060e814)) [(0x15798b0aa2509634a73247587b16883571036a876546b12012340, (packedPaletteRows 17 0x38205a041d00a66013280491014442e20550c0884242a025181285094244a11250854830))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, reject 27, color 0x48b59763646072a4130862548909b71478954b2135223015760, exclude, reject 27, reject 27, exclude, reject 27, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 27, reject 27, exclude, exclude, reject 27, reject 27, exclude, exclude],
    shareMany (0x12735039768b7459839a848ab142b6ab296a96515604321012340, (packedPaletteRows 18 0x78015402694004502e208f0c078283c121e088f04298183b021d804aa8045202a882d2406902)) [(0x29587134a78304369a4ab8b68939652ab476187b5601221021430, (packedPaletteRows 10 0x26804922008a02b102d810ac0245203a880d2408842))] [exclude, color 0x23468058a934b67487a5b17584598259ab9635610b12b012340, color 0xa89142b6a4503646398598176a19356792b75b7102432032410, reject 27, reject 27, reject 27, color 0x127657384870936834aa587b24679b323981556401521021340, exclude, exclude, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, reject 27, exclude, exclude, color 0x21a803975744786716a46958654a9581a982565302312012340, reject 27, reject 27, exclude, reject 27, color 0x267a049853491784b3a1ba697b3585b4a172b65302152012430, reject 27, exclude, reject 27, exclude, exclude, reject 27, reject 27, exclude, exclude],
    shareMany (0x2a08439471754a7016b680659b6526509b7735a95613223b23410, (packedPaletteRows 21 0x11a009a040ca022481712048602411120852d0086204302218052b00454052902d21108c084424212210890842)) [(0x36715a9477b4208b15465064921b6540697b85378613223923510, (packedPaletteRows 22 0x2b20155006a0154c0065015140a89054442a2115104a88103101d8114c02a54002902120548c0a4425212290894842)), (0x165970a23a45304892864567b29564986a076b152831721071430, (packedPaletteRows 20 0xbc041d10265013220b8841c300e090b014a6805b00a96008a80b5205a50292116904a4815a30251096844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x8b93a504bab83062549399268a056478618a924163221518b30, color 0x29aa635489504812b5496058b5a90167136bab8413223063450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x257a33046b84635877a9189a03948720596a74651611221024530, (packedPaletteRows 21 0x178809a0454a01e4407108b8605c211a0a0d048881844052da016c08b5801aa02d4416920b4885a422d208a884)) [(0x02314974838a78904a53bb93a6627a38a29b04655615125012430, (packedPaletteRows 18 0x2f021350079204c481a211310278603c141a090f044880a5b021d6016a8045103a481d220e904))] [reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 28, exclude, exclude, color 0x2a9758611ab4b936873a3078bb349a487a97b56012142042130, exclude, color 0x3471509bb290b8a589a38359a574a4589b7265621a142042130, exclude, color 0x294173a838965779366a73b46b9880ba49b82ab012142042170, exclude, exclude, exclude, color 0x265408736097454b8917b36a835b8974609b656312152012430, color 0x3b841287761a760948a990a866734b09683b5ba214132032140, exclude, color 0x2b651039538a678ab7b7a8136a42a4815046578014227124530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba174238989b1564a675a056744897b3578927b85602b12012340, (packedPaletteRows 15 0x57002f0209408aa0144a002220708418244c108da002c08358022a00d2406902)) [(0x2b7a413898a693b45785a056744b572657831ab85601221021340, (packedPaletteRows 16 0x9a2025022250152407910044426181305098244c10a5810ec02358022a0214406920))] [exclude, reject 27, color 0x7496b1858a9a7396368404524b785647916abb8301221021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 28, exclude, color 0x281a764349b3b4a7b3570856a5a7b278ab46565103229021430, color 0x7259a193b653a054a96b5076464ba778137698b021321421350, reject 28, exclude, color 0x2a139687981754a64503b864735bb9a78a73165104226023140, color 0x1254639a6a8493a735506749487a347878a1689021621021350, exclude, exclude, exclude, color 0x4567389a5a731231a979048653788435b245918201269065270, exclude, exclude, exclude, color 0x086ab9943a7408498282a9b17a4b567076b8225336112016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02573874ab953789a5ab1a2b084651408b99b83268113420243a0, (packedPaletteRows 15 0x4d009e500f22088841c3016060ac0265801aa019440c92064883241192048884)) [(0x29335a04864706a79879518954456793580ba8235612162012340, (packedPaletteRows 23 0x5e00aaa0134089a011ca00e4415120a88854422a209710268425c109e0296d00a6015ac0115016a20b4905a442d2096884))] [reject 27, exclude, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x6493823877567569a49ba95564105a47825a397012312012360, reject 28, exclude, exclude, exclude, reject 28, reject 28, exclude, color 0x2186473a5977567698a56844653048a983429ba012512012370, exclude, color 0x318b094324a98ba56772a586a58a65709752656416312012340, exclude, color 0x024a289386a50478698579445a195a80a796356316312012340, exclude, exclude, color 0x427b103983645ab8a6a672156437ab602a78965014552127340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b44b13505173298668377a4a67b40564788a6419703152a25130, (packedPaletteRows 18 0xb0405802ba20450086600d2203824340c25a012c0896010aa021441292034844a41252052884)) [(0x15349740a9a5b9326327863985a6106547827495ab02112614730, (packedPaletteRows 18 0x23010f500ba2045022e4817140b8604c21220917044b821340c0d810ec0285404248112114884)), (0x23a8709466b51843a7435478916a5b38796a85265602112012340, (packedPaletteRows 13 0x134083a0144a0022097044b80a4b40158052b0055402a48252046884))] [reject 27, reject 27, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, exclude, reject 28, exclude, reject 28, reject 28, color 0x69872378a54256494549659b688706a53b657ba103213023740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareMany (0x35b14291a45a9b0769b60754b57640a467b92a568712332032a10, (packedPaletteRows 12 0x3c040c8821a010c08860142c019441092084884242212090902)) [(0x35019276045a98575b86b401b68130496b892ab48a12332732510, (packedPaletteRows 16 0xba042d00925015240a8a034142a09150446818430225441092074883a421d208e902))] [reject 27, reject 27, reject 27, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, reject 28, reject 28, reject 28, color 0x06832a7445548097a3175963827456988719a15212a61036420, exclude, exclude, exclude, exclude, color 0x258a67463085675414a98a368490157685a2679012332132540, exclude, exclude, color 0x0a6b197839a0974b2849aa493b736a8082ba656416132023140, color 0x24730448079665183b789a869389b6409782b56112362032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    reject 27,
    reject 27,
    reject 27,
    shareSome 0x1744329b569a578b78a057648a154694a1832a899802312012350 (packedPaletteRows 14 0x7040f4087a0124a02a480d104388154140e0857030080a5b02118046a80) [color 0x17369454678593b3357492798b02657858b26a9402113012640, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x25349a84576b53a609584869b1b1369a3812aab102862012350, exclude, exclude, reject 27, exclude, exclude, color 0x0465a1738b847b43136b897b83824570418b656297621021430, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93876145a780259a3894076525784b306781a6385641221021340, (packedPaletteRows 18 0x2780138809c084e02270093802698054a01a240d108b88254212e0897014b6805b102d8114c02)) [(0xb84a289463b50683a45150763a56907a418921b47612332012450, (packedPaletteRows 14 0x2f8017840bc085e022f00938028a0445009a500b2405860342125a014c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x036a97557467233b8b0577ab89b83601259689211253201a670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1b3237a48b0896679b904787146b890716b29835642312012340, (packedPaletteRows 12 0xae0056202b0415810ac0456012b004728069102b4015810ac02)) [(0xa1b3234b47807936897908647185b890617b25685642312012340, (packedPaletteRows 10 0x2b8015900ac4056082b0215808ac0256009a440ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, color 0x94820a34257654760584337948613897867937a101225351640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    shareMany (0x35420a6729b10732468a9a789175436b457a09b88b13251015260, (packedPaletteRows 7 0x1e080f008930049105c111a0617014)) [(0x36b884b3157475a039a47a019b7289b095a272a85614351021340, (packedPaletteRows 10 0x2f400d5006a2035022e501322088904444222089048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareSome 0x06358a94179480b74b391758a8b59236870b98135624521021340 (packedPaletteRows 9 0x178026a0435008e500f220b8812412260613014) [exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x49703a9b0843b369327581ab86586490864a765216a12012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x4830027a26183091a97836495a5a267a589606547913124542130,
    color 0x8a06140967a287539597a705644267a6508a13849531221421370,
    reject 27,
    reject 27,
    color 0x5438206593a6914a764073854a893867509a27857512312012640,
    color 0x674a1987a23352773953406a2843985a94751a689601221041530,
    reject 27,
    reject 27,
    color 0x3741a8197039a568469a03877a162680a79958745625215021430,
    color 0x6802a439770893a94584795a8a264257860a37515616321012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1168 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1168] treecertify1060_1168 (by decide +kernel)

private def treecertify1060_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3279b045b1a8039a2464a6b52976a1519a3b058a6534512021340, (packedPaletteRows 13 0x78209940449022280f10888283c1222088ec10b510224225108c848)) [(0x2749a498687034bab6185a0274b76a83169ab1655021832b32140, (packedPaletteRows 17 0x1240991024421a12010445608230229501294094902a441d210a8903424321095060a814)), (0x24aa015884b3790b91a58b92a4738b49b75806150621332532140, (packedPaletteRows 15 0x3d022a500310498423410960614c0845403a9015240a90874285a111d0850830))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b40b7597863488514498a20ba83b73b9516550121732632140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4567263a02468a953079586b548919085498aab131223043160, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ab584033170349b968924658784b1658702a7b56516312021340, (packedPaletteRows 16 0x7c803e0226820540259102448261205042b8184c05098212a20a48112140d0844830)) [(0x0897548914b32406a35235b6a9b19a715b09b2755637412021430, (packedPaletteRows 18 0x228211402691034482a2089102a842140c2d8050b00a5104250212410910848242408d120e814)), (0x0975a81b7862940a49342a59b81653b7180b38966543512021340, (packedPaletteRows 15 0x5d00a2600b280a89024240a0844c10760152c0215014a40b4424a12250884830))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14a37904a3602967653587392b57a84b970b9754651b221021430, (packedPaletteRows 15 0xe200700552809884444116121108458284411160292c0284482221210a0c830)) [(0x2b4830953a410a698746589b716aba786404ba755627112012430, (packedPaletteRows 16 0x2c401600a248132203848340c2a0286b0035201a8825211290494812a2415060a814)), (0x0a7921643a748506915549278b5a771856023b7ab531263023140, (packedPaletteRows 15 0x450226601324018812412295010a409490324211121488484285a12210848830))] [exclude, exclude, exclude, color 0x16b860279a3a4b485375682b47515670375a629342112017340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04874a3619ba928435867235688a942019a8456713621021430, exclude, exclude, exclude, exclude, exclude, color 0x9585204127039868377b825356461570a4265b7134912091430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b37401a647862949b18a93b842985b17653569a5601223023140, (packedPaletteRows 17 0x11802ba805d009e480f22008a054241a0a0d048a8185340158054a80a5105a48052054842)) [(0x4857a314897b0269a84bb658472b768176569ba75601223023140, (packedPaletteRows 21 0x79004c4026020ea011402994004500e220710298484c212e0a1503056041b00856014a80a5200a48052056848)), (0x84aa7348175b0249916bb7a3682b568176563b575601223023140, (packedPaletteRows 22 0x2340118809c1046008ea0094104a043500aa5015240991004502e0a1303096041b0095500ea2094a02248112116848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6874a39485b3075716b017469a536420688b294132551013270, color 0x3781240969a4597647bb4836989154262763156012553013240, exclude, exclude, exclude, exclude, exclude, color 0x4726b8b7a79034991a626a87b39a58658a92656101332032140, color 0x32149a35973067ba8b4b765a246579b35b87265104512021340, exclude, color 0x2a48176ab399850545b34a96958779a43a94246101273023150, exclude, exclude, exclude, exclude, color 0x307a139672490a5196953a75246717567ba85b9401223623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x752381384b6a4970ab70754665b922063b8846a39b11421028370, (packedPaletteRows 15 0x3e201f010b40239100c40ae120904836805302195012a40a4812a12250892842)) [(0x2577a1348349804645a980a7b8a520978a6a63956511223023410, (packedPaletteRows 23 0x5e0216821740819803ca01e440310838484c142e0911042b6803b02198056b00b5405a902d2816904b4812221250896842)), (0x25a7b1374349805646a930aba8b5209b746b689a6511223023410, (packedPaletteRows 19 0x3e8016820b40219803c901e44111401884441422088ed0066015aa021210690274423a1225088e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x45a7813b66a20346b707546826a57098ab387b5311221028340, exclude, exclude, color 0x327b219645a904561bab367796a287a21a37b56041553023140, exclude, color 0x25b1934734887a9458a75a891270a5b99a35465011223023410, color 0x391240b8ba7061757a96b57423a941504876965122336034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4667a4a5b1350b820854672468208347581798b312521017360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35874b01aa2b2978539197340a974280b49a84656a13221084530, (packedPaletteRows 22 0xf01175009a043ca01e4417140b8905c442e211710218480c0c25820cb0065402a8819240c9106484324119120c884)) [(0x0a73a1347981b80256a84967a362897798a204655613124024130, (packedPaletteRows 21 0x15408aa014ca02e4817140b82834122e0891030b6805b04098116b00b5402a882d241691034845a41111216884)), (0xb749630a25370852849159486a693b4428a70a878712531013290, (packedPaletteRows 19 0x5f002f4017880bc105e042f00834106a042ca026480d10838822421060614d00658032a0194406884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b2740978a6325a3ba44a52b966795b567085a369834112017340, (packedPaletteRows 14 0x32003808ba80350222804114058421410898052b0065405a88252412902)) [(0x0187a8743436940ab92627a9b4b46985670369ba2912312016340, (packedPaletteRows 23 0xd0222600f2407910444822220b10488812c210e084b01456802b0415810ac0255802aa015440a92054882a4215204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0xa1469205393a86874952748965617850368a7b8412312075340, color 0xa542103764985472988ba5437a9685376b827b51021340132a0, exclude, color 0x741632b592a9b8865357064b86725a983a815a91032210613b0, exclude, exclude, color 0x02157834738a908937427598646539109a86765164512021340, exclude, exclude, exclude, exclude, exclude, color 0xb935024694717a45317a48b5428a27b567b93a6105123032940, exclude, exclude, exclude, color 0x168a904749306a324882a4664a58567027835a5732112017340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a746704259708562b82839b6786a941870b58341b12513063520, (packedPaletteRows 15 0x57000f1015410aa0124a012440f10878814c112e084ec0295405288291208884)) [(0x73016b3199ab07529a7825a16b598a50389687244b12632863710, (packedPaletteRows 24 0x7c403e012ea00740809200c882e2817108b8825c40a21201050a822440c11a000c10458022a011440892044882241111208884)), (0x3a586407217a075b258283946776a6a15805b8349412413063520, (packedPaletteRows 16 0x3c4055042a804930089405c882e2409108b8184b00a5500ca2094885a40a1120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a619934a56570428127184698364580789246a312732073510, exclude, exclude, exclude, exclude, color 0x23865a68b738074ba534857a5b70253696a3454012114716280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x750a4138798bb6026356a45b394b50564788a2944123112928730, (packedPaletteRows 22 0x1f800f8807c103e009a820b402a98054a02a481522018a00c421a1213084b8225c10820296c02854022882d2114902)) [(0x9432801858abb766b19a7395756ba17a658325785601263023140, (packedPaletteRows 20 0x4e004e802701138049c012540128209408292004412e0897042a81822c0115008a204490224205204e884))] [exclude, exclude, color 0x018837abb6a47027489548a549683750a9b3665123612021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29167568345690a87207a6949a503748b784589312132013560, color 0xa48607574b5631a416587258a77b3a806318a98243521012340, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74953107aa7029894838a26945b68453570285966513612021340, (packedPaletteRows 22 0x1f040f8107c043e0086a01740859400c42221217048880a5b40298212c08b6015ac02d4808a20b4a05a482d2216902)) [(0x026a59382b7148048ba8937a6571a495670379526a25113013240, (packedPaletteRows 19 0x3d0226601524049104c48262091090481844052da016c1066043300914816a20b4a05a442d2116902)), (0x0a975b2834b184036a7245976b817a95670976536a32112015340, (packedPaletteRows 17 0x17900ba8055042a8057140b8845c412e204503046085b022d8050a4065101248112204902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x67432a15ba85735b843584718ab62806a762949012314061250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a53910647b54729b8308564274894ab90763b78b2132210a1350, (packedPaletteRows 16 0x8c02360086a015410aa0455009648131201881242116091303066802b0225600ca20)) [(0x0861964574573a19742a9043584a92586073a796b212123035640, (packedPaletteRows 18 0x228207402698034481e0915030a80a5b402d8114c02b5805a902d4416940b4905a422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x25863a1745109676193984a8542396b594a58ab01232a035610, color 0x20948350b3369487597b2044656089755a17895112362761340, color 0x453290619a658aa87270472489075648168478a312153073620, exclude, color 0x32451ab946947ba8604759765b107568a892585021332732140, color 0x65a92587461480b676932a79b60345788271998312152035460, exclude, color 0x096a135b47526b8a5b8073576974058682176a8213241041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b845a979b2378a53b1a473986293b97480b465b611221024530, (packedPaletteRows 12 0x8d00060416a00b300a910344216208d0481818430211500aa20)) [(0x035632495a81ba092b5a89b43686b39b4a9604657912125064130, (packedPaletteRows 14 0x2a8211408192014420a208b090b84244122a060ac1076041aa01d4806a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x34914587a382a4657978694283a6a0657396556011229023140, color 0x2658194495579246304b86578a5b968b0aab8ba131223063150, color 0x73b655b2a427568a149853b93428804b67465a8011221074630, exclude, exclude, color 0x28467a8b1390b8796094a7397b380a286b465a9312124064130, exclude, color 0x28b59a37a9a370178b04b53893958280759a556411224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x462b1a8797a0385785b257489a3a56415768ba265601332032140, (packedPaletteRows 13 0x9c004d002620130413280b92054500a121308408284b02258042a20)) [(0x048a28a9b6539409ab673b4a581495b27605b3286512513031240, (packedPaletteRows 15 0x3e041e8203408898054901e2211108b8423c141e060ec08760132a01d4804a20)), (0x39448851b750264a5b66b83a942a6b81675713a55601223023140, (packedPaletteRows 15 0x4f000f10135009a043d0092501522088903c40ae1081050b60823021d5010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x279046071363085a59447b9526967568790b82368b14312521340, (packedPaletteRows 13 0x58207a011c902a4415120b8810c212e0855030a60843008d5014a40)) [(0x02a34b7a8956783a36592b4a07465760b955b32a1514112062340, (packedPaletteRows 18 0x2310134105a015cc00e5017140b8904c4422120f08468283410a60610c1086014aa01d4808a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa70954882b30464817138057959427a6659a87b211523a32410, exclude, color 0x03a6995b1a80374842857698a76b7a907896359244112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x047249a18aba27b6984b840a789641b069731b785631293023140, (packedPaletteRows 13 0x7402a9203488221095048a82254109a060ac0856012aa015480aa20)) [(0x58061490348025798b5a46b7265b91785607b3a8b931223723140, (packedPaletteRows 18 0x1700514108a0424c01a440914048902442062095090a8284c0c2a028cc08b60122a0294802a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x243786450157762565b48147b8582793a98369b302116013240, exclude, exclude, exclude, exclude, color 0x05345ba747602681586279b7818175b079b48a8633412025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a8723458a92649985978304b52671704824397b6411663023150 (packedPaletteRows 16 0xbc041d40168215408aa013ca01e441710858482c140a084b030b6082b020d8054a80) [color 0x2685b04357a54603b9a851a58994a1b787a3179014223123450, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x8215aa63b473a742697a516784791ab09387265049312021340, exclude, color 0x75460389a7268938794052564910758663957a9411223023140, exclude, color 0x53a7923418244694086a56943ba06891b2856860152351a3240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03287a1b41ab49b3724a97686a459198b7078b625638612021340, (packedPaletteRows 12 0x3a014c882a2415104a8815c142e090503056082b0095500aa20)) [(0x0a96878b317ba2a598b2469747156156870926a85635312021340, (packedPaletteRows 16 0x4c043d402a82094083940348806208f10248245c112e0851030b6083b02115008a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3576649498957a0183756a4657728649283768a102143013250, exclude, color 0x2814963a49a7849a72485584a116587075a83b9302312016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x694730a95a82b6845a584906823690817a313675b911225023140, (packedPaletteRows 8 0x6c4036012680473007920540c158208c08)) [(0x0ab8315a7a44270b99374b5a24879178560593b86851223023140, (packedPaletteRows 10 0x268215408aa0144a02612130146680330411810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085a6714697439234860a8b92a47051996a73a4122613038720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b64259a6450b8279483b76759a4278560137688912153013240, (packedPaletteRows 14 0x2b1009500a9405c88122413090a8424c14260613014b68023042d8114c02)) [(0x026b97a87b63012a443769588941761ba205a329a841913036240, (packedPaletteRows 13 0xb8028a042d00a6600f280b9102c4092120f08488242b4015810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x03a79a434850827b83a791b754278560ba92895412153013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x150a28604b584945a09435ab6ba513276087a8b68732114b13250, (packedPaletteRows 10 0x1b010f40229804c880a2405102b8223c1099a012c10)) [(0x6a3905b4480b17b823486579b2674278650185a35a12123036140, (packedPaletteRows 12 0x6c0155042a811330099203c8822090703096802304258112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0857672a701549b47539a419858915b093b28ab321213043270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063a348b94250964b59b6378248791785607a598b811223023140, (packedPaletteRows 12 0x5c0835021a8051280a920548816220710248282c0c258206c02)) [(0x9700358674280a5466394a58248791785605b397b811223623140, (packedPaletteRows 8 0x9c404e0827008f410a9105448118114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a896a24901348356a489589b1615870ab865b9423213016240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x15a420696587324987a8a759013941a078294478b621335035210 (packedPaletteRows 7 0xe8022820d280289034241a108f048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x048318596a2570a93773968424a96791805468a123512621530, exclude, color 0x97b095780253b3461678945845792853b03a765416921021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x164970939a6058a28a43256879b51a4859056a248732112016430 (packedPaletteRows 12 0x7a803cc012500f12078843c411e204709038285c120e0615014) [exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, color 0x01b32894865a4096a43ba1875884ab60a946b65213552012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa63b02a49751083b49845867892b5289b7053b797514521012340 (packedPaletteRows 16 0xad0056202b0815820ac0456012b004d5006a0435008e500722098481421060857030) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a751a98442903984249875a8147ab791806a8535636512021340 (packedPaletteRows 10 0x2f008541079201c882e208d102b8425c110a0617014) [exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x57a50a18796624738754083a1923468869407645941322102a530,
    color 0x500936818462a50478a983574672a497560a36986511223723140,
    color 0x54366795a57438089a2207a8156450a3476723899812142016350,
    color 0x45289174839a960671a83745749621a86593265856012a3023140,
    color 0xa95467822384270640641a858563930a6577a5969811231053240,
    color 0x846392a438a534178175064959268257968a69177a01321052340,
    color 0x4567047253846a281908a4167395a2986055a1978612331039240,
    color 0x24535485719a238679603a8261a83a769044a8957206112914530,
    color 0x3953616844280915a7a849562457917856086a97a501223723140,
    color 0x74109658a0a832934428a765a658781735097a526534612021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1216 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1216] treecertify1060_1216 (by decide +kernel)

private def treecertify1060_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x27438b374156079a488ab51a8b649b6a2a69565b5601221021340, (packedPaletteRows 20 0x9c043d201e820f40839401c900e440114098845c412a1092c4046044ac025440694034903a301d090e842)) [(0x1744bb8a328906953489362396a7a365194585ab6502112012430, (packedPaletteRows 20 0x7e003d201e880f408491004502e2417110b8845c4122060eb00754032902d440e94074843a301d090c842)), (0x1a92a74597130364956598841a274276a3a68b875603261021340, (packedPaletteRows 20 0x1c0145041e600114078824424261097042b6405b10258116b0075405a9029441694044905a422d1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a2b894a73547490a896358793a3a9688646565201721021430, color 0x24a53704983767984a91509a254456895037a65112662012340, color 0x16772038ab54a836734bab51885a7b4b8598456201261021430, exclude, exclude, color 0x02b51349763a847487b798b06923658052a9b6513512b023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a4b5878593701946b590864594b28620b3716aa713421012350, (packedPaletteRows 16 0x9c0415201e8811280b8902c421e181108478243c10959014c0885804a90212084884)) [(0x817257b332a8a367044650b8656a5485067b2b619412341012380, (packedPaletteRows 24 0x8e0054902a280f12078883c42161095050a8225410a59012c4076044ac0155012a4094a04a422520928c094424a12250886842)), (0x3b985064124758a176465269807b813608547a4b9a12332032410, (packedPaletteRows 16 0x7c040d201688174107a044488160a0b04858214b20258812c0875403a50192110842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x741a880746523816a56a75036a190a47566b4b5122332037410, exclude, color 0x21854618b27359874465672509a58171a879ba3014332092450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3705a98ba268417465a46305268a1476b56758b0132231237a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x274409511a978390467a8a96427538a65b375a050612132532140, (packedPaletteRows 24 0xbc0245101e811124049104c482a2213108988244302e109105088225c052d9016c1046045ac02d5016a20b4905a442d2116890)) [(0x384407511a97279b497bab9043a568295a2650750613123523140, (packedPaletteRows 17 0x178108a40451022820d40849103c422e120d048b80a5320118100b00a5405a88212116884))] [exclude, exclude, color 0x0124369246a83549a9835680371357267509b97815421012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x680a1903a67345473524a380993567057486b58124152926130, exclude, exclude, color 0x47b037a266350ba6b92a01395934b789674b505112142942630, color 0xa54601268075b34576239576ab73a46b75a0979312142042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21009a469a6337a948375b63750a6783550794567812412512430, (packedPaletteRows 21 0x58802c084d202e8203408891044482e2215108a8825c242e0a11030b80a53202d8108b00b5404a882d2416908)) [(0x81b30635927a5a4b3a679290a473ba37974b64560412512612530, (packedPaletteRows 19 0x47002340119008c4046082302118088c014d2006811328068842c3026108ec80960802c01d440e908)), (0xa148b793385608749534a6230a59279639548456b61271a012430, (packedPaletteRows 14 0x2b80158026a080d0222600b2207888340c1a0292b00b5405a88012204890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213856a739840734aa468784025946590378ab795612512012340, (packedPaletteRows 17 0x17802a91034501a220d104b8213c0c259016c10a5802aa02d4416920b4885a412d1216884)) [(0x6ba8b347783a28964a5395270ba846507893193b1911442027360, (packedPaletteRows 18 0x1b400d8806c1036040300854405a085d022a240b090582804110a084b01426085ac0154400910)), (0x825ab36773450739857181280956465b041676929a11342024380, (packedPaletteRows 14 0x234015300a94054902a4417104b8425c112e0288c8065805aa02d4408904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3b00b67a93668048912619a57a9b8a3b7071494128231723860, exclude, color 0x56742068697385b474859837206509857bab9b3214113012460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9073024493b07886b967a8b944651a6340b8aab213712812390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76046589139728036a93734056b23490564788459a11221524730, (packedPaletteRows 17 0xfc00bc043e009a811522058902c422e0915030b64042c02d5016a20849042422d2096884)) [(0x1a79803672653578489a4285a66a371b498a74565602112012430, (packedPaletteRows 15 0x5e0126500724008821c302e1097044b80a5b202d8106b00b5405a880d2414908)), (0x1793a439ab3724ba8876bb681392b7608697a6595601221021430, (packedPaletteRows 13 0x9900aa403d0412600724089102448022097014454022880d2108884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0394883b74a9b7057a357a92b54aa1736556365141229021340, exclude, exclude, exclude, color 0x86a3564135a24038796897ab235a507468ab997011221825630, exclude, color 0x2785037963806a17383605464a53056478ab88a411221425730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8493427a9864037a8903854359a250648716927615221015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb74971386a3308a4929454a9082b581970657a6b8212312071340, (packedPaletteRows 15 0x5f002f40179005c04352016810d280686024240e084ac1046043a88152414910)) [(0x26a03a953ba170b389518b4906a7783b286954655011224824130, (packedPaletteRows 19 0x5e041a880d408991054481e211510438485c0c22028ec404608530225600ea4035103a50112212908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x81aa52839624890a5347058399b416065769bb6413213051240, exclude, color 0x9486538573097a86a52460987a71940765ba57b112312062340, exclude, color 0x2675b097b8a18594b638479058b542057616b59413223023140, exclude, color 0x31094947627a18a5464b80359765845706b790a213213653240, exclude, color 0x82491089a3046a382ab675b29b39a57b9065b56314512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95386104a9b2a49366ba9086547265b348507458b81a221021360, (packedPaletteRows 15 0x3e022700938027a0444a022440f10838423c121d880eb0075203a881d280e920)) [(0x0837439564a28ab45a768b607442ba61a73059535611228021340, (packedPaletteRows 17 0x114808a081cc01e5007120b8883421260855030b80a5b02256016a4094a04a48252112904)), (0x428a330b8690796a57956957ba1ab82629a80b535611327021340, (packedPaletteRows 12 0x4e0026801320098404c1026022f0051280680a3b10298116b00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x34b65a72540386897b09451ba79294067a76921121231034650, color 0x2539a04a4646937b6b750765479ba2450885ab7311221021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085731794752684a94634259086a489980657b275613162023140, (packedPaletteRows 17 0x178028a400cc01e441512038485c10aa0607014b6082b022d6016a2074905a441d2116904)) [(0x0977a1844852495a5873450ab96b29882a907b975613123023140, (packedPaletteRows 11 0x1e041a8103300794034420e120d048880a3b02212216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08a797445b348a9b18249ba056375959b8a8556112332032140, exclude, color 0x0931729a453a4664ab8570379ba525097aba956417123032140, exclude, color 0x495123a7342787b630a4982a87942a589769a56018153023140, exclude, color 0x0878149357b79a262348b07692b8720895ab256413163023140, exclude, exclude, exclude, color 0x08b27399468740647b5472949b56176b502a956311283023140, color 0x39740a96b5a61b25253b47997a45821790a8256417663023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x473b9a51a6702467398ab81935a63756858b72656501241041230, (packedPaletteRows 15 0x5e801304098088a085ca0262411110a8840414299016c10b6044aa0094810a20)) [(0x8175697a3490ab34672a649ab725b46a935702b56513912021340, (packedPaletteRows 15 0x47002340118800c2046082302118088c010d2006810b30008a0542112060ec08))] [exclude, exclude, exclude, exclude, exclude, color 0x815a9ba28402474975734a98bb498a2b9037565b12a13031240, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x859637a36421854758973680a42a5961a57b6ba101223023190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x395b407127540615a7b9428469716a35a8490a7b8912332032510, (packedPaletteRows 10 0x69013408b9805ca01209090426620430419500ca20)) [(0x218a307876490a651798434962816535689704abb512352032710, (packedPaletteRows 12 0xa98054a026481522098a02c21260909042764023042d5012a20)), (0x846530865a412895797a43a7620575a207834a94b412116036850, (packedPaletteRows 13 0x118208c011d0412811312018601c0c2d9016c40b6085aa0094806a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87462aa19330694845869362a9570a9458b7a56138251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2094083681a06787647345981524687420a5949113923523610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b1346a189523894aa9b89ab568269b0574684b75605221021430, (packedPaletteRows 14 0x1f800fa007c403e081f010730039401c88061201044980a1b10215008a20)) [(0x624809a73a5419378586b386091a63b058467b9aab25112712530, (packedPaletteRows 15 0x3e201b00454803a084cc012480914098840441120a0904848211c0c0d9008c08)), (0x8106a4073b8293476ab39385049243a068457548b516221721630, (packedPaletteRows 12 0x7c4046082301034809a0434882a2415030962052a0254816a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x695483975827437a9b3a1952345a057468a8541106221028630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x215830737ab604a58a59a76518589427689304b9b913221027350, (packedPaletteRows 12 0x4c010d201a880d240988834301a090d04298182310218108a80)) [(0x2b774406a48a3018b9a098624738a9786719a1565012332632140, (packedPaletteRows 11 0x5f002e821740879404c882a2809108a82104051d9012c10))] [color 0x3954075248a751298406725ba843178a4978969012332a38150, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x354a293882056a461698745a589797361068970017234143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82743ba523b1b5aab643902748614930584769487a05112812530, (packedPaletteRows 13 0x118806c0435020e220d108b882341226084703066404b041d8106a20)) [(0x2833a0441a97b68a8b7176ab49b47629b86a06535691221021340, (packedPaletteRows 14 0x1290114108a041cc00e500f24039105c421e180f04478211b20118110a20))] [exclude, color 0x795619268b154b533206849b9743068475516a8302172472130, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06379a13865a42878a45926a591861873028659743512021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7056189821aa3807645249075636a4990a518ba45912332432160, (packedPaletteRows 13 0xfc007c043e011f004d30089404c212a0a17042b6405b102d820ac08)) [(0x150ba7929a6349a6b8b72b430a9a1376804194650532712412630, (packedPaletteRows 9 0xb4803a202d04168111120a8823c24220616c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1a54059ab880737b37495a88b93152879064509232114714230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x13aa04329878063b769934a578586717586904656022114514230 (packedPaletteRows 14 0x2f04134103a0404c02a5015220b8902c420a1091042b8184b202d8214c08) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x938a5324860561a710647a837a980a897378956422551013240, color 0x05494a82675476818963a05524732709843bab3112376062150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8504ab6372a3b546539039158a92b37148607b697914225a21430, (packedPaletteRows 9 0x11c008c104602230049220088854422a208d030)) [(0x7a8510736842659254603984174679a924506b976b13123023580, (packedPaletteRows 12 0xae003e012a90154104a0444900621110c088245c10918810c08))] [exclude, color 0x06a378b325794a984a7b8054281613078a89356415225021340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5630a90453978b93187b36536b5a4765809a2b9721241041230, exclude, exclude, color 0x6552868a470613477049215479a80a459892aa9311632032670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9648423891b9a3556383275609a7398057468ba77802112512430, (packedPaletteRows 9 0x38409c024e009a810914048905442060908c40)) [(0xa758938261347096b5802b3587b137640b75627a5646112012430, (packedPaletteRows 16 0xae0056202b0415810ac0456010e501312098884c42262089084b824432025820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09477a3284b39760564abb2a5647a4b15678083a5612312012340 (packedPaletteRows 7 0x5e0426901341078841c30060897014) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0ab95334273806875a6ab7814245128b70b8956416326012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0298657429373a408391a12798a1685879a60ba15643552012340 (packedPaletteRows 8 0xbc013d101a600d12068883c121e0843014) [exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x693b1857326b09784547b89294658793455a704103221521360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a483728936096a1458704b586b59a46307599a25615231013240 (packedPaletteRows 12 0x2c405e0222900f410ba0424c012500710888423c142e0903030) [reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x359445876826a03163a6071549284970a7498a91b713225025360 (packedPaletteRows 8 0x3c0245101e500322048903444221811042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8a543096537094872276872648194396a985a605a612132013540,
    color 0x13896a772a4319a06a758287534995438497a4655402612012630,
    color 0xa39764826540895374539524091765430786a89a7a12162012340,
    color 0x4736a45635710a4389a8660957713890574688975822112012430,
    color 0x5a943976283031a8765286095475469804567a744612312012390,
    color 0x463a87021397526647318a64359254875a840539a901221851760,
    color 0x94a930857026453853473864192837957968046a6a11221027530,
    color 0x9346561582a6934843718a490672485396a85a575701221021340,
    color 0x6493212a6263957785631578095a78447058685aa901241841230,
    color 0x68407a78904915339a8815a4769a7287392a01565623125012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1282 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1282] treecertify1060_1282 (by decide +kernel)

private def treecertify1060_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x27448b9731a90a86349ba68546276791a87a39855601312021340, (packedPaletteRows 19 0x17000b04058027a403d00ae6007280491004502e2217104b881440c15600aa8055102a4829090a842)) [(0x3697842aa4250143899a672753a81568967b7a655603112012430, (packedPaletteRows 26 0xf04178026a085d0092600f28099100450122409104488144212e0853030b6405b10258056b0045405a902d4416940b4901240ad1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73294037258bab89489264a875b617baab75256104513013240, color 0x9472a036789545893ab946a52b7558673287686102113012490, color 0x271b8943a389736048945485a4655a293a96865102621012340, exclude, color 0x745533802390194a686b57654b4724839b61869102126872350, color 0x0473891545b264b591781067b2a8b48076b8565133226023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x163a74b3845290a278a8b9754a58981bb985356401512021340, exclude, exclude, exclude, exclude, color 0x3a94087416558938263635879a76167479b4a56201512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214a5583635830874a89707645b964602987a6919712321012350, (packedPaletteRows 20 0xbc0454c01a501522058905c120e0856c80b6202300ad6016a80b5205a502d2090902b4605a212d0896842)) [(0x5149347b685782610324507645b9a7092483b8a9a612326017350, (packedPaletteRows 17 0xba005c040d00a65011240991044500e2051048a64023008d6010a8074815221290916842)), (0x3b916a548b576829014b90864572b208937573ba9a11625027310, (packedPaletteRows 22 0xf40079003c405d042a6011280a89054442a208d0c068243410918808c02458032a021480e902b4422212110888842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x86476a3b3958293062540764557b0728ba1584511232a01a360, exclude, color 0x14276038693505b4884bb945469871303a869b7251612021350, color 0x0275841a483329405a95869ba9a668b079a6865133412021430, color 0x6a189406a52239a1b95a6503580486575b894b8122331036420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47938072a3884977a308546b5a3269075b943a9112421012380, color 0x24977a653305486a540617989256047a6175a48133221021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27856093a4513a7686387879430a9a2b0a7514651511224024630, (packedPaletteRows 20 0xbc021d10128055280591044442e209708438245c11220288c80b6084ac0195016a2094905a44252096890)) [(0x23aa6097635957b38b718748a1039828067a94651511224024630, (packedPaletteRows 21 0x178204a0154a0164815220b89024409a180b05058242c112e0614c8046081aa019441292044885a41111216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7a55994ba830ba342375027588b9310976b9a46121442021350, exclude, exclude, exclude, exclude, exclude, color 0x93b164723a998662388043ba778ba76829465ba012124014630, exclude, exclude, exclude, color 0xb605a534b283b994a83671805825185a49456a9013226126430, exclude, color 0x3b581098457286799a3654a38b25768109465a9013224124630, exclude, color 0x5216048a7973a528a37349b01b96a078b646567311524024530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13447083b2697ba949a62a9245678b15670659722635112015340, (packedPaletteRows 17 0x19003a403d102a8207402b9402488022815110a8485c211e091501485804248212210902)) [(0x019548a2423896a0ba79b73a5948b8527a03b7986514513013240, (packedPaletteRows 15 0x2ca022208710278483c14260904c80b60132c0195008a2064901a4419204c890)), (0x018b77a632544b20894825398b67a692570897356514613013240, (packedPaletteRows 16 0xbd001d202e601322078a04c48120a15048581813200d8214b00a4905244252056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x45632a19896845297b07283649b2735b83b6965104158023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05971599625301832a3476859b1967a02a6b7ab424113036240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x289b80493b767246aa17867ba59254578109a4581631612025430, (packedPaletteRows 16 0xc8016008e9011410b9801ca02e481522008a01c2412108f04296405300912416884)) [(0x39548806ab620ab49729129ba35656a9180b48361612413053420, (packedPaletteRows 21 0x7c007c104d0092500f220789044442e204505078183b201d820ac0275803aa021440e91074823a409d120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02834417642785576b9562b08b89036aa35646a123115083420, exclude, color 0x2a4878395243967869a41072a484a7597389a56015152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x123a054783b68a897b27a35b659461706b879a6431512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8635496aab821a84329633405871b0584674a5b9b722113015620, (packedPaletteRows 19 0x46020300918026a403500966013110988254242a108f04808225b200d8056a8045102a41192056884)) [(0x17894368a2568a593672524a934a105746859647b302113014620, (packedPaletteRows 19 0x3d201e8215280991004410e20510c0a8424412220850c8086015ac02d500ea20b4905a412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1036290482374539ab37458a588457265698a9b206119816230, color 0x8295b7446134a7937a376981a9719b80a48b665023612021430, exclude, color 0x13976349682487246547059a51507468786958a022113513620, exclude, exclude, exclude, exclude, color 0x015b968198430723ab3a5b68a6741690a864565423512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043b7194528827a0ba62838a564774527609a8236516513031240, (packedPaletteRows 19 0x5e80129013402b9802ca02e441512088244411260847030b6085b00a5600ca2094a04a48252214902)) [(0x43a8758ab8412b907a5b970935482ba0756937b86914223023140, (packedPaletteRows 19 0x26080e900344059800c9006280b102b8480c109e060cc40a608330099600ca405510325019240c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5782607465347ba98181a94053b596a7641a94a122331032680, exclude, color 0x3b4698241a9074a32a87a6348595186075a3287126513051240, color 0x47829a7a4b32b549b5a9398a49b8560787a2616011213037240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x481370ba7907248b29a32a89bb5369a08ab4656311472021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65443a97b792768043a680865482a10483778b599511225021360, (packedPaletteRows 17 0xd8085a4054c02e5007120a88854412a20570c0b84223008d6016a40a5105a50252412904)) [(0x9a813354759841a035671076544b62094786a479b712325082310, (packedPaletteRows 15 0x4f002704138082c0255202a820d40289201c408a10910488821430099440a902)), (0x76a96803458349b16ab7508654b97284307537981512125072360, (packedPaletteRows 13 0x58044a401d10125013220889014212a0608c4036012290194416920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2b89a3683bba19148730469752405687a698759011223423810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0829a7544682b68a97618a0b72b3537a506645ba5611432023410, (packedPaletteRows 16 0xbc044500a6601328099201c411e204708428210c0c09804ab00b5102a48152216902)) [(0x0837917b4952b40a569346579b6ba926b50ba5365614123023140, (packedPaletteRows 20 0x8e0045200a88114108a010cc01e480f220a8900c408e1205048a8185300a16010a20749042441d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a7256648794034191726bb9542b9809864356311553032410, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3b5280148b0a47146b712859a3824ab06948556a12335032410, exclude, color 0x493752ba567417a520a87b689a3a7b85b824556011432032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x653a7042a813049a79438857391a186729480465b912125052430, (packedPaletteRows 14 0x1b400d8806c1036041b008f10438601c120d9016c40b6085aa02d480ea20)) [(0x58936b772511349689a5304a937667a2b5908465a812124042130, (packedPaletteRows 12 0xc082e021e9011402b9805c502e240111078421b10195014a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xb58a08971ba3795894104652734b827a09794452123310318b0, color 0x9708352359632857b614806738b9658419465a2014227174530, color 0x46360784709542924839857a6a582a69108a6571127230a3140, exclude, exclude, color 0x39a45895a66289048a540783626708635474a47113221021590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023769565b4194208a483485b97681a5760b79833a27113015240, (packedPaletteRows 13 0x178022a401500a6600f220989024442e085503036401b04254816a20)) [(0x16389064b95a0b4729a24374b695b415760267357525113013240, (packedPaletteRows 21 0x11a00aa201500a26011280892044882a2813120a8601c242a0a15048a82254108d9010c4086084300ad5014a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0374a31b45928a038ab465a73375476058b7465216512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8295a94a34b0b173647953679a165716940b457a652ab12012430, (packedPaletteRows 19 0x47002340118800c2046082301118048c0115200e82054025940045026205508438181b20258046a80)) [(0x0725496613a4a970b37b8b672aa5318a96026b488931412021430, (packedPaletteRows 13 0xf40259802ca016480722098904c40921817014a6205b00915016a20))] [exclude, color 0x789b17a8753a9163a425649916068457543a845202113037a20, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x978a20757a6231854493046298ba61589078694a6412613037520 (packedPaletteRows 16 0x9c042d200e820f402a9802ca0124403084b8241c0c219006c40b6085b00ad5016a40) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9b8467a29531947a64528795b615a7802a79587014612062340, exclude, color 0x6b8a081b5424574ba71630529a80769495a4154313221026830, exclude, exclude, exclude, exclude, color 0x0239765897a8039aa389265865418690276a465143712012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x1495379354276a6808a62377a1b75649a634585202113019420,
    color 0x16373a97841ab987075823645624987aa281958602143042160,
    color 0x3097b4a453176878b525b873a619867b404655b203112812430,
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
    color 0x796576284875a3804536a4149672835a962a1102523034710,
    color 0x14326728a9397483597a59aa5740868295068043112512430,
    color 0x38547c72465574ca387672c0416b568c51961106223023470,
    color 0x27734ac89a5a187987c5591165870c5894b8430c413013420,
    color 0x20b53486734897148a751995b694c70465871302521912430,
    color 0x8936751a8532643357687a8148970a5742b74201512021430,
    color 0x164a879257382c3752a6356964c8058c74b94301712061430,
    color 0x746372459513867a9a16959a60961a76548513024250a2430,
    color 0xc4823349a7a9c9a54a754cbc1675059783851205312012340,
    color 0x9a96523647468348a59716508493a4a729851203132012460,
    color 0x49437596aac6254027566297694182a964bc1305213013450,
    color 0x4379a7559832368076458617a3468a4862681205112027350,
    color 0x17b28b33ca46183a861797b0267898b647564302421012430],
    color 0xb487a376029392a823579a63a5195a6065a9756146712021430,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xb575978264236965739614a64b014758384b149101223037560,
    color 0xb965896318291a623486759a7b291a6052b3878404513053240,
    color 0x809436b6243a57a87654981a2b635490ba87545101228b26310,
    color 0x2313a4969ab3598b7569b83b761658708ab6468408412012430,
    color 0x39064b6a43174895a752a9736a19785960465b7203112512430,
    color 0x0a46ab2153927469a7827b55b6176b5075b4a82331412091430,
    color 0x2497a6316a457934582947a4a9137860b6a5265801512021340,
    color 0x5827499a32487b58019b75a9a7a47b928271a63105331021450,
    color 0x74a3963a5423186784058367182a487169654b6101225025430,
    color 0x86672a942517b3483b5297846b5a67507ab36ab304112012340,
    color 0x925774a54936a7496263a529b5068147b47922a103512061430,
    color 0xa443893726197869b406537b1a057468986b476203112812430,
    color 0x689a52a534496756270365476a04891a39a7282104213713950,
    color 0xb84753657563a287837a4263a905678926a846b101412021530,
    color 0xb124479687a3648a9628a475911578607283ba8306312012340,
    color 0xab743478943ab15863ba287156475b108a52756203a12012430],
    shareMany (0x270a630874331a789ba091ba464569b72081a8955842321912340, (packedPaletteRows 10 0x1b200f4107a0134c022500d10468811c1099900cc02)) [(0x2709073694831958ab91a8654745686ab09a36575842321a12340, (packedPaletteRows 13 0x58802c023d2006820130069405c480222070c018180b10018216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x75003b2a4919786a19b854745692570aab795b6342321a12340, exclude, exclude, exclude, exclude, color 0x7a509726543649a630817b46b842ab06956ba84112923037a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08aa1487b54240168ba3276859596b57a80472ba9633112027430, (packedPaletteRows 10 0x72011402794034880e121704438185c052d9014c10)) [(0x127ab086835047b427334867599565b91a0765a88a31614041230, (packedPaletteRows 14 0x2701054802a201500ae600d280a9105c482e220b104b8814c12259012c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x48a8372943069b7a8406789b7392084b165b765312126012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24751078b09863473463864a756baa48250b53919a12123052170, (packedPaletteRows 9 0xd8084a0154412e2047090b8214b1019820ac02)) [(0x8945357a802a64b17467a306152b860879443b97b611223023910, (packedPaletteRows 8 0x9e0046082302118029a403d04164815084))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x28a4a49108573748789b23616a4078655b26465033112712430, exclude, exclude, color 0x08593743b64972453ab1706a71640a791648a892161230234b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0536891282a890647b2a2674b9754189b30369b7b941a120a1340, (packedPaletteRows 10 0x16900b4405a082d009a441112088881c408a0846c80)) [(0x32ba4b2a601897469b8579283a1568459a0784a59a03112512430, (packedPaletteRows 12 0x3c401e0802880540248905c3016121708458185b1019820cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b9b248a69417a3083869738529a8165a7b404656923112012430 (packedPaletteRows 7 0x2e012e880f410a9403c2416108f030) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x378a09a607856424b886745294b95178b09ba65125612021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07943ab1286294503a63556ba26588145b047b26b831912091430 (packedPaletteRows 5 0xf4802a205488222091014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xab34208872b075349a392ab5471566379807b36a5614512012340 (packedPaletteRows 13 0x159008c4056022b00914809a083d00a6220510288483421260a0d014) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x019578a4832740aa9b624a975861b871690ba9565634512021340 (packedPaletteRows 12 0xbc0115042e804f30099401c900e280f12078811c110e0845030) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9753286642939870545870654a1372aa098676548a13124012930,
    color 0x3a744026329019a845689954387a1866750a98728725113013240,
    color 0x8925a04741642789337a603a826955618076857a9a12413051420,
    color 0x172a463895731980494588a3575367852a9a24976502661012430,
    color 0x5837905a5182471896406974a5625791308834a64a13224023150,
    color 0x866295a213874255436475863a3a9184a6079438a301217071250,
    color 0xa56970875829763563a37154092840396589461a4a13221021670,
    color 0xa9785134646823a953852348763758167092a6796401214021a30,
    color 0x189272359806137a1860698a477a95708a1397a56544326012340,
    color 0x730a93756109a849486497286a615a85930856375624112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1288 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1288] treecertify1060_1288 (by decide +kernel)

private def treecertify1060_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a948b7991460325487438657935716167b8a6595603512021430, (packedPaletteRows 24 0xbc8016080b0055480aa205502228057300791004502e2417108b8814c211a0602c8096045b009d6016a80b5103a408d1814842)) [(0x2793ab46873901a79b13454567651a49365ab6735602b12012340, (packedPaletteRows 24 0x2c401600a2900f408b98044a002281710888602424221090c4056044300a16014a808520428821281092084844240a10910842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x329b7408a2636a45b781a07868a1b3598045665113426012430, color 0x285a7308492331978145667589a724957895656014326012340, color 0x289b7a03734a634b84a15057845658b93817565112662012340, color 0x4791a38b5ba231864a635679287a20758769b65012456012430, exclude, exclude, exclude, exclude, color 0x4b78236a53b205387694776921a65496382ab56014a57021340, exclude, exclude, exclude, exclude, color 0x0596248482bba75137a760b97b568079a27b465313452012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a75376b638109b5a83b546625940342879b1a3a910621412350, (packedPaletteRows 16 0x4c015d201e500f2407910444816121708486044300955000a4074a012421d2050844)) [(0x0a73492b265913b7044a75768b2a97a4b50b916a6513621012430, (packedPaletteRows 25 0x11808aa4045020e5007220989044422620850848824432021880ec08760142c0195010a4084a012412120468c084421a12210890842)), (0x014657a3326a483b09b8685a91856a9b81027a855632512012430, (packedPaletteRows 17 0x134087980249012280f12078843c41121809044482123202d8108c02b520524225208e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x4721927b5b833985435a29ab87809715a814b65013472012430, exclude, exclude, exclude, color 0x3a6714a48132048759480765b8938a06b172a65123552021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79304189437286935a458176289b5b780956406130221521430, exclude, color 0x28869376b7540537b8546a5b27304287473b90a110621412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379148039237a8654458a086736a573b7480a2a95612152012430, (packedPaletteRows 21 0x178046a043d00a6501524068845c412220530c098484c212e0897014b6404b022d6016a80b5105a482d2116890)) [(0x2548a6743587039a4a9b898173b3712109a8b4657b10225125430, (packedPaletteRows 19 0x36402e810d300394004901a280d12068843441261217048a81832a019440e92034843a4115120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x3278019a761bb563a83ba599582a6b029846554013521982630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0249136568797583a767a4882396782b09465ab310524142530, exclude, exclude, exclude, exclude, exclude, color 0x257b1063674a4853898a5619728368a120465a9013425127430, color 0x795a6416928037a379354988257a908a4746508110226426130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1468705a98b3a26b464537269bb974156703a5782b38112017340, (packedPaletteRows 17 0x19009a4055100e8053280891004502a180b084a828541216028cc0866012288152104890)) [(0x01b5684942639370ba7437a549b94563b70239656512512012340, (packedPaletteRows 17 0x119001a0444c02a44111408890444222209110298604320218110c02854032881d2410890)), (0x2748b6a3b89413796436b0574891b4a3856a967b5602112012340, (packedPaletteRows 14 0x1f80058802c013d022a805124068845c240e1090c80a58052481d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0149539ba28387a6b63177890b465ba0631273895612562012340, (packedPaletteRows 15 0x5e012a900340289204c8812210f09088223c05119016c02b5802aa0252412904)) [(0x01738837b2849450a6ab4a47b846579a380253675612512012340, (packedPaletteRows 19 0x5e202e901344039201c8826281110888814c302e10930509821340c2d8054a2034904a412d2052884)), (0x82573b793a7554038a981129a54650481979b8a76010342142350, (packedPaletteRows 19 0x46040a9005402b9803c882e2817120b8845c41299016c02658032a019440c9206482324089120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3145723920a495a8742746947a90678a8a65356618312012340, exclude, exclude, color 0x3570824a7b59a8745a6169158516a207487960b210423132450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b49657413ab69a35795a3768b392056478a15b44a01221021530, (packedPaletteRows 20 0x8c0435102281132807910444202208d0c0682434108e0610c80460443009d6006a80851042481d210e902)) [(0x2a847563137973ba8648b3678a94205746891b84b901221021530, (packedPaletteRows 17 0x15480aa012cc01a440b1405890044116204f04878211c0c2d804cb00b490324219204a884))] [exclude, exclude, color 0x094877442831650b3865567a1538b54029a8765632112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4397221874b5a042685bb848a16b05679657805130213631240, color 0x62405371a588136751986487b57046b5b385aab120342624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06a7348293690a18b7876928b57358b0ab19756412431013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09314893367782a04a75b2a5b365b73b450427595611882021430, (packedPaletteRows 14 0x2690134084a0154481a210f05068243c110a060ac0895802288252412908)) [(0x0a3b449776a28b354376a9a30215739607b824b65611952021430, (packedPaletteRows 19 0x5e800a88154088a015ca02e4409120488244409e120d01486202b02098052b0085202288212812902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa23047b5460984987a3957bb179541a857a83851205231324b0, exclude, exclude, exclude, exclude, color 0x21a8346547870a96484589aa761407567b85660310312521340, exclude, color 0x98a41274793948b8a535ba4ab49706575738b70210213531240, exclude, color 0x01b5469b82361793464789b7968457063875ab6210213835240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x396a568b2760b17a3b73956474a258239474a8191010521452360, (packedPaletteRows 20 0x3e001e008a9013408a94004902a440d12068842440a21081044b81844052d880cc08858042501d2408908)) [(0x3877a15693520584ba8b3b9652a8649a738641ba0610221421350, (packedPaletteRows 19 0x1e800f00514806a013cc026500f240791024212a060901476203b021d8040a40b5102a48252096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x024a74696535679b4569a357ba59a40b71824ba120332132460, exclude, color 0x57207389a53916a48a31654489574307a637810210621462350, exclude, exclude, color 0x71386896730259927356424678a92437358170a410521451360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x378a1539b50967a8b4b49726984976b8649b306510221421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092841ba46524b0a7157ab68b318a384750695785613b26023410, (packedPaletteRows 14 0x2690134409a0444a01a2047084782814120a0884c0856012288152412902)) [(0x0947915b4623ba0a8568a961b35a92b954062a455612336032410, (packedPaletteRows 17 0xfa009a010cc012500f24079100c42221211050880a3b021d8050a2074903a421d208e902))] [exclude, exclude, exclude, exclude, exclude, color 0x0621798643a0b5982975387a56389570a372956411482032410, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x072849a49b3a6098162b67a63b74a8b0a762956114332032140, exclude, color 0x29a6068b2936744578a964387a8ba704a712809110332432160, color 0x475132882aa6a89720673973a53a57986981356019152032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95476241273803a766ab335a19b38a2086497465a710225194630, (packedPaletteRows 19 0x4f002740138085a405d0222480f22088a05c4222180308488285c12220856c80b6202302014816a20)) [(0x049976a341825b3898a4718702a3857720a49b7a5613551021430, (packedPaletteRows 16 0x2a20550212804d30029204c881a280d120688434410a0905042b6204b022d5016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2565479838a6058346907156a357078a96a7b7b112132032850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a458a248b194703a73b9ba2461b4a5760b29787635112015340, (packedPaletteRows 16 0x2a4035020e80513008890344226120b084b8214c0c260290c8026012aa0254810a20)) [(0x24b8a061385703ba4583b9462aa71863750b6a386515612021340, (packedPaletteRows 20 0x2e0016082702058027a2025021e480f14098483c141e0853030980a4b2025880ec0896014aa0254812a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x20b53a736b5a19b4458150696a734987a7496b9102332712450, exclude, color 0x4735a78432b69a57460654391528875a6a85729101223031740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1239584786205a438b7674982b7668719a936a70610312421350, (packedPaletteRows 17 0x15c00ac4056082e811340239802c48262049084b82414109a028ac4026012aa001480aa20)) [(0xa258936547b074a83784bb291a4659071b5138296b103721a2340, (packedPaletteRows 10 0x2b8015804ac0115200e600b28009204c41158052a20))] [exclude, exclude, exclude, exclude, exclude, color 0x0848572974930b62a835867b7a169780a9b4297132412061430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x319859a637273198b3b09a14656a789457b4824012562056310, color 0x81936b34b80256a9a825a494ab9041787b293a7510312421350, exclude, exclude, exclude, exclude, exclude, color 0x75935728364837b6591059746539b1686b7818a012442142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7b1508539428574646607b5b2659879b04394619413223023150, (packedPaletteRows 17 0x15c00ad0056202b080d810ac0456012b004f4087a010ca02e2111084680a4310198116c02)) [(0x6a3722a89765049624538516b567a0451871a5379710243143260, (packedPaletteRows 14 0x2f0111480ba0444a01e441710828811c242e0906c80b6205b00ad5000a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2948871b63519a461067539a7b7654085a6b4a5012332732410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a63a4526818534b7536948b137a058467245b79702112012530, (packedPaletteRows 16 0x8c0446009e9017408698034882a2415104a8815c120e0601014a6404b02118046a20)) [(0x274b01656939b5a68a9318458a352058467a95b84b30221821630, (packedPaletteRows 18 0x1f800f4807a203d021e805728099205c88062053050982404110e060cc80460423009d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x268a39bb7a94013787a052689178a1a03978356b5644b16012340, (packedPaletteRows 13 0x5c002c805e200b01058042c01352026810712048605c24120906c02)) [(0x83269032365071a84ba19756457267a6930a18795644521012340, (packedPaletteRows 14 0x2310118108c0446010e805330098904c420a1083030b6405b102d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa470368584951269507a429387357a089185676122134043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218b604a4724a8995a787b647a4b10196ba395a75632318012340, (packedPaletteRows 14 0xb01058042c0134c026440d12068841c40a2120104488180405219010c02)) [(0x182430a97b66458a4987a203b536a097ab628ab95639112012430, (packedPaletteRows 11 0xe021a8811408498024a00a204f05068213c0c1d900ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4706138b39ab8738799314a26943705468a79b91202b1a21730, exclude, exclude, color 0x0592ab34594a347541b7676a9b8765096b713a9120251671240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9b7074336632a84a549167582b859821504584674010326521390 (packedPaletteRows 14 0x2780158209c085d202e881740279803c481e210f1048842540c1d8114c02) [exclude, exclude, color 0x45076b376534257987523b365818067ba924b9b011462321450, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x7b6527893a7504134b4058664104869b958aba8211523032910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4ab8597133257086849105972378a057468719a4b963221021430 (packedPaletteRows 12 0x4e00552026500b12058842c40a6108d030b6405b102d8116c02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x0395a71b4263a979a3865021476538067aa9b65214572021340, color 0x0548a17524897369ab9ab03256b704a518ba55b331221021430, color 0x07512416ab03417a3576878361a6b870b268569832512052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x023594b614889a4037b9346758ba962a285b01565831621021340 (packedPaletteRows 13 0xf8208a205d021a500f22078904c4126205508488244410920615014) [exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x43a0671680b934a958158677892553972091a62274621051340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x369b1074a73a2b84978a62780b853058176b42965613412021430 (packedPaletteRows 13 0x13a003c1035202a8809280991054502e2055050a82454112a0845030) [reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1892754a4b36a094ab3305b6296b108924ab74655632115012430 (packedPaletteRows 13 0x178028a40450222804f30069204c881e280f12078843c411a180d044) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79081422762b57a4365a6b875b76330869585694ba10231431270 (packedPaletteRows 6 0x16811140209200c40920615014) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x89087239526a759636a7134a89437912687016545010425142630,
    color 0x7947a39184a8236599654546072a86475a831a876501221021340,
    share 0x7256b3729a80839166539ab5786543087a19a8258710442142360 (packedPaletteRows 0 0x0),
    color 0x477504629a891348686397041893a607458a26575a32112012630,
    color 0x537085638a402781654497a62467996a5416a435a710223123580,
    color 0x1aa349067487523287a5196435268927a40768198403521951730,
    color 0x529a83764607513768a487253785a04659125a98a910332124670,
    color 0x944798a35a18309358a0326718a37607458792845625112012430,
    color 0x869131379302754a287785a929a8607a8965a1686544321021340,
    color 0x3790513a802843575a4687a32a97689a470a15895641221021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1296 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1296] treecertify1060_1296 (by decide +kernel)

private def treecertify1060_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2194b95867520163839778245bb4a68a38738ba95604615012340, (packedPaletteRows 24 0x2e0016020b004f4101a041d0092441311098844c411a1215084b82454111d9012c08b5803aa0294806a2054902a40a91802848)) [(0x3219a183a53402b7796b479b62b465987136b8a55604512021340, (packedPaletteRows 24 0x3c101e00aa90174082a014ca01e4403108688154302a12110848822240c058116c0285802aa0294814a20849042421d1804842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2473661a98573868a597a439159832a81546505100224124630, exclude, exclude, color 0x19a65024284378683b78b56746a93675ab25156403172012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa274635846995818a586a293958707367294a60110432123450, exclude, color 0x179b0423248a5537b825a7497a812a78a857965403115012340, exclude, color 0x21961746807b3589b8b7193a385248b69b76865304221021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x257456438936139797b08546ab495308247b817a7612621018350, (packedPaletteRows 21 0x58085a4055022e8051280491004441a210d10208285c10a5900ec08a5802aa001208890294425a12010886842)) [(0x73b83a89b59742619a3076451624720139869a535410425128370, (packedPaletteRows 20 0x7c803500a25009240a88854422a20970c0b8485c2112084ac8066045300a12110902a4605221290914844)), (0x2a9966877a53854938408546b76124038171379a5410225127360, (packedPaletteRows 21 0x17808aa08550226440d120b8844412220856c8096041b00ad600ca80b52042422d2090902b46052212d0886842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x61a48739293775893807546829ba0268a586154310521612370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75038b5a72954465a849782b9a9ab803349a81b011221423570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5468739328a2b615760738149b97a3801b964659b10224148530, (packedPaletteRows 17 0x15c006d0056082b02158045a405d020e501710878823c408a0912c0835802a880d240e890)) [(0x524368296b857a9b381087314aa936b10a2894659a10524142530, (packedPaletteRows 24 0x2a041ca00e4817220b890444222204d0c0684834211e090f044b8185b201d8212c0875803aa019440e92024843a412d120e884)), (0x0548637b13872ab753a9a7653b62397ab4690465b910225126430, (packedPaletteRows 15 0x6802682113008920448806120308498182320298210920848842421d2094890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x3107826087b654a5b7b5a319278b6ab57446554013221a18630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3178a647983256946b84b93a59876294074655b013521028630, exclude, exclude, exclude, exclude, exclude, color 0x4807a242975598136bb0496379a264658b7a576310923132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81b5a097476294ba294734b986b48672580369856512713013240, (packedPaletteRows 18 0x2340019008c100d020e804b280591054480e2053048a8181b042d8054b00a5401a44252106890)) [(0x14b950728426a89694a7398b65ba841567028a9b3623113017240, (packedPaletteRows 13 0x19004a0854902e210b104a8602c212a0a0ab0055403a421d2046890)), (0x0144682a29b8924ab9767a93b4b89475670736ba3a13213016240, (packedPaletteRows 23 0x64006810f4028890444416209110268482c2126084b01456402b0415810ac0255802aa015440a92054882a4209204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81a6071420a523873475869ab51858a06582bb7423613061240, exclude, exclude, exclude, color 0x1684083ab9784ba772ba648a97415670678ba25332112016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19a67703253809446583286759a6559468084796b832112017430, (packedPaletteRows 18 0x26901340849103c421e208703056405304118056b00b5405a882d2416910b4825a40ad1212884)) [(0xa79b334a153654882976048921465986a37268970b10552126340, (packedPaletteRows 18 0x1f8015820ac0856009e900f4082a015cc02e501724089101c480e204308498223aa00d4408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x8a294103719a6439765376ab1a6795a04a7b956235412021430, exclude, color 0x42169a64b733b55278065747410796288357695180325821340, color 0x3ba9451a986746b82743a59a797045688536408120113573620, exclude, exclude, exclude, color 0x25b13476578394894b84972465703b86a738696012152015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58a336089b69b7b274b7248465748306673b820012112416350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9425360881940733a6426578b5a76163a8078392a741712025340, (packedPaletteRows 21 0x13a009c104e022700914804a042ca02e210d102b824140c2d900ac0886015ac02d5014a20a4905a412d204c884)) [(0x216475829ba3ba2a367643793a7b405647884ba67010251815230, (packedPaletteRows 28 0x9c401600a690074081a0124c026501724049102c4226180d09098421c122e0891042a818040519900cc0896014ac02d501092084844a4111204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1a843063247058658495a67796b1657057b96ba843112012340, exclude, color 0x1b874965329837425b763379410574689648b6a205112019530, color 0x2b64930519a9b445a34b66b47205867137a617a105223123540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x725680334890756149567a8326296780456719a134521012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2985b1044a8047bb7a576485a28ab963750a32686513612021340, (packedPaletteRows 14 0x2780058409a403d04268057120188454409e1217030b5804a90254412908)) [(0x613a22979484b953548508463984617056778962b710213531240, (packedPaletteRows 16 0x6d0036081e8055300a94054902a4411048a60853020d8056a40a4905244252114902)), (0x48516b09a3728457956376890a52ba90765639579a11223023140, (packedPaletteRows 21 0x9c004c8026081302098088a404502228057300a9400c882e2407110b8825c40aa180ec10b60442902d4406902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b3391485a4867b98b507654754b2603748ab1734710221621350, (packedPaletteRows 20 0xac012d202e820728039104c482a20510c06842441222085303056044ac0254814a20a4905242292088902)) [(0x547ab2016237485ba5608564985413298071368b8613126072350, (packedPaletteRows 19 0x4e021290134084a0154c02a500f240b89014421e090f042b8183b021d8056b0045204a88292412904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x759384b829637b9b680675442b690648a519816210321452370, exclude, color 0x294a8a3b26637a1657654795645b2807357b887011321052360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398b0159a562884575a734696724942687079a840610123423150, (packedPaletteRows 21 0x7c00bd001e00a6900d408198054a02e481722018815421160a11030860843022d8056920a4882a422d2096902)) [(0x92754856358476a9bb891625a3875103967726980610432123450, (packedPaletteRows 18 0x2f02138083a405d042a8111120a88444412e1217050a8242410ae0286c08b60122c0294414920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3648a5659779984198637a27842078611739806410523132540, exclude, exclude, exclude, exclude, exclude, color 0x386a175b585782baa06b42745a68793a4848606210132423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8543ab9268ba247138405763197b3286974b84659710225156430, (packedPaletteRows 14 0x3020730039205c482e22150c0a82854122a0895042080a5b02195014a20)) [(0x8547628ba833ba2174a0537619a37686041784659210225156430, (packedPaletteRows 12 0x8c105d202a810f28028845c242e108904246404b02255012a40))] [exclude, exclude, exclude, exclude, color 0x5a3b9721368427b983168347384906845764a48021251956230, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x731a05587b8436698a0b483a223871a2b746596120514247530, exclude, exclude, exclude, color 0x62a05974b51368970b483718236998b126465a7310524124530, exclude, exclude, exclude, color 0xb438a62135132667b1501384a7a648058476946820271a75230, exclude, color 0x736b0334952098984b58b63a9b538296b04a556114521021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8273418b18a09734a9772964589b5a1576065328a634112052340, (packedPaletteRows 12 0xc2046020a900d402b9401c882621170c0b8485c211d810ec02)) [(0x1a578b63284093196572468a7b4a7185760873a56b34112052340, (packedPaletteRows 15 0x6100a821730099104c480a2217108b8814c0c160284c8056082b02254810a20))] [exclude, exclude, color 0x4165a77307686a493584a9792715264189463b3102523051670, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x215609934a077154347685967a5186905968aa84a3213016240, exclude, exclude, exclude, color 0x27890518a370459b64549a6286983760a328965413512021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ba349b53170894a985825467b49a1678502b8a36516312021340, (packedPaletteRows 18 0x1f80018407c103e00ae90094082a011cc016501522088884c41262045042a8185320098208a20)) [(0x0b374658a1938a7298312a049745697a308a57925614662021340, (packedPaletteRows 14 0x2f8011480ba085d022e804f30039201c10860284c1036015aa02d4808a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6ba897913aa0347532857691757415902548758432612061430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82a5693a48b07933947497b81b58a715980b37a56524b12012340, (packedPaletteRows 17 0x11a000c2046008a90034082a012ca0164413108988154242a1083048360132a019480ca20)) [(0x7346a9486531987a37658a32b173a058467286544202112015630, (packedPaletteRows 16 0xbc043e00ae811330098904c42262093102b82404112d9008c08b6015aa0254816a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x24ba6b137846a84308a2b853a15084767624891370112625430, exclude, exclude, exclude, exclude, color 0x26890b418a70633a48657b836964ab209ba18a5134921021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26905975349a748463086a15b6a5218a769847397a10223123450, (packedPaletteRows 18 0x2f010b4803a085d021a805524098844440961803084b82454108d9016c1096045b00ad500aa40)) [(0x82b69a3934801467b4279ba615a6b37b590ba6235645112012340, (packedPaletteRows 11 0x47000308118108c044601230045480a9803c882a2086c80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a6580767942461ba95718061285909458a485677a13223025410 (packedPaletteRows 15 0x1e200f0207802aa400d0212805130088904c441a1093030b6405b04198116c02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0744b8238665a55a36791b913891a4b01859a65322645014230, color 0x356416748059a7042587975896980326297816a123134024150, exclude, exclude, exclude, color 0x1487046397a5923a7950648a21096a749a65856223115014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a41917573a41b98460b38a2387a90564877628b8a30142627130, (packedPaletteRows 17 0x178205a405500a6600b280b9105c4826221310498812c3016120d0504824340c2d8208c08)) [(0xa39790b5279168b5327a830941ba9057486b68276835112012530, (packedPaletteRows 16 0xac405608130115804ac0115040e810f22048844c41262049048b8211320118208c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a952463890767b4117b09584519b028a16ba6788313523052a90, (packedPaletteRows 9 0xd8206c042502264805108b8811c2412090ec10)) [(0x2a95386739076174503b98568b572ba0587657ab4611223023190, (packedPaletteRows 13 0x15480aa0845021a8053240b8821c40a6181708498242304118108c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x94a4568267a54b10ba34928159761b05637953b013223521640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b7403496205896756349578ab51489a16075a695823213071240, (packedPaletteRows 12 0x1e0056022e900d410ba0124882220850c0a82414109d8114c02)) [(0x95bb02346104578a43496a85461896158708a692a523213016240, (packedPaletteRows 14 0x27100f8209c022d02168057280b9203c881e240703076403b041d810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7b301358a6792636487058914359a8b264587465a810921421630 (packedPaletteRows 9 0xf8407c045d202e820b40899204c30260841014) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x983b40ab3970a42a78252b9a73758157860647b92813412015430 (packedPaletteRows 11 0x4e802704138046c012d041a804d102b8602c242e1083044) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb7940a4b0a49926b836257a65815786058b62a7213412015430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79350188b6a20735a6345768b916813a95068b79a624712021340 (packedPaletteRows 8 0x7c0445202e210909018425c120a0849030) [reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x783a098491065a35624a5689b16a9983ab0659235624112012340 (packedPaletteRows 12 0x7d003e401f080f8207c083e021f008f8028a0445008e5017108) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x476038495872983543a03576a1823167a6418654a610225127430,
    share 0x86270495b4690523a46685734b45781576073928a913213017240 (packedPaletteRows 0 0x0),
    color 0xa376398847548392597508a621645076319629179a10442126350,
    color 0x7a56894a8971096973a4052641658056478625742433112015730,
    color 0xa908735643792456430789a52659847a816854675a10223123490,
    color 0x23781a6348a59a9434295768961878175a057a926504612021340,
    color 0x43a558756273494830694317328696017587a6988910224126530,
    color 0x8278a49a39145a4982a947851745a537860365276503112012340,
    color 0x740262734189645899028a3661837a948078a674563a112012430,
    color 0x9860a17640a582964a27954875916318a7083a525643512021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1344 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 1344] treecertify1060_1344 (by decide +kernel)

private def treecertify1060_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa12b703746538896a43658586a3128a9792754657910421012430, (packedPaletteRows 17 0x15a00ac102d042e6017280b9201c8802280d08488225b40099016c0835803a882d2406908)) [(0x25837037485b6938a4765819637bab296627b465b910421012430, (packedPaletteRows 20 0x2c4056021688034105a044c900e44011409860442422109304418185320218108b00a54052880d2406908)), (0x21b63089a492b7453a8a479a4681b4726a5893865610321012340, (packedPaletteRows 16 0x7920348802281710878603c142e090f04498185b4015900ac0885801aa01d2410908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3248753441ba091a878b9ba8942a986b9b35556120132023140, color 0x215a987484313879697b1543b0873b62744656b016225025130, exclude, color 0x5371969b8257045369b848b97a3678489b72564210162012530, color 0x26598397593187506463a8795a78427b84b4646110223023190, exclude, exclude, exclude, exclude, exclude, color 0x2b1809a44a8364a39a376792b849468b8b67756310162012340, exclude, exclude, exclude, color 0xab49714835037a434a927365857ab99678b9565120512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41a7b039632ba65347a74b8459a626ab2689528b5610315012340, (packedPaletteRows 15 0x26202700514107980045022120d04288184b40219014c02254042881d2406902)) [(0x4186b09353a427b4a8a53b854b692979273b3a69561061a012340, (packedPaletteRows 16 0x4c103d100a810d2807920045022221308478283c10a20610d0026014ac009500ea20)), (0x41a720346395a68357984a829647278b28aa56795610315012340, (packedPaletteRows 15 0x3e8013101322008a05c412e108d044b6804b202d8056b00254042882d2406902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x673412a185a956098753498768675478a7934b4120223063510, color 0xb374935a918704893a857518a7989b645a4657a120221021430, exclude, color 0x3912746a6824038ba76b2a85b735b71549a8685120413031420, exclude, color 0x687418639ba70ba9146347865b9a7b34a314859120228023160, exclude, exclude, exclude, exclude, exclude, color 0xa7730168865b3b05a5b6793a178483b97854668120221a21530, exclude, exclude, exclude, color 0x978a753135056946b9a4ab621a98b6785684334110473027510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0738a14974892640a9263ba7946748b9b68b82375612163023140, (packedPaletteRows 14 0x2f004330089100c408e120504856802b0215804ab0055102a4815210a902)) [(0x27a871b3445604a5b85738a9646528b9672a36975610123023140, (packedPaletteRows 17 0x58207a083d0206601128089205c8802280310238484c112e0616d00960422c0254412902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68b2835a47155604a98541876a39649ba8462b1120231093250, exclude, exclude, color 0x4932710b43ab5a97518837ba91528a5bb826456012453023410, color 0x35819a52745064984b693467a7298ab84671b67210126032190, exclude, exclude, color 0x07289a344ba2579981b3985046b47a98a385b56117a23023140, color 0x041973743682a3ba8268ba50768750787a2866514231a021340, color 0x31a7494147b285a958b58b4689748590a2b8756017293023140, color 0x295673a54390687643768a5598b27859a819584110223023160, exclude, exclude, exclude, exclude, exclude, color 0x058a73914362740a72434b56964259987596b56112673023140, exclude, exclude, color 0x8735045169a961a799637a529875a837731a856410226023140, color 0x3864156959570a784572486b63844763824a679210132032150, color 0x2489534970846681a738659975423987a367956110226023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213677a98b4a098b433a4bb631a7a876298764975610221021430, (packedPaletteRows 12 0xba0834a00e440114088484c2111900ac4036042aa0154808a20)) [(0x265a9b4373a40a8679947a8751363716218644955610225021430, (packedPaletteRows 18 0x2ea0074086a015cc0022813120b8885c422e20910907842440c0d9010c40b60442a02d4810a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb3165064297b74283468b89546154879736a598120231015240, color 0x4126805983a4a35b939a797a18ba5937857b456210421021430, color 0x02b834379845469837916a95204659506b31565121862012340, color 0x4321807b83b4789469b36a398a9683691579b56210462021430, exclude, exclude, color 0x0295b354863489a4216740b2596a8b8956a3565113b82023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x218b048893a7b646a477a318b936a2ab7947a56310221021430, exclude, exclude, exclude, exclude, exclude, color 0x933505814798b43b2a7a1b8755a839795a46587210421021430, color 0x27a339b4506485378644576ab592a7b6726ab85110321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a64b47738a0578648b351b85a64629a13a713b561022b021340, (packedPaletteRows 13 0x118206940045026208f09078424c1121900ac4096014aa0154808a20)) [(0x23763b497a5108a476948a168457482a389891635610227021340, (packedPaletteRows 16 0xba801d202e600d22008a05c482e2217104b8814c0c159016c4076011aa02d4806a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9528a0343685b468aa53b49a138b7226b546578110129029530, exclude, color 0x384a809427655a2699a7872a385567a44935756120113013420, color 0x417380968945389476548b56975b9716a263556210312021340, exclude, exclude, color 0x3295804346967484276a378917ab893a9785265110562023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41a208a736474986b74876ba529ba71295b3656310316021340, exclude, exclude, color 0x937a493245b01a8b3875a578a933b7a78565465120421012430, color 0x376292b2845a194078476b68329674984937556150513013420, color 0x489364835a1023478a9759754279739a879a656110225021340, color 0x241706478135b966b8382b547478a8b79385256310562021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x256a53ab837110b85446037a957b46290baba9476418223023150, (packedPaletteRows 15 0x3e021690034405a04248826208710298420c110608490306640331019804aa80)) [(0xb6814038a6592a97414634786557a9b86459375879102230231a0, (packedPaletteRows 15 0x5f002f40178802c202e022f004d4086a0154a002280709028242b20218114a40)), (0xb73140a667b8269785453549b6526948b1a9a831a910223023160, (packedPaletteRows 13 0x17a005c045e009ea00f4107a043d0082280b10838481b20218048a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97612086345804791459b7653b76a3b56714885218234023190, exclude, exclude, color 0x2530530776909864697834569852748a84197a8116223423150, exclude, exclude, exclude, color 0x9173658643720846145985672639875a584a7a5013221023460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x137832b494526473786509865449271b679a563b5602115012340, (packedPaletteRows 14 0x2b0055402894044900a2057084682454109e0614c80a6043b00a95006a20)) [(0x32885917a13407a672634657281a465ba93679b85640512021340, (packedPaletteRows 18 0xf4007802aa401500a2601128098904c44262115090b8425c11120610c8086044b00955012a20)), (0x48337762985a1483a965694758217890367b52965602115012340, (packedPaletteRows 18 0x1340098804c1026022f005140299401c881e240f10298425c10aa0616c80a6041b00a9500ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a4034572b890838643986b753a6564761294b8120152615430, exclude, exclude, color 0x451968a3738b47914087596a2458b19a3879565103227023140, exclude, color 0x135498693420278675a8935645879165a265976240113013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1387ba2689a40479834724965867941a3769265a5630112012340, (packedPaletteRows 17 0x17900ba801d00ae601128008a05c482e2217108b8825c408a121108456405b10158110c02)) [(0x3697027a278314a93b45849a679a548b897a81655610326012340, (packedPaletteRows 12 0x3c01152002281710428420c1406090304488181340158112c02))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x967a032b42830384bba7956a33a19528a745656151426012430, exclude, exclude, exclude, exclude, exclude, color 0x83920ab73594a6945a746597643896a75761265110235023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a672895432ba62b154b07a473170288b15756413665013240, exclude, exclude, exclude, color 0x173025965b8a36b749848b79184586217b13856240327012340, color 0x394a2877a480865439b59a884267296165a395611032a012340, color 0x38804372754a52669195387a97817689921a756410263013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3248b53aa79b079348369824671964a786562a785610152012340, (packedPaletteRows 19 0x5e402b1007802ba80152022500922008a05c482e2217108b8825c40aa121508498182b402d8114c02)) [(0x72aa09483496b835857a4578a9127649276683575610125012340, (packedPaletteRows 17 0x78802a405d101a804728008a05c300e1097050b8244c112e0849030b6805320298106c02)), (0x14769825236b0375b53479a486a98b13689825365640112012340, (packedPaletteRows 13 0x17820ac04250226600114098904c408a121504878183b201d810ec02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a90b363913b54859788627abb18794ab7a27966540112012430, (packedPaletteRows 6 0xa900114058901c24160610c08)) [(0x4958234b7a0173a93876a2546b19684b768678955620115012340, (packedPaletteRows 14 0x13041341008a014420a208510278485c212e089503036805b102d8116c02)), (0x5034a679352968046a788b5674b291a1473741b59710225a21360, (packedPaletteRows 12 0x5c105e0222820d220a88854412a2051090b8241b40218106c02))] [exclude, exclude, exclude, exclude, exclude, color 0x832a609b989634b431a0b5a8927135b2404a856151526012430, exclude, exclude, color 0x243b0587327a845683a6385897237ba6a156b56140125012430, exclude, exclude, color 0x26745139485b03954926548758a9a863b497686130112027350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0843798251b08a9b5b1a458682499b6a15a2656432395012340, color 0x1239a790789466a78862a39a8761478b924ba56340112012430, color 0x265a179790b34858964385697985324b8646765130221021430, color 0xa78035438246a914198b3158627b7645689a75b160223023910, exclude, color 0x9b4a5403568142856ba9624843b963751298a5a010132623140, exclude, color 0xa3627452845063645598a377589a9a8784a69b9110223031650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a9043268143ab95849892a56b18a74876a97686530112012430, (packedPaletteRows 11 0x3e082f01174082a012c8802280b12038482421199016c02)) [(0x23760b8391406a5ba576b8a67478412987319a785641225021340, (packedPaletteRows 10 0x2b04075001a0144a002220110448604c112e0614c02)), (0x729a07324814359b589a8b25a3b15864ba79ba586530112012430, (packedPaletteRows 11 0x3e201f040f8087c0145040a80411404882332025810cc02))] [exclude, exclude, color 0x896022564187341787549b6b2759ab7637b9556430321012340, exclude, exclude, color 0xa6940282378594a34a528793671a86594774a96130152012430, exclude, color 0x062a25389774805956a489a6747887697916356131352012340, color 0x28730394a8394575864263a715864b5aa6428651a0152012430, exclude, exclude, exclude, color 0x06573971b2398a4b9a8a2b60338796805728b56141492021430, exclude, color 0x045b3978a2379a4a93b7a5b042b8803b3867556141227021340, exclude, exclude, exclude, exclude, color 0x48574a8290693694a9a04782715402753a96856131326012340, exclude, exclude, exclude, exclude, exclude, color 0x8243b4625a843a95778950b9a58b05795b917b3101423721480, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1475237b97a40436ab6b95896274b9641a8693955620112012340, (packedPaletteRows 7 0x45042e810f22008a04424220a11030)) [(0x247304796824198b3a978ba957418a527b8563655610321012340, (packedPaletteRows 9 0xd480aa0825021a5001140a88834242e1095030))] [exclude, color 0x241a05936324769a59457752941a97488671856310362012340, color 0x37a42049b75351634197686b2744895a7a6a856021352012340, color 0x07492b38589a783949374a47208465807a3ab65121552012340, exclude, exclude, exclude, color 0x3256097443aa6b5421a7a35499b4678192ab965110523023140, color 0x034865983152963479a78570a8372835a740a65141226021430, color 0x38975b2246340389b184364a81ba9265a6b8a56012751012340, color 0x893763a49a120485373480745a24565087a7965121662021340, exclude, color 0x27895a3a864074165466b47254387a9b18b89561102a5023140, exclude, exclude, color 0x0682957347531a81b9879420597465806ba3756421362012340, exclude, color 0x40a791684823905937827136a68ab7567474aa9310281621430, exclude, exclude, color 0x21304853528a736684a7b2485916758679ab156470362012340, exclude, color 0x83a2823890b943a196b9a641864b97a7b87a656410321012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x873529a8976b018a35436b13589ab67a4266a57b5620129012430, (packedPaletteRows 8 0x4c104600a6900f41039402488022815084)) [(0x17450a4968a2b96183873625397a35aa754948255620168012430, (packedPaletteRows 16 0xbc200e009e90174407a0124a02e480922008a05c301a1097050b8245c112e0851030)), (0x784b0253389a13b945a48b2a8469ba797ba652985610315012340, (packedPaletteRows 9 0xfa007c403e081f004d40208a034408a1203044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a470289657386a434a72b4a96986b17695b92375630112012340, (packedPaletteRows 10 0x2f0053408aa0144900228110c028484414220891042)) [(0x82a16289b3640375795b9b4786475a110893a7565645326012340, (packedPaletteRows 16 0x8d005e202304118088c011520268205408a94054901e4407102b8604c242e1081050))] [color 0x743804b68234a937975589b2597692b46b79856110821012430, exclude, exclude, color 0x38970452784a38619ba276b9826b672aa5b3756410318012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x809b759336532704645b471568a2b682a791958bba10321821360, (packedPaletteRows 12 0x7c80360812821540899404c881e240911078843c4096090b044)) [(0x2609865336a8b7047459471538ba9725476178a59510221421630, (packedPaletteRows 10 0x2f01154406a0144c02a4811108888254302a0a15044)), (0x78a506343693285462794715685a9872a7b1847ab410521021360, (packedPaletteRows 11 0x4e100e5013240a910045026180708498284c11260849030))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x507a1692583a9046b15b769327419a65a92b7b721033b632a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x138a769049538736886247997a61a9362935a56420112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x178564a7b304593638752978a4496819a58b3a975620112012340, (packedPaletteRows 13 0x15880bc0125021a601528008a034481a220d10468811424261097042)) [(0x48379a186b025687658b7a15b929b6ab539a19735630221021340, (packedPaletteRows 14 0x1340098804c2026081301158021a403d0422811140299801c8802280d030)), (0x32478591ab0278b5793aa5189465974b97318b3a5640821021340, (packedPaletteRows 8 0x3c40150206804928008a034421a090f030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x47a820523694510396787a19252357a94a8a19845637661012430,
    color 0x72853a037497a698433a1596850782195028a4566511426012430,
    color 0x268834057392441638971aa485761a7299a7596a5601325012340,
    color 0x8234702835a79096a439a79a4276465a638761936511552012340,
    color 0x41273309a586495187a785a73996823269a8a7466501425012430,
    shareMany (0x2417b03b883aa42597893439758b5a713ab978566510512021430, (packedPaletteRows 8 0xbd0016080b0057500aa2025009e4401140)) [(0x43759a18639802439686a47235a99a157b8286756510512021430, (packedPaletteRows 15 0x5f00134017840bc105e02130055500ba205d040e8117402b9205c88022815102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2495a0163679a327b48764578a94ba579a63ba596510321021340, (packedPaletteRows 7 0x16080b0117802ba042c88022811120)) [(0x43759a1438a4028a739375b94a2b986869b7a1b96510221021340, (packedPaletteRows 9 0x98204c041d0096481722008a054422a2097102)), (0x74b3a031b678a2854b9867596b842572659516836510321021340, (packedPaletteRows 8 0xbe003e8027040f802aa205cc0264401140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28391873403567b96b39647846527b695a19865410221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x02751349a6839a474278765409a836580529a5166513129023140,
    color 0x057a9a38731482460948353895a62697394674656511225021430,
    color 0x27145849395a0a2736846596745a679a478a38695610312021340,
    color 0x942876a93a712034587354098472456a0595817a6511662021340,
    color 0x17a357388294048a63a8955a96936a14965692475620112012430,
    color 0x276a83a74a31019687453598465746294656915a8510223023170,
    color 0x17a68293493a3847847624a859a7641986a352795600112012340,
    shareMany (0x14670b3479a8a376958a8576499426125385a92b653011a012340, (packedPaletteRows 4 0xbc802520228217408)) [(0x341902a37428a87b93a5857a4696845285657961651032a012340, (packedPaletteRows 10 0x2f8017900bc405e020f0057500ba405d042e8117402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x067a24354527198619867108a4985a48730a38975632a61012340,
    color 0x26960a4745580a63a79373962843187317481a599510245821a60,
    color 0x842747298a0396a5718691867a1a524a57865a915630329012340,
    share 0x7a34024948ba193587a37558a2499157b83966ba6520112012340 (packedPaletteRows 2 0x2f4017820),
    share 0x53a827649a728259044678341679456795a618a3b910253031240 (packedPaletteRows 1 0xb820),
    share 0x1934023a7852a378548a64836797861496b56a796520115012430 (packedPaletteRows 6 0x2f4017900bc405e082f0117802),
    color 0x82490453279836a56579967a417a468a26731a895610321012340,
    share 0x589a0b3835267ba4643774163832b68847541659a710221021530 (packedPaletteRows 3 0x4e802f200b820),
    color 0x148a92475303678a589779524a96a412a69a27656530115012340,
    color 0x5279087a26346701384a393465988392aa5746459510126812730,
    share 0x9a672374a249361a058b5642967a6545a7874589b510312012360 (packedPaletteRows 0 0x0),
    color 0x0678278162453a54016482a765a375996875419845103329321a0,
    color 0x871379a4342548369a76695a78481292075a56815601326012340,
    share 0x536a3b1945726803a5b8287693879a4b6759675a4910213021580 (packedPaletteRows 0 0x0),
    color 0x7987422a84143a95653a45670891a763867a36585602115012340,
    share 0x2432688954079b4a659a4756187a896ab2898a755610125012340 (packedPaletteRows 0 0x0),
    share 0x8504a3439ab1849537957428ab19786a7b3985b75620112012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2068 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2068] treecertify1060_2068 (by decide +kernel)

private def treecertify1060_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x48568109a763124568ab8065475b739394508927b712132023160, (packedPaletteRows 13 0x9a004c041e01228111402794034881e1086c80a60452c00d2112884)) [(0x0a3722859478669842ba6167308543a39057897a5614251013240, (packedPaletteRows 17 0x15c00aa400d0412500f220b89014409a090d044b6805b202d8116b00b5405a422d2092884)), (0xa7b17308428a50582446554976869b765739a92ab412132063180, (packedPaletteRows 15 0x56800f20158083a803d0086600328038840414020896c8036044aa0012086884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x78409386139825406564079653a7409785a259a112132723860, color 0x756058a31397085a962705638a7490467848969124132423150, exclude, color 0x826170747398a8594465041565b367a60b9b864312132023870, exclude, color 0x39075870a9812a847465549843a5576308629061121324237a0, exclude, color 0x546970711b85267ab40564863ab48453072ba7a312132025160, exclude, color 0x049a24a3ab3287637b9768b78b9a87049a61556121246014230, exclude, exclude, exclude, exclude, exclude, color 0x8a43074b745263b2a8a35603b765902a746ba56121671014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a974238a3b474ba912939076b81752685692585614713013240, (packedPaletteRows 13 0x178088a083500aa5009108a84814211e084ac80a604530095500a902)) [(0x0799a4532a3b48260717b3a769b71642a9b6b59a5614613013240, (packedPaletteRows 19 0x254022880f40289204c882228110c02842441422091104286804320218110c02258042a0152110902)), (0x14768203ba529054989a68953a73841ba6039a875624115013240, (packedPaletteRows 14 0x2b1009480298034900a240f10828815c2122028ed0076405b02298056b00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8259a9763718a438957a0654771845686b932b6102312021370, exclude, color 0x32798247493a163a8a6886464a97762a8513956001921012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b58035731892936a7a9b6a78645a1b56a28b85102312021390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42667350a58349a846857156a0a79038157ba8127012432123460, (packedPaletteRows 19 0x2600a68817402992034880e211710298604c14260893042b6804b20258056b0075405a41152052884)) [(0x085a42873b23641ba765b396a09a579058217b955631481012430, (packedPaletteRows 20 0xad005e200aa0114808a0414c02a440914028841440921817090b84224109e0284c80b60122c0095012884)), (0x3144578928a26058abb746b5392a6a90548978365612613013420, (packedPaletteRows 18 0xf800f50049405c881e281712078883c421e2081050a80a2320118056b00a54002412d2052884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57708a43935832a0429b178465b8917a12879a9014352125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x124753052a8908739568a4987ab936197b087a425623114014230, (packedPaletteRows 10 0x2f0117408a94034882e2109090b6805300ad6016902)) [(0x3a497891579620734b54645086186a90789b62356512312021340, (packedPaletteRows 18 0x2b80178028a8055202a8815410aa0144c0264411120888124242da008c08b5805290292112902)), (0x82637431b659a98403789076451a9769ab8b4a825b12312021360, (packedPaletteRows 17 0x118084a805d009a5015240489024421220950c0a828040511804ab0075200250152106902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9246601886317b57b407546ab894379858932b5312512028360, exclude, reject 0, color 0x057b823959a648a0389ba3649392866a5056446121421012530, color 0x5427a361486583901b69075466498578978b419231521027360, color 0x02445381ba9397a08b97589746549ab073b5287112312025340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x016a497535828430a976a75578167890832a765412362021340, exclude, color 0x7135842345796436ab38765257a1a680ba9578602142b012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x038a4139797525844b87b640874b95903b8ba2576512132023140, (packedPaletteRows 13 0x178023a040cc0265015240a9100c40a6120b014660433008d2114902)) [(0x025179473a4878404658367ab968538a56963a195612152023140, (packedPaletteRows 21 0x178080c024d400a88174082a014cc02a5013120b8841c211e090f04478215b40258114c02b5802242292096902)), (0x05aa41b68943289046a3948789b54739a50b823a6512152023140, (packedPaletteRows 15 0x3e0116900741019803c4106204f084b82133401d810ec0275803a422d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x569b386314b62549851b3145783705682a89778012442023610, exclude, exclude, exclude, exclude, exclude, color 0x073a486139824b9b6a86097b3a890b6a162b765412132023140, exclude, color 0x329184379b48a465761a46a487b06798a679287012132023940, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0379445a6897b328947b316830a917585016a28a5612452021430, (packedPaletteRows 16 0xbc2056022e880740869404c882e28170c0b8285c122e0897042a6403b102d8106a40)) [(0x97567584b6381a2b3949a0674583497346708298a812132026150, (packedPaletteRows 16 0xbc404e012e900f40259800c9016240111058840c302e121708456405310158114a40)), (0x87b4030b673114276a56406845a6478935807289b912132523160, (packedPaletteRows 11 0x46802b01154087a011c42262093084980a5b202d8816c08))] [exclude, color 0xb201a606407a5319a5378564a57b8947207b956312146924130, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a2871463875793a01b4a067455a8b2264845b869b31521028370, (packedPaletteRows 14 0x1b01098021a8055202a821540239405c8816210310278240405258812a40)) [(0x3572aa436927910b2385906745b415a157875a644b02316916320, (packedPaletteRows 17 0xd8803c015d02224411120a8885c42260a1304898224c10a19010c4076044300a15010a40)), (0x834762a5ba581794636b806745a92485208451ba9b31721012360, (packedPaletteRows 11 0x47002300574803a013ca00222170c0b8485c2109810ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x876abb623950138b9a057466529796481783949521321012350, exclude, exclude, exclude, color 0x80294175865b493965567404698226787386aa43013257283b0, exclude, exclude, exclude, color 0x39a46a31759501395b07546b219a56984a67b86201327b27310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a48738b5319287396b5a760a449a1967089627b6512312021340, (packedPaletteRows 10 0x2b800b480aa0144a022440710258602c24161088c80)) [(0x0249748b7314385679b89a605459b196807867a26512312021340, (packedPaletteRows 13 0x1541039201c50122415090a8281c10aa0294c80a6205b008d5014a40)), (0x0b43778a831b28a594a84490ab976196708562376512312021340, (packedPaletteRows 11 0x5f002ea0174085a011c901e240f11058815310198056a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0xb7954486876b048a139b057469b560586825915212117027340, color 0x7245103a9674b6753ab46895054062973a9b489123123012450, exclude, exclude, exclude, exclude, exclude, color 0x57347ba89a6342851ab36574094aa3982b86718012112026340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x935b613496802b546529384781869b70a278950041253123640, exclude, exclude, exclude, color 0x5389496ab854351b4a057469686a390836b8918212112027340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a79289b4835281773a0539bb9453147b5a651295601248014230, (packedPaletteRows 16 0xae005e022a9015440aa0435009e4411120888834408a180d042080a3b021d8044a80)) [(0x51a49746a287b9852b806547945a630264886391683172101a350, (packedPaletteRows 18 0x174017440a940248802220f10878815c302a120708408285c122e089704226405b0229804ea80)), (0x63987ab4935212387a80654721894543798b8a654a02116016320, (packedPaletteRows 15 0x36201700978023a014ca01e241511028845441261217042080a2b20258056a80))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x281793b75b429a27174864896504a2b96942856303551014230, exclude, color 0x56347369714584650584298a46a93576721698a201231013740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b32482a34796592a67860b71596b795601971345612453013420, (packedPaletteRows 13 0x17c00ba8045042e8049300384844141a085101486805320298114c02)) [(0x093628a372483759a9b487b0b514889031217b9a5641557012340, (packedPaletteRows 14 0x2f01055009a084d020a600d280691014420a205704838215340099006c02)), (0x0843a826239716356977a98095748490675b71595621341014320, (packedPaletteRows 15 0x56402f0051402a98054502a2415108a88254408a1209084b8215b4011900ac08))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0a22783963ba725986b6a70359b890288715956141537013240, exclude, exclude, exclude, exclude, color 0x9837601a54365a87b936038b970b479847a8b56141556023410, exclude, exclude, exclude, color 0x4a39524375228941a77a66918580a9717863a56012453013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02a784634795828a983b0453976902b487b2956131551014230, color 0x279463537ba145b90976339ba27405686a4b9ab101221627430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x584209a8351b0a3479b93578b394748762067219a012145725130, (packedPaletteRows 12 0x5c01452022810d40209803440a6120d042980a334019880cc08)) [(0x6438708935a2156456107569256b8b93708179439814224027160, (packedPaletteRows 20 0xac205e012a880f300a92044882a280f108a8601c242e1095050a82454112a0857014a6805b100d8114c02)), (0xa60537a09325871a46505489b398684960a182647912132423150, (packedPaletteRows 11 0x37002b01158026a085d022e2107104b8243b402d8816c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35a267b4978945b64657083292817154809a8b310b01243123570, (packedPaletteRows 17 0x7c006a802d20168057280892034441a210d10468815c24061095042a640531019810cc02)) [(0x95417863970174254653b948b864985b2602736aa602153213740, (packedPaletteRows 13 0x178089c024e0082880b40878901c441e208d09088425c12299014c08)), (0x2a973265421a530845608974986ab805962b31895641361012340, (packedPaletteRows 12 0x2c041600aa9015410aa013c901e4417102b6403b101d810ec02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x073638246a854094959475a87a469a30a516256121235013240, exclude, color 0x19473748b373b85b9a159852b9a0924b2954156023881012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73517a31549724659b478b98358019b5284915a021234083270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072735484396a18405b391628989a7668a2309675624551012340, (packedPaletteRows 11 0x56100ea00f4801a0854902e4417120388154302a0a15042)) [(0x0964476223ab183a54b9aa807985b9679360b38b5621551012340, (packedPaletteRows 12 0x4a804d2006880d2204890244412210509028423c11060855014)), (0x3942278b786360b934156079b1a92488b0a72b5a5614361012340, (packedPaletteRows 9 0x158089a4055021e5015108288134121a0891014))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x70905a43865149632629576408651aa158a8743221337178260, exclude, exclude, exclude, color 0x3965739785b418343b84269a9b4520697518656021a71012340, exclude, exclude, exclude, color 0x7b3044578381b761a30a825a98b481a30b95a56224517012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b98206a493b074398a477a35b68514b2a8857415621927012430, (packedPaletteRows 5 0x11402784804141a0901044)) [(0x2695872649b3104a35a49390a87ab084296b4a565631521012430, (packedPaletteRows 10 0x2f00515006a400d10226011120888444409e0903042)), (0x2875074b385910b39494aa98b5b3a645a8049a275613712012430, (packedPaletteRows 8 0x2c401d2022804f2806882342106088d014))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x142865734a99874a487b9513069a1728879a556020665123401, exclude, exclude, exclude, color 0x27954688793304a75169b68a36695417485b956013812012430, exclude, color 0x293973a64a8ab7381418279a6840891a7829456013662012430, color 0x4692834932aa0526870a569897370518759a456112436013420, color 0x01564377368b79486a95026a8539b5074785156221431013420, exclude, exclude, exclude, color 0x09843872954879163635075a9b142809751b456321725012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a32879b427320575a85ba965a484958601783a5612341014320, (packedPaletteRows 9 0x15a00bc404d201a8113402b94014420e1817084)) [(0x0a329847236446577b6b80a9657ab893b06179235614551012340, (packedPaletteRows 12 0x2a405d042a805330039104c482e221310828481421120911044)), (0x08a4283b7349920ab3949ab765b783948b617a635612781014320, (packedPaletteRows 9 0x15a000c0215401a810f280a91014421a0913042))] [reject 0, exclude, exclude, exclude, color 0x41832067953b457a24b9267938398467784b156021551013420, exclude, exclude, exclude, color 0x93530584176073879b61734268498a956b465b7128421021530, color 0x9b680ab3659253a8a7075465a96757087329bab112312029360, exclude, exclude, exclude, color 0x92587133ba9a58ba45b781a8477158b0a3b8265042312021340, exclude, color 0x8943026436b5767b1749075b860975b6a749356212351014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a645793723980495b73a656ba171785605826ab412412021830, (packedPaletteRows 9 0x15a006a042d00926007280a9102444122109102)) [(0x5637102428a47589465047a6869a3b96508738929812312031540, (packedPaletteRows 12 0xac205e011700554406a015490062103104b84254112a0857014)), (0xb529049aa793457b46516850387626024a775b168a12331031490, (packedPaletteRows 13 0x17a00bc805e021b008f8025a0414a01244130c0a8483421260a13048))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6824b4946072a63bb5a7453b899a35183597879112617025640, color 0x2a735289a914586a43786678435836a01a56836041721012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a5308372910b43a87549b572b79572ab90ba1786541321012340, (packedPaletteRows 5 0x13802aa0855020a2109090)) [(0x6ba5577a3618943238a08645875962348079478b4921621017350, (packedPaletteRows 10 0x1b00574801a205d042e811524039102c48022203042)), (0x84793597560428a35a72768515396a6817062849ba13912021430, (packedPaletteRows 9 0x18408c0425201a804730008a04c242a1095014))] [reject 0, exclude, color 0x7265938369142071460754649125045856379a4382917018320, color 0x29a63b58235b097b56852b64657319806987307101442142350, color 0x471934638b8927a2863b9a7b868097169b1a456021473013420, exclude, exclude, color 0x02843bb35749a4a57a04b9ab45561a09a157265192732023140, color 0x73287918659630a4a807638a395780a42962465142551021430, color 0x918746825b6a98746a567407a9622a48a3b9124051721015360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b6878709354224ba50419725a502b877543632113a230a7810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x35a782046963a783958530987a697a2a578064654211221016530,
    shareMany (0x3621a740897168409359a07546459b1065886a35a921327527310, (packedPaletteRows 14 0x2f8007a00bc405e00ae90174106a044500866017280b9105c421e2053090)) [(0x045a8932562b37a409b9a29b567164b97a08a3655634112012340, (packedPaletteRows 8 0x1c0425201e811140269405c88262111102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x47a03360727482958aa498529456498160a592a36011362157340,
    color 0x1326540972754469839861a8a87358a2975798515603421012430,
    color 0x5981784a3a592064133a9076456217930a8a63584971225027310,
    color 0x023784a13579918a74359560a4685690837869525712442026310,
    color 0x2439831a568409a4768029a5a96785703688a5626514132023140,
    color 0x2415705a3586093487a866971a8a732784a604659613221021430,
    color 0x6a7384507589130a9245a067455926406789a1388221321416350,
    color 0x0412769879835376a4897a25602a93801299a5386514615021340,
    color 0x318061089a532964385963107245a60745885a97a447221721630,
    color 0x06341896365824170a598a1585a497a398059276a712432023610,
    color 0x1624753aa8724593768289563a96190468a8942a5603115012430,
    color 0x387a4837926870152460953aa1496650798295a85614263013240,
    color 0x02424839a678960217a8179a91a577a2410579686533846014230,
    color 0x63a20345455079138a9a9672971a64576802968a7811243024510,
    color 0x26578976a9190a4846534a57943128a3160a38655001225123640,
    color 0x780a4369259382041796a5704664a2910763865aa931225185340,
    color 0x1827a09885a3745a39964075262614927086a2785633115012430,
    color 0x29760453476a18a49358a850a32768029769a1656531421012430,
    color 0xa986674932a503584a35704624687032748753a99811521012360,
    color 0x758a039746628413a989a4504826920a7563975a5611321027380,
    color 0xa74397186920a61375a0864562459960547859475431228028310,
    color 0x3a455941635920867197a760458476906374898aa712132023150,
    share 0x17b803424586603a7ba3575a28816b46310392855624b15012340 (packedPaletteRows 0 0x0),
    share 0x2390490a86a35768293586754086b047538a8534751211241a360 (packedPaletteRows 0 0x0),
    color 0x7489372096a59a64465268736a195134285528a7a501047312063,
    color 0x86a76075a825431636a598407359808479a9423a4912112027650,
    color 0x21a769324814837a95a658707835685469a49a255603712012430,
    color 0x6528a6342a407935a790957a82376790618971485613425012430,
    color 0x294568a843071a9567a7206312738807249948265631556012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2096 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2096] treecertify1060_2096 (by decide +kernel)

private def treecertify1060_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa135804278767593b27393096581658a29807465b92142101a430, (packedPaletteRows 15 0x57002b40158106c042c880e120d048b6805b040d8108b0085105a48192216908)) [(0x2a8531678856b9a4337ba0b137857a392605a4659541221026430, (packedPaletteRows 16 0xc0855202e8809402b8a00c482e180105078245c111a0296c1086043a8819220c908)), (0x5283bb04789a03625a489695a7b31376878a04659a21125017430, (packedPaletteRows 18 0x17040d810ba8015020e6007280b8905c422e20971026848340c1a0290c1076043ac0114406908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x495b7382a482a37b1a658135b59ba8740a82b36021341014250, exclude, exclude, exclude, color 0x47859021157a5829630768b94a3972560a64a86321124047130, exclude, exclude, exclude, exclude, color 0x8437207b9840594b43569367a76b98a56056865121921012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49589201a67bb368536570657457849736a081b9a812231031250, (packedPaletteRows 18 0x138009a004c024d20268205300894044882e2817050b8245c11298114b0095105a482d2116904)) [(0xb7a97201a6b2436793658065845349b896407194a8122310312b0, (packedPaletteRows 13 0x17a00bc805e0817010f4805a043d0092481322088422c1211810aa20)), (0x65984172a9b173604387606584b3845408597249a521132032160, (packedPaletteRows 14 0x1b010f4405a0144a02e210f0c078243b40258114b00b5105a481d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35789237769b08365a86915ba8939a28bb2764656b01125012730, (packedPaletteRows 11 0x1e200f0109402a9102440820a08c8046081302115008a20)) [(0x23486179571b98356b97308b4376a368278b94566b01224024130, (packedPaletteRows 18 0x1710158089a20550206600b28089100c482a21130c058482c21020a130484640530429500aa20)), (0x814673797635ba86953a10a8415b259839a76465a901221024730, (packedPaletteRows 18 0x2310118202c045d100e601724069105c500e22170c0082814122e0893014464023022d5006a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4668724327903584a53635897278369576859b9101421012430, exclude, color 0x93024788a80627367567805347a56956a9269a0115213931270, color 0x6a39a73242704a9853103b65aa5b1351b74568b021426156430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095b718a63722a5695489762018aa4b4875098653921146047520, (packedPaletteRows 10 0x2f40134089a010cc02e501722048221b202d8206a80)) [(0x0a61894623b74935a34577538906b5757046a67b8921129012430, (packedPaletteRows 13 0x15c00aa8015202a811540249201c48262045084b8243320215008a20)), (0x0b3a7764682b348b5893a15803a79a7248a0b4755621125012430, (packedPaletteRows 14 0x2f8015a009a045d009a5007140788234301a120d08438242b041d5012a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x6120a7633489079a976b5746a456a9014b59ab0213312421360, exclude, exclude, exclude, exclude, exclude, color 0x06526945321b8734845a8a75293a375609746a9121138086420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078675953942870ba458567419b6184650b6349321223013870, color 0x05a8b433a16b89524664905a746519a4088a99b213312021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9753481183632807829b2a54374b59057468b4a6b91172025130, (packedPaletteRows 14 0x2b4015880ac1056020300934809a0124c00e28091203824040519810ca80)) [(0x736985131b75b478383b9689a52497505b497456a901226026130, (packedPaletteRows 16 0x7c1016022e88074103a040ca012204d09018425c140a090104466405302215014a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x738402793a2085a674648759a63485046a51804112231563270, exclude, color 0x8291574ba6775384378aa3904934b665b74b564021162012530, color 0x43a79488193ab29497532758ab5702b75952a6510381a021340, exclude, exclude, color 0x96400257586438696410475289755a9208ab88b331124712630, color 0xa4506911836205524a2094689b46065478968b4331152a28130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723180496487974a5463698a0559a72a05287853ba21123013490, (packedPaletteRows 9 0xb8086a4034300e120d084364033042d8116a80)) [(0xa7529b4534b88176a460837695678ab16094a5a39b12213023480, (packedPaletteRows 18 0x2b40078800c083d201a810f402b9802488222817110b8825c4086108105056401b04158108a80)), (0x067247358357b1849463689a059ba875a0b67ab61912213023480, (packedPaletteRows 12 0x8c402e011a900d408b9205c501e205705058222b20218208a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa870363875a1075446281036949a30768496456112552423710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5177005893608372683864591496968740456a2231221415730, exclude, exclude, exclude, exclude, color 0x09262577a84503543b149a8a4b96ba129063878131623062540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064b2984ab721a7684b389740a871a97a06b19b35612263013240, (packedPaletteRows 9 0x78103a0835022a500709056801b20158208c08)) [(0x035a79244896687028a1a48596b3764973ba02655621135013240, (packedPaletteRows 13 0x9880bc041d202e811528078903c442e210f102b82434112da008c10)), (0x064b23b9a9381a46b4535984078b1497a068198a5612263013240, (packedPaletteRows 13 0x118087c0235020a6015280788254241e108f04476803b2015820ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x068a294794b27b683aa93677b58a470a9b81b56112246014230, exclude, exclude, color 0x7836214a853680b609136545b79430597849894152271073260, exclude, exclude, exclude, exclude, exclude, color 0x5a2346927584737810874539a738832a6963a49061124012670, color 0x097a32965b2574b6316490a7945a28079583b56142173013240, exclude, exclude, color 0x78a304683b705429451a3847694ab86b72a0a562211b3013240, exclude, exclude, color 0x799056a3a8564748185740aa43958032a667256221137013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x320814677a9b508b7a8a953b425189a08547667a4562112926730, (packedPaletteRows 12 0x3e001e082b0207808b9100c502e24130c09822040511a000c10)) [(0x8765249614357096541901864ba92b80a5b62b874b21331032590, (packedPaletteRows 12 0x7e00460823008f4807a083d022e805510828811c1226060cc08)), (0x87550326b1967b3164727419053b8a56045a84a5a4213310826b0, (packedPaletteRows 14 0x23040f4809a203d021e805324098a05c241a10930489822140525a012c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x12a7347986310b9ba6098a3b84a6065487ab169432162027130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x829b389a3815497a73453b6102467a30574686a57412172028930, (packedPaletteRows 14 0x2301018044a043500a65017240a910044116121308418242c0c2d820cc08)) [(0x9546a61735203788a4332a469575894068457495b801182726130, (packedPaletteRows 14 0x2710138203c084e010a8803280a8a054422a2095102080a1b20098216c08)), (0x28391454a7a7b363b697a95301b768206714b4566901225125430, (packedPaletteRows 16 0x8e002e202290114408a085d0222805328099201c882a2803108a82454111e0606c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x17954895386901247602769a849506547885167332142028130, exclude, exclude, color 0x9355213820856b7878435698796446a970a7b04102213673250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x617b2843358907a6ba419879063b9a2b974514655231228018430, (packedPaletteRows 9 0xda006c1036011e500f220b8824c12020895030)) [(0x2b374329795a895036548108b4799ab0872a5a755641321012340, (packedPaletteRows 10 0x2e9003410aa0144901a440914068904430220903030)), (0x0967352a72a917b46493ba1b0457b692873098695643125012340, (packedPaletteRows 10 0x2b02075008a010c90124411102a8280c122a0615014))] [reject 0, reject 0, exclude, exclude, exclude, color 0x5107904249a768538347360874163a869a48aa9221591312570, color 0x4a80317484b709a52975790b4b6495b72a5b906123321521340, exclude, exclude, exclude, color 0x0167b395284a538736b78574309bb80a614657a241225014630, color 0x01965805392348a6b4a38079184b4798036aba9221651315620, exclude, exclude, exclude, exclude, exclude, color 0x0385b13a49524654bab698502a9b2708a4843496211a5028160, exclude, exclude, color 0x7920a57346848548b61084b67ab78b320567256231136013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a24783ab38949b5a67341046985b9739270a97b5621551012340, (packedPaletteRows 14 0x2f1009440aa0455009e6005280691034481e2217090b84224120e0883030)) [(0x06824823347919a75716596208a7198b9086128a5653375012340, (packedPaletteRows 17 0x15808bc0225401a900d4086a0124c006480914048902444122117104b8425c11260617014))] [reject 0, reject 0, exclude, exclude, color 0x08a24853b574b6036157a6b3726829b87076256134481012430, exclude, exclude, color 0x49a735126a55806a480687551894807b64b4a7b132213043250, color 0xb25a964358947806846aab41998453618a95503102332125640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0237156a589b604a3987649a31b45376829a08944912751075230, (packedPaletteRows 9 0x15820bc0445008e5003140b8840c40961093048)) [(0x079aa8354764b03374929b457a8b91a1376805abb512512021340, (packedPaletteRows 12 0x6a2015041e810f402994034900e440d140a88234141a0905030)), (0x0868156ab1937267459567034243985374908253a921192078160, (packedPaletteRows 8 0x4a044500ae500d220b8602c242e108b014))] [reject 0, reject 0, color 0x86721953368975578b2590463963424678478ba013215021790, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x317a54b4687063ab1246758b68a22085a159368021324514370, color 0xa6430873597268890294a57795a48791032a556141286023140, exclude, exclude, exclude, exclude, color 0xa243847596437539397a502973181056a88a768012412521430, exclude, exclude, exclude, exclude, color 0x038641963a07a3b2254a3988463b47168098bb9521962084130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5739849436a9067278368a7531138a2b21a804650601425125430, (packedPaletteRows 11 0x5e011e810f402a9205c4122205309098425c111a060d014)) [(0x2534a91386b47698ab70731589687b27984064659601225125430, (packedPaletteRows 13 0x1744039801c900e4415140a88854422a2089102b8600c212e0a17044)), (0x95a6381b8424973b7340376581723b684160b4656801225125430, (packedPaletteRows 10 0x2b40138809c104e04270113804a98054a02a4815220))] [reject 0, reject 0, exclude, color 0x0935627826780487954189356958237560563a6142174013280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x928b9537a345a883048317a623797a8209465a7b01524142530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x12475308aa769965489424a195869874a36276a75602531013240,
    color 0x346a4128767195804856990a3861a9608437553a7921221053460,
    color 0x132a397082596794a4976a523884a3160548758a7806112412630,
    color 0x7426938754530846a83a91a30695a59230a545649621127012830,
    color 0x3499a02578a3534a676580837917698a567948246421162012530,
    shareMany (0x3b4254637b89580716850917646879409a37896b8712231053240, (packedPaletteRows 11 0x57002b4015820ac081e022a8215408aa0114c02a4415104)) [(0x348856912a34570546a0174869b7a34907685a687612231053240, (packedPaletteRows 6 0x2f0107804ba0414c022440d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x2364898a81a9021379375a7403927594a50746876a14162028130,
    color 0x58369271189324837a74870a65933429662a44659a01125045130,
    color 0x52186750638770389a854407956246509614839a9a12312421350,
    color 0x37aa8931128904576547a057988695a4705866289521142042130,
    color 0x2a7505084631087654693647a58a592687a4039a7911223423150,
    color 0x980538a1173820662932a9053836459056487459a471162725130,
    color 0x20a36017947a75043833648597593a28791a0465a511226926130,
    color 0x41a7028a3946698981780947a6a3567753a016755621239013240,
    color 0x092954a3837640a4389378695a167232a8790857a561125012430,
    color 0x89a90225740584a43a5128793657389a4987064a7631152012430,
    color 0x7a984032826a087545968147659aa347636a92896521135013240,
    color 0x24a809238a76457a3639516879045897062855649731124012a30,
    color 0x72632835849a0a8973594a0567a987590a2484565611621012430,
    color 0x9885103a7a49376427663981a534258279850564a601a26129730,
    color 0x46500182988a69735742305a46a793568a3099477a12214361850,
    color 0x54838a3986279341a477651a0392368a041684656701225125430,
    color 0xa99a6234236548659148a85104763748a7a297295601531013240,
    color 0x9648601253a778396846335472093a40751a8a742912219081630,
    color 0x21653498a243967057845728464987a17a9858565603392012340,
    color 0x632530a7475858419640a78365981678451a9749a912213023460,
    color 0x562870a4769876a4359a5318063498507593481369122910217a0,
    color 0x7996a1182a24836a7263209758648294389768675a01140340123,
    color 0x13804995a605427645aa897461476393962a07255621731013240,
    color 0x149827495609357a58462408a7876a4706a892735631152012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2114 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2114] treecertify1060_2114 (by decide +kernel)

private def treecertify1060_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23a65137448b84a56a63805674b46929ba87b1a35810221021360, (packedPaletteRows 15 0x3e008e9017408892004441210910488821540c26028ed00a6044b00954412908)) [(0x4a9b763189742854b8a9b065747249a37a8185a95610221021340, (packedPaletteRows 17 0x17a00aa0834c01a280d120088834421a208d10238421b402d810ac0235803a880d2406902)), (0xa893413b94a823a4598ba056745b47965b87518bb710221021340, (packedPaletteRows 16 0xac045600a288114087a011ca00e44011106842141226060cc08660132880d2406902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x36784159a7a387354957403a6349564792584ba210162026530, exclude, color 0x32a840687457257b61a1468586b342696159b95120331034780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83474aa86258345b3607564b26797b383648769110221021350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b839097a316248578453157a9365234998544566b10221021830, (packedPaletteRows 17 0x158807c103e022ea015480ba205d042e8117402a94004442a181508486403302195008a20)) [(0x21a84b7969453974a73a8083a15995832a5864565710221021430, (packedPaletteRows 18 0x1b10175006a405cc01a5007240b8a05c48022217108b8821c301e0616c80b60833022d5006a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x6277b0153156837ba29858a9726564968b8b6b91303120253a0, color 0x2a37b648157a23ab3a458193b87b359b8545656014621021430, exclude, color 0x8374a9439a509658738a086452417aa83765356112629021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5697036981b2485364138947b82b79a8564567b310221021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92874643173837ba48a57021b584456b5a7a39825610662021340, (packedPaletteRows 11 0x4e802710138209c08550086500111018425b202d804aa20)) [(0x21b6a378854973496a8b404a5b26465b678972b85610512021340, (packedPaletteRows 15 0x16082700434809a011cc01e480712008881c410e204f05078244b040d5006a20)), (0x37a9464589170b37a27a3102954b456b03aa23b95615662021340, (packedPaletteRows 17 0x118808a403d041e810f40289404c882a20510c088484421060292c8086084300915008a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x084a729ba38a6269b328ba6747615670365b892453112015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3148776248b60a397b5a4a2586927a468a7298365601315012340, (packedPaletteRows 12 0x3c405e0806810928089103c481e2049090b8185b2025804ea20)) [(0x126483476379a56b8795808534b43915647879549520112012630, (packedPaletteRows 18 0x2f0105480aa205d020a8047300a92054500e24150c0a82854122a0854c80a60433008d5014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x549a83173592758a8a1908736723a96567a5196140224024130, exclude, exclude, exclude, color 0x032a65758b3148067349267584178990859239b647112012340, color 0x421598436a1046a982a37952486ba9819a36565103582021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x182509779233a8466a48a19946a5a6878715956420361012340, exclude, exclude, color 0x0a73a584695403a489492751b84a3570823b665261612012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23965b84784a1a976480a6394584562a91893ba85610223023140, (packedPaletteRows 18 0x1f10074801a205cc01e500324069105c50022217108b8823c241e108304276083b021d804aa80)) [(0xb19580874729a4395847254b8994b673b802a35b6531712012340, (packedPaletteRows 15 0x5e802a8803408a9202c88022805102a8601c212a0a150486640330419804ca80)), (0x9185a03447b886ba2a673a5648b45872b503b2756521713013240, (packedPaletteRows 14 0x278013a009c404e042701138024a400d021644011408821230221804ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1789b32487634a892670498a65394512a93a53675620117013240, (packedPaletteRows 17 0x17900ac015d401e8217300b8a05c48022217108b8825c40921811084b6405b0421810ac02)) [(0x3179045a283489b25b86187a4949a37ab9572b915650231013240, (packedPaletteRows 15 0x3504128105280892004441a120d050882444109a060d01446803b20298116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x358a492678b24a89b5487051979a3b973a2b556110235013240, exclude, exclude, color 0x13807ba29a4b986838647aba496172699a83556420113013240, color 0x289375a37a9345b9792048a51a6741656a48285140312021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1235648b35798a6b5a306a9438a865142759a4728920113014260, (packedPaletteRows 12 0xbc103d101a600b240689004441e0a0f048b8183b041d8106c02)) [(0x1327834a26b596a9ab70679538a7b21457259ab76540116012430, (packedPaletteRows 14 0x2320115003a401d0222601114008884442222091102b8605c14218104c02)), (0x49b50836b51875a7142374a62b2517b8495a32946a20a130138b0, (packedPaletteRows 13 0x13c004c044d10268213408591004440e1211084b6803b0419810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2796390a5543a6367808319758a672457694875140221a21430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4297ba32451698a67a908579418a745967aa58235630362012340, (packedPaletteRows 17 0x9820ba800d100a8203240b8a05c48022217108b8825c40860903042b6405b04058102c02)) [(0x82734a93481b46a59730639578a1973b572746b96520116012430, (packedPaletteRows 13 0x11c008c0446008a90054082a014ca016440912008882441261097014))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x31874a873ab582a467a5368954b760572b75a56021213013240, exclude, exclude, color 0x4325a938946826ab09b64258a54993a87865a65110132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a942378479b3164ab879058a274694587b8986b5620612012340, (packedPaletteRows 9 0x38201c041d102a810724008881c300e0857030)) [(0x147a047b83a42965b9752b86374a6b5a1a62939a5620113013240, (packedPaletteRows 12 0x9c1045202e820940889401490264401110886044212e0617014)), (0x37a702a8485b84572194b65b471ab483a95a826b5610231013240, (packedPaletteRows 13 0x15a003c405e021a820f40808884c411a1213084682844109a060d014))] [reject 0, reject 0, reject 0, color 0x325602b97962384b4835a487596b58863293565170117012340, exclude, exclude, exclude, exclude, color 0x38679b5415971b689283083469ba598227b5556140624024130, exclude, color 0x24397a57831a74b6b38405b842a46589a163856110572021340, exclude, color 0x25380a749310748645738459687b52b980a3565161226023140, color 0x3295738a84264964a2109465849a688937b5a56012531013240, exclude, exclude, exclude, color 0x3779224831a63595860857941624878a76a5856410321012340, exclude, exclude, exclude, exclude, color 0x9580b8324063a71b7372b854aa417835b026b65471812012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x148603a22469ab748954b6a75b93b7156707b2933792113016240, (packedPaletteRows 11 0x468003200941089805490224401140a8602c212a0915042)) [(0xb29332684785a1753156401796488a67b256a5785640321012340, (packedPaletteRows 13 0x13a00bc405e082f0217802aa2024a026481322008881c40aa1815050)), (0xa46804598b62137b59342768394bb89567025b763972113018240, (packedPaletteRows 14 0x2b4001900ac4056082b02158024a4015009a440114088420c121e060b014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x63412a584897a315b853570645949438a347889120126062350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x486302b4382b16a75a978796849b7542675b75395610321012340, (packedPaletteRows 10 0x1310158208a0445009a441512008881c30060855030)) [(0x12b780a4923a4597b398b02587a5b91758a6893a5643112012340, (packedPaletteRows 14 0x2f40158088a8015008e44111086881243026120f084082824121a0841014)), (0x9a840246b893351764b757a549672892976157385610325012340, (packedPaletteRows 12 0x9d004e00aa90154406a045500ae501122008885c302e1205084))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3197096827b0b45949a8b2587a5847a0286ba56741512012340, exclude, exclude, exclude, exclude, exclude, color 0x7449057a3b6ab718a38490b291a6062ab53295632191b012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1478097229a843b93a864ba897b794156708a2b73b62113016240, (packedPaletteRows 8 0xc80551002280b104a8602c212a090b014)) [(0x8b53069a362643574b8920b4a66ba1914754a25ba910312821360, (packedPaletteRows 12 0x5d003e082302118088c01250082600b22078904c241e0613014)), (0x472917a836ab794634b0643528ba96885799284358102130217b0, (packedPaletteRows 10 0x13010f402a9200444062103104a86044212a0a15042))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x594730673649ab36a40157a3ba9b272b84465b8120725152630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b702655961ba8477a2463969a871a988539a9b210513032570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14750b2659a84939b2a6495b73ba641567089a2b3832113016240, (packedPaletteRows 10 0x1f4005480ba043cc02a480f22008a04440aa1815050)) [(0x915a0b48578435aa39672a496bb498739b02b3a96571812012340, (packedPaletteRows 14 0x6810540249404490164401140388214408e1091050b82444109e060f014)), (0x1489033456a274897b26278b94b687156707835b25b3112016340, (packedPaletteRows 12 0xaa203504128115240891004502624150c0a82854122a084b014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x25673943846579a93867504ba96204787581a98103221421360, exclude, exclude, exclude, color 0x324ab97a37b935a52701954ab27486126b1a256140375021340, color 0xa135942870684a78457459a945a787306928556231912012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x341720786842564399635a9526748a42a385a3986510719012340,
    color 0x3149870a349827a865679265a487249a2792a9636501316012340,
    color 0x064789234376a25081a27468a5938915460579833521513016240,
    color 0x42965381774a03498a3850567496a457058517a68a12621021340,
    color 0x2417a0936475598968aa3846758795251a93867a6510223023140,
    color 0x7866383a5a1929854394601497389274aa7654564510221021630,
    color 0x6a345092718a04763249a58634979714a608a2753912513051240,
    color 0x23958643471978a93a378017a52945695a88a2756510662021340,
    color 0x062a5a38784341705176449a6881a6997603975a5623512012340,
    color 0x65941365354821789460839645728a5971a8a746a710223023150,
    color 0x01967a32a24884546a738746a984a575670235867591213013240,
    color 0x267903a4784645a82a5a196574843913798958265610235013240,
    color 0x139504a863875644297a7435987869185969a7285620113013240,
    color 0x7395065334278464a699468517621a9517a81a73a810224025360,
    color 0x51390446870589297488463975a89646750327567a21213013240,
    color 0x625927809a63341574379017348aa83697a295468410524a12530,
    color 0x18270a5372a83657469a4a47698559198328392a5640116012340,
    color 0x27710398462954a63a8454a78689a4792853a6716510326012340,
    color 0x7684038a5a327944956a194687987513275125766520136013240,
    share 0x28049658368a3455a976920478719a64175a7439b510312721360 (packedPaletteRows 2 0xb0405802),
    color 0x0479a842768240a1827938657aa6145528027a566531613013240,
    color 0x9aa406296738875344935358a9172348957a4546781062101a630,
    color 0x958a062778a3689343945274951a6454a6852387a410162012390,
    color 0x1482785a378949365a974294a59a627206765a385601315012340,
    color 0x6329370a42159572a64067198578a5689345a981a510231863270,
    color 0xa773061a46284534853943751a625495876856973a10221026840,
    color 0x196589842a4a3269647724a598a854756703a7582701312015340,
    color 0x350297237881a54189a9164a7567489a398798625640231013240,
    color 0x8a0983436994658174674925a8a814737a0567a36521512012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2116 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2116] treecertify1060_2116 (by decide +kernel)

private def treecertify1060_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x04325149aa87928048a9557a893475667503872ab921113037240, (packedPaletteRows 14 0x1281052205848341126084d014b6803304198048b0065105a482d2216902)) [(0x013788945356a230727934276958b815a90659789614612021340, (packedPaletteRows 18 0x2a8817408a9205c422220950c0484854141a0849030b68053040d8056b00a5105a482d2216902)), (0x9235a104b6a4086a732854576839718b2508657ba814613031240, (packedPaletteRows 15 0x4f002740139009c0115200a88054025940240c2e028ec1036015ac009440e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x036638977455840347968914a75973b590456a5112228021630, exclude, exclude, color 0x6293058aba980b949342436574b35ba8a86427a021116516290, color 0x048259376a8964514686107a5376ba09a19487a132231023460, color 0x458273689a3356a564362974887a6570ba9287b021114012530, exclude, exclude, exclude, color 0x39470553b729b4284949b3807b740785a682565821113013240, exclude, exclude, color 0x3427a0654a872945b8a793705698098a9532a56821113013240, exclude, exclude, color 0x0263b734b53906a649457692889598702963b78114512021340, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x025a43489767b504483719685869675890b8656231172012430,
    color 0x8146a923b9438946a385056744a823585631a750126210a1340,
    color 0x47a83329a4b1970856067549b860514829843b8126312062370,
    color 0x428619437653a704b809a84956a078568315656a12321021340,
    color 0x082a3669494b78b43a1720573b4807562754656531182012430,
    color 0x0716956a3896a815245759308b5887069aab748312123023750,
    color 0x62753951847309186505684a68801b5797826b9421912072340,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x592b048a93ba01686a4330915b0654788761aa9213152825630,
    color 0x4297a103b646a549973505674a4952085b7a3b6321116072340,
    color 0x037a51823b8a147945b490248a560478845b962213172078530,
    color 0x06149b43a9b83a97947a2870b3b67a08698a456132261021430,
    color 0x4637a0942b934ba65937056749ab5308b7135a6112226051340,
    color 0x4358904aa6b9b5387a456ab038078945b829a56221116012430,
    color 0x597364291ab40a53a95b564b676034872b8a97a021112462350,
    color 0x06923ab8b51587294671305349a803498b75a95121245043610,
    color 0x65897523a4b3487ba887456496207369346b7ba021118012350,
    color 0x9a80136853480946656907445a0b795875193b4312221721360,
    color 0x9a6b149354635a7a9b0568467a350867b317987412221021340,
    color 0x0847283aa79506a39497645b693957a05627365421112012340,
    color 0x974802a345a9478b590568446763580725983ba321112012340,
    color 0x45739b4a8643780aa8560b7546a510856aa3b56221312012340,
    color 0x75a910a48474863938590765459a7308b398756612221021340,
    color 0x7a86247a6943896a9573574a69580346b328549021112512370,
    color 0x45a670495b3769ba530658461a9b1a0719ab587312224021360,
    color 0x36a72ab459468a6587056744a57b0638b823559821112012340,
    color 0x235b87473948257645a5b78b8a3748a2846306a001110213452,
    color 0x6534203b4b994178a78687a0379508475b29656123152012430,
    color 0x2459403778a6a459a638056748792508956a3b7321116012340,
    color 0xa536804976597b348b0861749a6758095417828132221016530,
    color 0x7334869651a957567a85439619457306a7938b8012228024710,
    color 0x652036b783b78978b4a270698b07a64b8249a56431112012430,
    color 0xa924b7314453897b595706489ab51a089a23717021312852340],
    shareMany (0x056b88b79382a763564a515a970872a27069b49b3921135012680, (packedPaletteRows 14 0x2f400940299405c8822280d120888454302a0889042280a1b20298208a20)) [(0x1844073897b550a92a5343920a48b7a0854676a82a23112917530, (packedPaletteRows 13 0x114805a2045021a804f300b8841c2426108b0426640330419500ca20)), (0x036a8586635424b09943ab5937a88a91748604b87921215015430, (packedPaletteRows 14 0x2b40178103a201d022a500524099105c440a180d09028285c0c2e028cc10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x025979843a578b0984a51674829b378b5054aa9321132013570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0665a43738459b7134a8706859a5486503b5a89112221026470, exclude, exclude, color 0x06487634a793a58469153028aa749768043a4b9521192012650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x219783a5634bb894795380ab9264456a5388b3255601612012340, (packedPaletteRows 13 0x5c007d003cc01a500f220b8a05421020a1504446403b041d8050a80)) [(0xb3a75042571628a9b93b74976a351656950a29868614213031240, (packedPaletteRows 14 0x2f8017810bc012d200e804f240991004502a20450c04848240c215010a20)), (0x2147b3a86735b8674954b0824ba7456a835837255601612012340, (packedPaletteRows 17 0x58809c105d100e6013220389034242a1081050b8225c10a60612c8096084b00a55014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07b293814a592403867b6859b74957603765ba3421113065240, color 0x3176598725a089ab8b17ab856465a6719826356201372012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7126539b8b4703945b4852ba79456a073859382a5681612012340, (packedPaletteRows 14 0x1f800f820ac023e008e600d280692004500e241510428480414099008a20)) [(0x71a643ba892b0394ab3892746a456a0738b9b8275681612012340, (packedPaletteRows 14 0x1f400f8807c102502268047300694004500e204105026405300955006a20)), (0x58634128ba96709414873273569a6075468624a8ab03112572430, (packedPaletteRows 13 0xb8805c102e00a29011408b9400c422e1805090b8423c10a59014a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x384b72392340a9475a27564456a7b650ba65356691112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5633b187a628259074607b936597670b9488943bb821115053260, (packedPaletteRows 16 0xac402e00aa9013408a94014901244150c0a84854210a088504248185304118048a80)) [(0x0216934876a489305ba45768295691759b09b576a824812017340, (packedPaletteRows 12 0x3a8015200a804f28069101c410e20430448821240c0d9006c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x6102a3607498a17b4687a15934538a64a789489012237423610, exclude, exclude, exclude, exclude, exclude, color 0x046592713849a307782739685565894082965a8341112052430, color 0x79635a714b22584746b3a656795ab609a3269b9021114053270, color 0xb288734196ba6443327685971b648710a69729a013512028430, exclude, exclude, exclude, color 0x3505bb832a2754468793a056a92b6984947ab79021113413250, exclude, exclude, color 0x3a7b970a4155814b466b37586a108964b736968012223423150, color 0x36178409b18b5646a8b639558769b410b573474012223523180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x03463ba974879285a21564a09b7928031787b56214536013240,
    color 0x0ba35ab6723471958672a0b2981204899847656143557012430,
    color 0x584093a3714025a47a96438b7824768067a5990236521617530,
    color 0xa4206382718596b78562b7a9b17b41a05678467342513053420,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3746902a27a9b583a558467b6719657a4853656021314014320,
    color 0x234607899589a716738a74306a650685481a556113224024130,
    color 0x05a4316857983a46656907474ab97405a719594132221021360,
    color 0x047593a8639560843516879681795a80a8974ba112223023410,
    color 0x0379687491a896a7b9614083a7a3a846075645413222b021930,
    color 0x390b849a47572a0b4507538465baa38985a7969221117813240,
    color 0x431964b8b97078a1a77980461567839a5a693b8132224024310,
    color 0x2846369479253a287a87591ab790437a19a8636051238014250,
    color 0x6495a86281432706a03259487405974893a5874121613035620,
    color 0x3655476263487aa970a3954b458a27464728698021113013250,
    color 0x0288345493b7627a1790a86a699476a565a2956321148014230,
    color 0x01739655349826a76a54709748830951928a756241236013240,
    color 0x0a27438ba45b9785139840b93ab5092a7983a56241157013240,
    color 0x9063798a457570264515809467360342878a98a221139413250,
    color 0x928673a28b37450ab43075618b0a2789a568b56113526012430,
    color 0x6373a85a92127905545174685740238918a9697021136463250,
    color 0xa4702b3498b5963587a430967a9087b12b97856113664014230,
    color 0x583a65447476038909435269b72016876728973121315025840,
    color 0x75ba55b342403a62326879448984b250a974890031117217530,
    color 0x4556019b4983b1768b26835099780751846a478132276025130,
    color 0x234754ba87231a958a1290487b828b7a97a3b56014559012340,
    color 0x27a3589723814706ba6ba578a66874924a52856043115012430,
    color 0x25680799aa481774963240a36b07a6b8b486348132114036720,
    color 0x2a547675817632893462a85b387854094286bab035112014730,
    color 0x9408a35a402856ab68b3914b392a68708762956124551013240],
    shareMany (0x93452356410674875418b7935668a180b94a7b82b621213073250, (packedPaletteRows 9 0x13c009c104e008e8041050a821440c298208c02)) [(0x8755a036392478616450462a97ba46794059b87549212130138a0, (packedPaletteRows 13 0x159008c1046011e900f408a98054502a2417108384814108da016c02)), (0x483538a67b047262541605439797b170a58ab278ba21613053240, (packedPaletteRows 9 0xd8108a40450226210710218425410a5a006c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9287073b9b984b36a362b07675b048798249556341112012430, exclude, color 0x7895a76140a796634b34207894b8094b9634bab221113032670, exclude, color 0x84a7532b2674a537649873526894780aa256856031115012430, exclude, exclude, color 0x498301585a2673a8693a1075a4072a982679873121643064210, color 0x09b243575a06a59b832a976b796a7b903946b56421113013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084a269ba77340648b7172b39a3b869a4b8b29485631162012430, (packedPaletteRows 11 0x6040300914807a204ca02a480f04478212b2015820ac02)) [(0x293a7238a78460bb58a07682a445610569b698b55641712012340, (packedPaletteRows 16 0xbc101600a6a0134809a084d020e501722078a03c421e20470c038424411299006c02)), (0x217b62958a03984837aa94027b465703ba8389755641512012340, (packedPaletteRows 13 0x158102c0155042e481122068a034481a220d10468813c211d9014c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x25738368256459b67a40238ab705648791ab77a103162812530, exclude, color 0x048987a9463708a9b472a982b632b7a07b13256114668021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73a92284307635659a829064745630579197856141852012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0738239bb74681973497aa5842061566108b79865624312012340, (packedPaletteRows 9 0x17880ac085d202a820f408491054242a0a15014)) [(0x04b2276865ba98653a37418a047b87a79380239b5614551012340, (packedPaletteRows 13 0x17a00ac101540268817300992014420a20530c068483421060a03030)), (0x094785a1735664b7a14292630195b86a83b245433921789028710, (packedPaletteRows 9 0x18049a4035102e8109280b8843411160855014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a44867b23887b5995133270b6ba79051817a945613452012430, (packedPaletteRows 10 0x2b40178808a201500aa501524099105c21220853030)) [(0x8207a6489b535763815a77ba26465b49608328196a01342124350, (packedPaletteRows 17 0x138808c101e00aaa01348009804ca0164815140a88454412a204f09058285c1106060f014)), (0xb67a089224a3458a7156336807975807592a284b5613451012430, (packedPaletteRows 10 0x1f4017900bc405e082f00854806a2035021a8049240))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0267517a45b8504a2992a76b98a9476b756348b132113063420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037895a45a84506a4612653b98b67176430439ba691221902b450, (packedPaletteRows 12 0xac1045100e810f28079203c8822281312088600c11220855030)) [(0x091875366785409b45a5689a372a84728a0a364b3921129012450, (packedPaletteRows 14 0x2f04158027a804d00ae440f140b8903c421e204d0c058482421220857030))] [reject 0, reject 0, reject 0, reject 0, color 0x548720a6695b8493a163784ab4785ba0347b6b9112223037510, exclude, exclude, exclude, exclude, color 0x07459879684302649227b4568b966750a825b52331112017340, exclude, color 0x07185b4ab4930883617531996356a4b0b437539612227027810, exclude, exclude, exclude, exclude, exclude, color 0x078593a9570b43ba8643719684578940b4a73a9112223028510, exclude, exclude, color 0x0a635926423908b3867894248a984a60846ba79521115015620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71643a89a508b43ba962b90467459a0b69893b8a5621312012340, (packedPaletteRows 9 0xfa007c403e011f0049408398044a00a1215014)) [(0x376413863959ba4a2742849a014659ab176b92630501552126340, (packedPaletteRows 13 0x78203c025e009e900f4107a043d00a2501522018812c30221085050)), (0x039684274a187066a874576829ba573a5b0586baab24112015340, (packedPaletteRows 11 0x4e800e9007440ba041d00a6601328099204442222089030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b74327391480686357682998b6984a08a97b56423112017430, color 0x62459573668484733276859b85184b70a94b27a013512021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x243891075748a26936a4379a5256435897698a65a601112028340,
    color 0x825470438279a436863599067a5479aa20819a575631126012340,
    color 0x0158a3849362694a79415920582a7726801a78235641365012340,
    color 0x03aa8674939267074618612a5945359a780217549512231083760,
    color 0x0479843a8a237a6546549129068aa873967053695621172012340,
    color 0x2843a7349367675a4a89510925844565897792835601162012340,
    color 0x2a759038469308a91847a35678295984a607a2546113112025430,
    color 0x214873a4789a376949a58582a4456607589a96255601312012340,
    color 0x6179a538a894023963780a42794565903813487a7221452015360,
    color 0x27538a46149789a8347572964a46560357896a82a901112025340,
    color 0x71892a9483a504a7248357096a465a06758925385661213013240,
    color 0x73a50943487958a9287146520a69280a579a38695621174014320,
    color 0x715a3247390a984a8562460a5948990a568892535661312012340,
    color 0x072946283a695849a87158a7044a5830679a75235631162012340,
    color 0x8547367863852a304791a0491782564a091562579a113a2026380,
    color 0x786a423989a504786a48635907a25107496936a55621513013420,
    color 0x623775391456a740823869876a56480a9314a8129801452125370,
    color 0x5968368074a3745234a1a4792846580913692718a701552126340,
    color 0x578623849a0a5943475419087676a60758a9a516a812221061540,
    color 0x037845926a3a974a748194a8054566503878a7355621962012340,
    color 0x659840732384a31977452062a958598375a04a648912176016320,
    color 0x148927636a2437549a86972908a44a5a786935865601312012340,
    color 0x24436530765a8079492588a1275643a7859a97131701162926340,
    share 0xb357601335488a15b644869a0575a098163a68b49412224023150 (packedPaletteRows 0 0x0),
    color 0x364820538697a648419659130aa140789345347879122250a5810,
    share 0x8a722b580325836b6a91975243ab693847a356a96701105910827 (packedPaletteRows 0 0x0),
    color 0x42807a27861a86494730952a366397a4908a86575635112012430,
    color 0xa3948715462380979438296a414653618a0682a75701552126340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2120 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2120] treecertify1060_2120 (by decide +kernel)

private def treecertify1060_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x937b5a4211465879b6b97460852a5b405677196a8623123032140, (packedPaletteRows 17 0x13808aa801d00aa6015120a88854410618010445821240c1d8108b0085102248212110902)) [(0x738a58421b4619875964a460852a59405675176a6923123032140, (packedPaletteRows 23 0x3e801f040f808ba401d00aa50132208890444222209110218605c24020893030b6804302218056b00b5105a482d2116902)), (0x8245907183569643ba6744b6751b7957b80b39576512312021340, (packedPaletteRows 21 0x11c000c8046082301118022a011ca02a4401140a8904c30121213044a8185340118114c02a5804a88292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2054781993b427475a8b3a9ab948506739ab5ba110223853140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2136a069569bb45833b8a973157985285ba96456a710221021430, (packedPaletteRows 13 0x11804ba201c881e210110488423c122e0853030880a1b02115008a20)) [(0x6b9734791a5ba41399b6536074543a60764582ab8512152027130, (packedPaletteRows 15 0x3620030097500ba085d020a8049300a9201c24020887030864043020d5006a20)), (0x8133b05694872487367a8a79b37293a56ba98465ba10221021430, (packedPaletteRows 14 0x2710118085c020d20068213280a888044116108d030580a4b0211500aa20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x36a850394875474726794689875a298305a2856112136023140, exclude, exclude, exclude, color 0x3a87245613ab74854621a75875ba053b684b159160231023670, color 0x1586907762aa5847852349aa39610584678699a320112412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b46782a42397ab9638452745aa95710756956b35630112012340, (packedPaletteRows 17 0x17c00ac0445402e9017410ba044d009a600722088a0444422211110248603c1091810ea20)) [(0xb28864a5936b1349a64ab043583158b5467a9b287a02112015630, (packedPaletteRows 12 0x2a4044a01a240910848814c2426108ec8056043b008d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa78465723a814581594987a974a606751923856320361012340, exclude, exclude, exclude, exclude, exclude, color 0x193a0687425936954a254a168a57a3898319556420771012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1844560936287a32592685349aa510754682a678b830112714630, (packedPaletteRows 9 0x138208a043c301e090b030b6402300ad500aa20)) [(0x8756104a42a5138b9349526938ab6b986a59726456301b2012430, (packedPaletteRows 20 0x8e0046202f00918027a803d201e880f4107a044d009250072202888044112108304818215320158048a20)), (0x194b8425a2b33847565797369b8a107a8b5295ba5630112012430, (packedPaletteRows 14 0x2f40158809a203d042681152806910244802208910278482320118050a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x986540b8637b217944634685a257b1849577593ab710223023160, (packedPaletteRows 15 0x4e802701114403a08450222804b3005940544202208d0c018421b20198114a80)) [(0x26814b3673a8947814537546a75420579a88a1955910223023140, (packedPaletteRows 18 0x1b80175006a4035101a810d402b9804c902e2817110a88404412e2053048b64043022d8056a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xab836514b4526a8998564649ab059837813b549130221021360, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa359586841b0b5467903568291107986437b996212413023450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x137764282896942b5a98637449851027b69b35a85650113013240, (packedPaletteRows 14 0x2f0047480ba013c901a240d10808823440a60851030880a53201d810ec02)) [(0x1422397aa4b978b538b69485b73610586279b5265630114014230, (packedPaletteRows 16 0xac4055201a820940229403c900e2201104786054242a108f04268181320298114c02)), (0x423805a96284175393b79238a8176b96781975845610462012430, (packedPaletteRows 16 0x4c8056022f008d4802a0104412e1095048b8220c109e0617014a6805b200d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2349523876b5896a17958481b6a084b679b6156013945014230, exclude, exclude, color 0x26142897a7a2b49a13927a398607639a4ab7156380461013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1673924ab2a8975498379b858a56b05874628b565640112012430, (packedPaletteRows 14 0x7010d480aa201c90262101104988154302e1095044a8213c0c0d810ec02)) [(0x1973624ab6ab57349b323b958a59605874678a595640112012430, (packedPaletteRows 15 0xe020a82114086980344802208d102a86014242e1091048a82213401d8110c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63b880bb71235672a3a36a4819056478276a45a410152428b30, exclude, color 0x748830b2ab36b9a2a39b63a789056478962a862110172974130, color 0xa03475b34297854a573687519a8907b1b8a219b120243813250, exclude, exclude, color 0x0a758b925a9026b9633069a8b6a365047824b96131251815230, exclude, exclude, exclude, exclude, color 0x1782ba2b9a65795a9a5b66a5710586472869756440112012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x142907276a83695a5867928339851b489766854a5630112012430, (packedPaletteRows 14 0x2b04178044a40251026441512008825c212e088f030b80a5b20298104c02)) [(0x1a2685479a94ba3b574237b9397b804957a78b255630112012430, (packedPaletteRows 16 0xae005e08070111500aa04550092500d2406910444822220110428484c10899010c02)), (0x879b4367b91240594752091636879056478a24865013152628430, (packedPaletteRows 13 0x11880ac013d041e8057240b910544086090304228185320298112c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0349587b4a50487a7648ba37b48b36702a57865112132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a37047895348493b79a62897b48ba163b87ab5a5620112012340, (packedPaletteRows 9 0x13480391014440220850906842341122084d014)) [(0x49ba23b63847a649b7b9418596697a80286578735610321012340, (packedPaletteRows 11 0x3e08130105500aa201ca00a2101104a86054112a0843030)), (0x3a450489274317836b975697b498b247268958ab5610321012340, (packedPaletteRows 9 0x178202a4055101a8215408b9105c4802208d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0372a6981b5458baa735210985ba3298470b6651432a1021430, exclude, exclude, exclude, exclude, color 0x938a895a2b9435734a1a4794b8390564785b6b7210221018530, exclude, color 0x3982486853aab6b13a4b92867154093b8aa7956120552012340, exclude, color 0x17574426b0b65a6b498207a9a5b120a536a2756334117012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29b18426a5b36473878a936a7b175075498497b15630152012430, (packedPaletteRows 17 0x17a002c401600a2a0134809a0844c02e4811108088244409a1815084682434111a0847030)) [(0x4a97829375683547a135a285366b908691ab92465610412012430, (packedPaletteRows 15 0x26202f004f4803a205500a644111408890444202209110228483c210e0917042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5829248186739a12a3b53969ab076458b67986b710253037210, exclude, exclude, exclude, exclude, color 0x937b643472657365b9ab1638597805194b9a85a110224024760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a67160a35279545ab97b364b25460487354537a8b10221421a60, (packedPaletteRows 10 0x2701138049c011ca01a4403110b8840c40ae090f030)) [(0x29061703b23782543757b8465864b65b843843a6a910251461270, (packedPaletteRows 12 0x2c014d402688134105a044500ae500311018811c301e1207048)), (0xb843643936295a45a877a154a2486085736165b89510221021340, (packedPaletteRows 8 0xbd005e082f01178046a803d041a2401104))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39760148565124594a2a561a5b63b9a44a179b4120332037960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57660923883b43751384627ba4984570b4a1589012291471560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x925a08371487936a86546a87165747165a0b38956542312021340, (packedPaletteRows 14 0x2710138209c044e012f004540239400450062117102882444112e0849030)) [(0x127b9a8736364055a3b69314a354b0564784671ab482152028730, (packedPaletteRows 15 0xe80070101804aa0415009e601128079104c5016241310898824c409a0601014)), (0x18370b23654a6387986a579395381649a58b87595620112012430, (packedPaletteRows 13 0x178024a204d022e804924048a054440220890c028482410aa060d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6878242693457854199b846437595067a7961b9110332032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x246570319453931a838a78a475a9762a579719856510224024130,
    color 0xa083961386942467a975a65472a48430857851935410221721360,
    color 0x4395a07a88566742615721a891835a397858276a6510432023410,
    color 0x2415a986376973458a38489317967a20874964566510221021430,
    color 0x02157a467839a630484a94856719a786a70937856532512021340,
    color 0x2417863aa7838a97493545291a4560a8537397526510662021340,
    color 0xa649730a32761934a594735641a56056478782958620112512730,
    color 0x6872103673680475145594a69a58638759045198a912234023160,
    color 0x1408a82497539062367530a979a510564876489aa632112714830,
    color 0x15870429763a348693a2a3858a751a984769267a6540112012430,
    color 0x1325048a789363a97654762a69a21a396788a5795620114014320,
    shareMany (0x235893457a18976796b89ab5b16830468576b7245640112012430, (packedPaletteRows 7 0x17002b0415808ac0256008e8217408)) [(0x852904653473415278937a6591ab8ba872965879ab10126026430, (packedPaletteRows 3 0x26401b004b408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x18792323473a87698a5a56835a691068547749a56540112012430,
    color 0x48210364725a1a5946a378956497428a983725a65630176012340,
    color 0x354a0687697189245548124a3779a70546892a37a811263023510,
    color 0x4a29083773545684a316962a97823a25678862a16510451012430,
    color 0x14230875726496a876a4938165a98a945769a5215630271014230,
    color 0x25087193328352a34655a6874a689690743978a6a610241741250,
    color 0x8293a7596814653a458294a34189a056478765296730112012530,
    color 0x87940826a2355983773196174a3a65426a8195464910427012830,
    color 0x283503a7927486a436918416577a925587aa75915610326012340,
    color 0x02399756a3742473865a8481926455a0167869a17810352129340,
    color 0x9586038a5a792a7165473586a267567918a381694910223023150,
    share 0x6437a3b1352a97456a9b96787958b084653928514510142023170 (packedPaletteRows 0 0x0),
    color 0x235083186a70149458a3705964a53067458a75188a92162926130,
    color 0x47052a62a518634784929835a13759468a78a5475630112012430,
    color 0x310a2872391a56898432794669547a356988567356401a2012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2128 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2128] treecertify1060_2128 (by decide +kernel)

private def treecertify1060_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x847547b9918130a452a750692481395a26075ba9a012331236740, (packedPaletteRows 11 0x47001740118208c0425021a209704266082b022d4808a20)) [(0x749b52879b80839561634a3061488b29a301956b6012526132540, (packedPaletteRows 16 0x4e003e101f040f8107c0425202a8209408b98004902e4415110a848540c2a0294a20)), (0x51749756967340a912a540692481834a56075a82b012331236740, (packedPaletteRows 9 0x11808aa013c48222116c40b6085b022d4810a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x308702a456b7859a578790431b4289590b43aa9112423132570, exclude, exclude, exclude, exclude, color 0x250474581bb96765981863957793623780a7496014221821450, exclude, exclude, color 0x7a5b265b031a4584195807ab23a4821089b7960412337237140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05aa82b448519320ab496859a6437466570362989b12113035240, (packedPaletteRows 13 0x78025a042d00aa440512088880c3022061101436203b0419804ea20)) [(0x064b542aa57589106379529b713487476a0938b71612163032540, (packedPaletteRows 14 0x2f40154806a0424c02e5017240b9104c40aa120b044582153040d8050a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb427a158940932a73897937854a1856057a98a5241513031240, exclude, exclude, color 0x258763539a9186a7b61364b75b428750457836a014223024810, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04752a6b6458917a47959410692460b7a359616312123032540, color 0x7439457a1458a99b280869534694160753827ba212315031240, exclude, color 0x4257b24a0954a1ab349a82b75b98756085a9316313112072340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x041b738552a193807846aa684b78a9b9ba023b766526712012340, (packedPaletteRows 18 0x2f40095004a4025020e601728038901c4116180b09018240c11260292c4016045b00a54808a20)) [(0x597821842a739402663a7468a5a41980657b63577801213531240, (packedPaletteRows 16 0x5c045e00a690134109a0134882a211710248481c142e0849030b6203b02254814a20)), (0x6389020aab6b128495429465081b48a06578a9567932113513240, (packedPaletteRows 16 0x5c1036020e9007402b9205c500a2049090b8285c112e084ec4076043b009d4808a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025375b494814850a46836a19576a23b760a816b6912321032450, (packedPaletteRows 11 0x5600a6900f4089940444416210f0488818440515810ea40)) [(0xa379401859640a2987a8345a76196452760b82636521513031240, (packedPaletteRows 16 0xac045600a2821740259403c882e20490c0b821440c220296c40b60833021d8056a40)), (0x023947a5491381a4b688940563b7825190aa57895612523032140, (packedPaletteRows 15 0x5e022b0057408798034881e280f110b8843c41221207042880a5b040d8054a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x045459b6899a418a3810a7497ba3b809a372b16212351035240, exclude, exclude, exclude, exclude, exclude, color 0x2857364830a859467398615965a2176a65a94a9004223123401, exclude, color 0xa758b4a20349a79a3498b6579b4827b08b39265121813031240, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x073481a9675a94b9a98b5371ab7826703725665621513031240,
    color 0xab982ab732193a6ba353049683948b052746586204116514230,
    color 0x9a46182527035b7284387564bb682b608369265471513031240,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7a95410b32579b2675645b29a680731964061034321421350,
    color 0x5274618459231b50b65786547a78447823981302613034250,
    color 0x27648586a391757baa758645236025b654b81301427042130,
    color 0x76982751a23498b24a9b87417656036857b31402513081240,
    color 0x486c649a339ab792ca9c467420acb23576561201319021340,
    color 0x4587833162c9a78a5756a29736970917a8b61305221021430,
    color 0xa569478942a856505674487967698376a4941301223023150,
    color 0xa872b56a43768ca04516b5184572874519481301423035760,
    color 0x48519b71c48ba7557b646c5479c1026735a93203612062340,
    color 0xab7965823657c4a43b766ba280745847b1c81902123049160,
    color 0x6c5b7391276a42693a45b16c9075623958594702113013240,
    color 0x27532a87968145431076a897563a875645481301624052130,
    color 0x9a62438c74a83b741694ba45757603a78c7c1801312069340,
    color 0x867794968544a9325768a6718187052869b53403512021340,
    color 0x5940b5b24364c836c41b86c4b76053b51ca11083221625340,
    color 0x75972941867613446857a8154b89095723863203512012340,
    color 0x834a2647a7189985304651265b358696546b1302421012830,
    color 0x2478ab3b87924ba626495879805679b83a561302113013240,
    color 0x484279a935a047894815752a8607a37859061032321512340,
    color 0x693438c41821c78a5634b4c1956707892c892701213076240],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2810565b473685476380745ab7825a737ab19b4106221a21680,
    color 0x378255944667b7826b3852496b180749a456941102113035780,
    color 0x2533486869a18297130574a96b89234a6864569101225054130,
    color 0x7268532a1b94783a6b6b8a537417656053982b8102513071240,
    color 0x32795b6a67843b79b54ba95264866750b25a756101312021340,
    color 0x75394454a6128786a250847a1b6907562a98669302113713240,
    color 0xa13576879b0b48b23849675948162b908657365421713031240,
    color 0x9748639457215335058764952948387a8a619a7101226026140,
    color 0x734518495b04ba965ba073446198057629675a0621213731240,
    color 0x45a77367165868493684a9785b1a0845b3427ab201213053260,
    color 0x93a0254a60b9b896a490b3526584075613b5a8b412123632140,
    color 0x2463b6737b78a4984a0138a9b47a32a9b754689106221021630,
    color 0x950434546728137b86837b56127aa84056a1b68101226325470,
    color 0x2538196a150378b94a657286ab8957109b83681443612025340,
    color 0x12659434a741849778b2956ab51856702a8b6b7303112052340,
    color 0x69281a73349647630234875a38928659946585b701214021670,
    color 0x8625ab891274936ba4b95374175957607ba286a302113015240,
    color 0x0a97b1336a23494867837916a72ba86870465a6104221821430,
    color 0x283583aa7b9481b274475b82aa9757606ab537b103112025340,
    color 0x13b947a7455283384b658479581ba8908b93a67201512021340,
    color 0x84472597930164589067854a5248607a3876956132321012340,
    color 0x9a26b38607814837703a546ab28680ab6741b56132124042130,
    color 0x8a38b4b6134aa8397b4a285b1649657097a2b56203112012340],
    shareMany (0x013827ab37948950b6379b581aa589394a0b14875642521012430, (packedPaletteRows 12 0xac045e008aa0072806890144212180709068183c0529a006c10)) [(0xa29515b67a406378b37b08354a841a560279864a4b21413021650, (packedPaletteRows 13 0xf4802a0815020a805310298215c0c2e028ad0036204b041d810ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x473a0175290948a734b5a6837179b5606ab929b221513031240, exclude, color 0x4a7b8497941087528a13b4765b3a279a3912b56023551013240, exclude, color 0x17398255475983b920836456a5b187693b6a7a9062113012750, color 0x145349878ab2a9268a30475b9751a78997a2550032114614230, exclude, color 0x5384a96426198a16690b7358a43ba50442b95700312a6524130, exclude, exclude, exclude, color 0xa68385a1847326647241a854ba6527405319ab4005361201382, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x143780796a3a2382786089456339851ba97946275652114014230, (packedPaletteRows 14 0x12900d28029104441222041050a8245c112a0841014b6805b042d8116c02)) [(0x673b24979b54a173a4885406b9572a8056719563ab02123632140, (packedPaletteRows 16 0x6c1046041b01038028a083d00ae6013280b9102430221209048381844050d8210c02)), (0x12487039a939728b3a808a4b39398516a05475ba5652114014230, (packedPaletteRows 13 0x178202a013cc02e440f12078883c421a208d04498213405298216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13a604949558a7257683a04956710675b32a659242113013240, exclude, exclude, exclude, exclude, color 0x73a096428bb5744b6a60485394b885a73572656121213031240, exclude, color 0x24a80b36a863931a08349a539852b9064751856151224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23aa18b47670b2a758648b053a561940756937588041213531240, (packedPaletteRows 11 0x16009a8813402692034301a084903096204b04198114c02)) [(0x0b39a831718420b7261457386951a6727a0876b56a46513053240, (packedPaletteRows 15 0x5f002e821740899404c902a24151102882544092120304448184b10258106c02)), (0x423b8a57a194728a8273689b04619ba06577ab369702113613240, (packedPaletteRows 14 0x13010b4802a012ca02e481722088844441222047090a8182b0415810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x931227b90475128643758696587bb91057932a8846513013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05853a28a50436944a638956498b7560a987393121213061240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b951068a8403ab4949633825b7a671b57a808725641512021430, (packedPaletteRows 6 0xb0407410998054a00e120d048)) [(0x728394a736b409a381a6b6940a18a68270657b865812321012340, (packedPaletteRows 10 0x1f041330049204c4826211310498812430120917042)), (0x243510869746729a3a97408a564284175b3077985631512021340, (packedPaletteRows 10 0x2b04134806a201c882e2093090682434111a0857014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x625b0b974639742897244a90b4397a0657a56b5112331031240, exclude, color 0x193497878676548593405a297684212586a6356023117012340, exclude, exclude, exclude, exclude, color 0x08915975ab2b4306984373ba49246aab7064547321512021530, exclude, exclude, exclude, color 0xa23747381980369872364857ab179a8a2046560024116514230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0354468987a25a30b927a6a2548b7b41760a8b37b713512021340, (packedPaletteRows 9 0x138204a803504165009120188234240a084d030)) [(0x1327b054a75098a24846a439865b7915670982366562113013240, (packedPaletteRows 11 0x5e402ea0074804a085cc00a441714078845c412e2055090)), (0x47650b82864304ba92a83b394756968176056a92a812513051240, (packedPaletteRows 10 0x130407440ba083d008620870c088481c10ae0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x341897a25674198a9671568248535607a79466a021334035120, exclude, exclude, exclude, color 0x02483ab497954a1795783250ba97b01a95b7856312415012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1637023678480b945958a25b7648591ab60b97835643112012340, (packedPaletteRows 10 0x2f004d4806a0435008e440509088284411260615014)) [(0x3b47193878560a34928b5903b7851670758a47b25621412021430, (packedPaletteRows 16 0x3c101e022b00574806a205d0212500d240a88134301a0a1104868223410a60613014)), (0x983710b879aab3946256365809b3a980657486a25621412021430, (packedPaletteRows 9 0x158404c010d401e900728018843c302a0a15044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x524a0b581b0942a734797498ab19756097a63ab132513031240, exclude, color 0x74840a998602935738a6a62a563864a92918456131552021430, color 0x849497379a20b1a66b04b8a37ab4b079a216965131276023140, color 0x24913a4517875a69b57b63aba6121760a7b6436054223021450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1869305aa4b0491243bb6a49584ab1856709b6837823112026340, (packedPaletteRows 8 0x3a80452026804d280a8605c140a0617014)) [(0x08344827b75180996b3a249865719b4657029b635753112012340, (packedPaletteRows 12 0xac085504228111402991024482a22170c0a84854142a0615014)), (0x467910849a50a24a2673a79658859a62670b72595631513031240, (packedPaletteRows 12 0x4c1026041301178021a8035009e5003108b88144122e0847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x745401b9b60297629a3597a4b16a4560ab258ba231513031240, exclude, exclude, exclude, color 0x3149a289752487b474658b9a649526705297665081513031240, exclude, color 0x84730797a5b9a5b10964b53b2967650a94ba656131224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x187b3946a0943a1245bb7a42596a9185760a53629623112057340, (packedPaletteRows 10 0x308114808a08450092500114038905c242e0a17014)) [(0x027a894a5194807b762a475b38915ba576035ba26832113015240, (packedPaletteRows 9 0x178209a0424a02e441110888824440aa0615014)), (0x0a3645b6a19480728b3875a4267186a576065b839a23112015340, (packedPaletteRows 8 0x7a04550092600912048845c30221211014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9637a42b1045b8718448675a8156b8308256a56235912012340, exclude, exclude, exclude, color 0x91609b6a0a4948b1a49837667ba17560327658b231213073240, exclude, exclude, exclude, exclude, exclude, color 0x09513ab648016948876925a415a957602a967b6323112052340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x435a38a294660841a97866705421649037858a737912125052360,
    color 0x92483617556087235297830496476a30865a69455a12119034270,
    color 0x03486359483987526a9766a147032798350a856472112240a1530,
    color 0x7215a048a840932a73479837594a469756065a289812513031240,
    color 0x8a443a67376902a3427890984a566575087729866511312021340,
    color 0x6352921584794760a53470a9361769806577a982a841213031240,
    color 0x372517682a79a5401468092675a6853098a491a66815332032170,
    color 0xa87154364672943569a602157893a8637892819a7901432021460,
    color 0x2758496368580371a373a4076597a520a58a41895611224024130,
    color 0x243770193869a379586a8549038a6520a87647855611224024130,
    color 0xa0606398a217948856a34856091947a5067783259742113513240,
    color 0xa9397127630482976a858a04631459706576285a8541213031240,
    color 0x265a438773867940aa83530a1586897a309274659511426021430,
    share 0x7843a035856042a893ab69261b355b6b95029a4b5611482021430 (packedPaletteRows 6 0x1f400f9007c203e081f020f802),
    color 0x429710a3896295487a385a65096589307687864a5631412021430,
    color 0x04481972957a60832a8a384679761545a9087a656521613031240,
    color 0x9358107a70269387a6427a8645a416539708625a6541812021340,
    color 0x8334a545620a74867a90923765a5873769a927855611412021430,
    color 0xa2354396689865703978a09485132837a5297654741a124012630,
    share 0x94457326a672a7809872930845b65840567683a55612113013240 (packedPaletteRows 0 0x0),
    color 0x733219859a6204a7365736059a871a50687a85265641214041230,
    color 0x6448279385993170a58a084759752640a8639a565612321012340,
    color 0x438562877a96215174594508735619a2a4638249a901913038270,
    color 0x496534357726084948618096a526871a597837a55701223123460,
    color 0xa410384859276a385a9785490329678065a679515631224024130,
    color 0x8a10349760847937598479682aa417635a0698a55621612021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2180 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2180] treecertify1060_2180 (by decide +kernel)

private def treecertify1060_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x593871a0289347a9b78344230969581067458ab8b021152452730, (packedPaletteRows 10 0x17040d4089a010cc01a21070c038241b02294816a20)) [(0x5ab89723361163a49ba6867903938a70764582984812152052130, (packedPaletteRows 16 0x5e002e08170101804aa4055042a804f30089405c881e2401104b8185b10118108a20)), (0x4a5963452788031765b38120947189407645869ab823172012630, (packedPaletteRows 14 0x2b8009a00aa8055202a82154086a014ca026440710888212c0c15810ca20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x746b43525a91a3b73a7420519ba4057468a755b623112012730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2386592154b84796ab38506754a954142b8769b31701127082350, (packedPaletteRows 18 0x2f04058083a801d202a810d28069104c482622151080828441222085703086044300914806a20)) [(0x2138a34578494738b58ba06754a7592b5a8459166b01221021370, (packedPaletteRows 12 0x9c2055021e501324038901c40a6180105098225c050d804ca20)), (0x6138a34558424698a987a07654a259b497875913b901221021360, (packedPaletteRows 13 0xda006c1036021f005540839801c481e204b08408284c0c2d804ea20))] [exclude, exclude, exclude, exclude, color 0x6859723a96104835b60756448695b498245b79b302112412360, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9b77a2186b81091586057642b89aa2b863a8546301325952310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x507b495842613657a89763a085a9b2618077a3496021423132450, (packedPaletteRows 14 0x2f401182099805ca02e44131109882243006090304238184300914812a20)) [(0x0657138b429983467b43517059ab1297608879ab5623125012430, (packedPaletteRows 14 0x2f04094806a0835021a804f22098a02421260917030a6202b00a14814a20)), (0x81645a5979a03a8465ab6270583b9978426b48176021331231450, (packedPaletteRows 15 0x4e012f004144079400490124415110a882544082089704228184c05118056a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4ab05046399341829a5670489b309a58b856a2a121226856310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69374458742a39a891568048a5905217137682a021326176340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5b182609173504a64507596b3a97697a84762b18012332932150, (packedPaletteRows 10 0x2b400f8025a402d022e0901014b6202302118048a40)) [(0xa592617886a352b07450b596b316a60b98a7ba969721337031250, (packedPaletteRows 12 0x5a402d0206600528049100c4106204903046202302118048a40)), (0xa56281b992b35840745095b6b37866074987b4628721331031250, (packedPaletteRows 14 0x2b8015a00ac2056022b00958021a802d201681031026842240c118048a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0986447945962a38a15048352475063956a8b27112231035640, exclude, exclude, color 0x368455729b97160471528a4a43046589b6a4289121332035610, color 0x2809418736157368679a53849256740847659a9031221524730, color 0x24716b376a817989504676ba923071a8a938494013224823160, exclude, color 0x528467a8a7315945104763a486970548a652870012332632510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8637928657a15389a844039534957057468a6294b702112412630, (packedPaletteRows 12 0x8c0446009a901540259403c882a2043048a8215b022d8056a20)) [(0x16246938b8939b7ab367024587b51057468295b85803112712630, (packedPaletteRows 15 0x26802b040d4806a0124c012441312098884c4226209708438243c0c118108c02)), (0x94558184a392968b7360657462795347608861a47b31221021350, (packedPaletteRows 14 0x2704138049c01252012810b28059105c480222150c0a8425c0c29810ea20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x975864a5abb63268065848b271269407b731914431125025380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b491038a8b2a6497650765482a4b357408481a35b31221021360, (packedPaletteRows 11 0x3e021f0057500ba085d00a6500708488243310258112c02)) [(0x093a184936727b854b64509a72ab6893507651735641221021340, (packedPaletteRows 12 0x9a403d0226805530039405490221097030880a43401d8814c08)), (0x01373768b96482907a994ab762b4a29ba60857135641821021340, (packedPaletteRows 7 0x1cc02e5007120388224302d810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x724a89597440a73bb783059326b9094a275b656131521021430, exclude, color 0x03475a45782b5604b8487a52b8893670a71b398131225021340, color 0x5376617a252069547a4864382a98463714a8789021531031520, exclude, color 0x729453954787b3a660a979b57680465316a243a032152612470, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a7316a176b98454a97369742663597026b91b40021583021a3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3314b8487843a69a7056749b6527503b8b81955761221021340, (packedPaletteRows 10 0x2b8015500aa084d022a804928039100414220906c02)) [(0x49b7107a6ab3249879306574b249a236708a93b65651521021340, (packedPaletteRows 13 0x11820ac010d4026820d280891044480620470c0b8244340218110c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7a613044ba518395b1056746427996483b496ba201325752310, color 0x2694087a3805b987949b586b723895707513656131226021340, color 0x754a0986a79213823760a1385a056478297a8b8361152025730, exclude, color 0x183a8546a7737b3a34056469b1056487b427657202112614830, exclude, exclude, color 0x124089b87956386986305653b109658ba752456432112012430, exclude, exclude, exclude, color 0x23a9014b8783378a056748b67279ba08187396a461221021340, color 0x469283a46a783574085468a4137103ba5b762a31022165b1740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x185b34694073a989475a7068286a1708a4949a655623115012430, (packedPaletteRows 13 0x54088a0134a02e481322038901c421e208d084a8185b102d8114c02)) [(0x492a1887b0736a5387b7b0462945b607328b56985631521021340, (packedPaletteRows 13 0x9820bc010d402690134409a0844a02a440d10418813421298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x309a254656799a86681a776a484185095837287102243134560, exclude, exclude, exclude, color 0x798a263931740a49564981459806845725b768b532112012630, exclude, color 0x1746293b0ba7a8568953b39671058467275b956432112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45a8971089235042a2a98085647364860a497167b621331731250, (packedPaletteRows 7 0x4e4016900b40898884c4226204d084)) [(0xa659401835624937ab5a994a0882a560639851657831221021340, (packedPaletteRows 9 0x17820ac023504228109300b9102448122117030)), (0x046438a7b6a27b35893848904ba589679130a1ba5621552021340, (packedPaletteRows 11 0x56020ea0094804a0434c02e500d22038813c210a0a0f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa57b47a5640268b6a204635658193405788b521132112034760, exclude, color 0x7124859a686985328572576043b94769a891443021331071250, exclude, exclude, exclude, color 0x217969bb4376495463485379b34a637a50a1b3a051221021690, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48507193860347697359a849865aa2896016576231521021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a440a9386684739ba850765498b237a088931a5621621021340, (packedPaletteRows 10 0x1f040f80239405c882e2409108682414111a0857030)) [(0x36469280529a7b138783507654b1629a3081a3b98051127a72350, (packedPaletteRows 14 0x1340135006a4005041a804930049402490262413110988454302a0a15048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x067a984a733249089786893ba2a74879a04a656131221021430, color 0xa3107045676ba8137895076548973a08458a996221126582370, exclude, exclude, exclude, color 0x5697384276145919877198a46a802a76a895636024521012540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23a137b697495b7b5a58064a679048274719a89051321421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b9b15383468409785b0765469a4b209538a31765621621021340, (packedPaletteRows 11 0x3e082b0057480ba085d008e500f220a8814430220911042)) [(0x91783049b3524a956a708564a462b63b4074a9138251221061350, (packedPaletteRows 11 0x3e802704138089c025d202a810730079403c900e24050c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x645914956206374a78508654b298a840397351987831221021360, (packedPaletteRows 10 0x1b040d8084a042500aa4415120b88444212e0915030)) [(0x65a79b798b0a136356808654896a72a0b8743b191821125052360, (packedPaletteRows 15 0x5e1013004f4804a014cc02a500722098904c4426208910228425c142e0909042)), (0x2a3418b9763407a5a690765485b497954289713b4801321521360, (packedPaletteRows 12 0x6c2016080b010d440aa0845022a804728068605c211a0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8743b5472968ba870685496b4725a607ab16464301321521380, exclude, color 0x7541889526046875076542687940937895148a9331221021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x97186542145387028a7058a6356a9a09654479626a12332034180,
    color 0x0a69374578a3274955968830a72a93848a9054566511221021430,
    color 0x07239835a4865a4198a6956704245a83628978631641127027350,
    color 0x3245a689a730736518947950865647036944892a6112112042350,
    color 0xa974302686a14a983568950a61357057468298a57832112012930,
    color 0x21546849a65609a23a80765497854530478743188931221071360,
    color 0x52a4824968a06149367076547691aa40798395a71781125052360,
    color 0x0185739484992386a6565074297a54a1708a76845431226021390,
    color 0x2a431537869094a786905674497a23705686a1839651221021340,
    color 0x072845195a39584867a960243a47654260719a676721331031580,
    color 0x09349aa8528594667a3460758247a3a5709751835611226021340,
    color 0x784330769588429a36a74a650829485021679596561132a021340,
    color 0x75184029a96967a3483750865428129a8073a4185461125072360,
    color 0x0865179337423a948847a0659a265725908a91875641321021340,
    color 0x237438158760a95698a056749a64257096816973a541221021340,
    color 0x098a14596738164465a5a208371896805a992675a521332032610,
    color 0x684509a98745a122375576049a248072398196a38231126076350,
    color 0x985423716580a368185797605449a57a069484a93712132042150,
    color 0xa4370534896762a846397576044a6199738985a11921125025360,
    color 0x34a62853687097413978a760549784069a8532968512112042370,
    color 0x46970a723565038645878416649328357902819aa912231017540,
    color 0x138634755874a86973a056744a695650a9878913a921221021340,
    color 0x27948a758a5419389535670442a560346283a9181861127027350,
    color 0x73195a3872768049a380a497a24658039a5659735641221021340,
    color 0x78041339680597aa9584a9676785493a720157635621621021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2192 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2192] treecertify1060_2192 (by decide +kernel)

private def treecertify1060_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0249775189543695b866970284a3847368705165b821132032140, (packedPaletteRows 11 0x2e082b011540849204c881e24151086848541229820ea20)) [(0x42365981ab8074a38abb74028979a438065ba1655621132032140, (packedPaletteRows 12 0x4c105e0426a013300694034901a441314078844c4125810aa20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x423751bb9a3b89891a7584b98a571085a9a8556021732032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a830414927649679530265a4a457325a709556121376032140, exclude, color 0x07847514973a94b85950a74a94b593a50b1b656221132032140, color 0xa446052187b8b7a9901647883746687a052657b312231031240, color 0x0a582596864043766587419a67433b857074ab7112231035260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23864147478b9a8739609b26488b6979b37a72b65601132032140, (packedPaletteRows 12 0xac011d022a8043300b9200c40a6108105056082b02158048a20)) [(0x4376a124289b957a57902457a893a648539795a65601132032140, (packedPaletteRows 16 0x4c105d1006600d280b92034882e280310208285c12220897042b6083b022d8056a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4127948695374697150a8749635887a2a869556201336032140, color 0x41273b564a03979a149ab473b7a689a3a791b56201662032140, color 0x38472584a90b4756a79b584ba2439ba2281a959101335032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42791b4295046a97a6a8b5465a2ba6898365956301123032140, exclude, color 0x03971b4b278034a87589a3b8b9545760b8a79a9421113035240, color 0x4b397264a7b49716032ba946a4958967729a356101362032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423759b16790a4818a6809ab35a15b70896398465621423032410, (packedPaletteRows 10 0x2f0085480798034a01e480f22098905c11060610a20)) [(0x067149b772a3594a9b1b31a50689a2509b7483675621423032410, (packedPaletteRows 11 0x56082f020d4806a203502262213102b8484412218056a20)), (0xb6324a514b79860358608a723119b7085ab8a2475621453032410, (packedPaletteRows 17 0x17a00bc103e012f004d4806a080d021a805530099204c502a241305098224c108d8052a20))] [exclude, exclude, color 0x027491a6953794a81715806b658502694756a56321423032410, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x423651ba743879971510b795386b92a87856456021423032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4376812425bb8a9a31676a38921560a867585a745601423032410, (packedPaletteRows 16 0x9c045d10268107402b8a054481e1205084b8285c1202089704278183b02258052a20)) [(0x31b8472146505a4a76824b65659b3905ab8b2a6956a1332032140, (packedPaletteRows 18 0x2340138047a800d009e6011280892004501e210f10478811424261081050980a4302218048a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3659137495a489a672a65871a202435994a5756201736023410, exclude, exclude, exclude, exclude, exclude, color 0x376418a4a3098b89767a19a137a879637234556201492023410, exclude, color 0x764192853064849aa945b5341905768128b5769102332731840, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4577b146a9893508938052b7b589709842a236786021143234150, (packedPaletteRows 12 0x4c042d202e810330079405c4206205305098211c0c29810cc02)) [(0x49589146ab553707b3b0578ab87920784b2238766021143234150, (packedPaletteRows 16 0x4c044d202688134109a010cc0225011220b8840c40aa108b04838183304158114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x463b7a1a867b909a06492ab289765927197b880321134243160, exclude, color 0x453067992789206550b78296b417856978b15a0321443843120, color 0x081349a746286b28a6b94a9781157860b763a56423312017340, exclude, color 0x30584a996b80a569475317b98a8712501425b502213a4134260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46a8b7a6957061370a265ba7640378292583a50121445243160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3ba4153a87b6054a60428395784ba2605875b6729021113823640, (packedPaletteRows 14 0x1f0107802ba205d0416804928069200c421e091503056805304258112c02)) [(0xb734359686a6054ab04283955841a260587975a21a21113823640, (packedPaletteRows 15 0x5f00030217808bc024e009ea00f4807a203d021250071026821540c25a006c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0837173584ab0b598a89572462497293a80972a55641135023140, (packedPaletteRows 14 0x2f04158106a0445009e441712068840c409a0913042a8185b040d8116c02)) [(0x083a152a9498b957878b950a67423390872b27a55641135032140, (packedPaletteRows 14 0x2f00454806a0445008a50152407888344206204f090482834122d8204c02)), (0x04231569a8ab07598983724aa3b95b92570278a95641158032140, (packedPaletteRows 14 0x2b01178044a4025021a500724039105c4106204d09068425c0509810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x96553a29b7873a349870271a59067485b879a42203112815630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b1830a963b29a78574976540b798b6036ab8a185621132023140, (packedPaletteRows 10 0x1340098087a0434a022240710898481414260613014)) [(0x07a4158b653829629849743a054897b320978b955631125023140, (packedPaletteRows 11 0x56801a9003300694054902a440310268483421120911042)), (0x091875636b523483461b640852437a6874a0359ba921572027160, (packedPaletteRows 8 0xbc084d202688134109a045c442e0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a676989b4439054a325843a7831a78ab07b839121612072640, exclude, exclude, exclude, color 0x48173959584965a720786a97864539a785a1656021132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08459a634720786a37a6894928456935a027656131257023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08941a3747826b0a5643748a5b6b47b6580b3a575621123023140, (packedPaletteRows 9 0x13a008a010cc026501324099100c408e1205044)) [(0x03a845b12759540643a1693a8bb6a5726308369b7921829082510, (packedPaletteRows 10 0x2b40095003a400d041a440911048842441122043030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0167698259983041a53184747a382a70734a689521625032610, color 0x491534776976874530a94566b42965b7a851956021123023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0632a7b9289048a382a4b6979a198ab0ab96756314612012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087a19344982b60a79837596682b4925678b36a85641123023140, (packedPaletteRows 8 0xc025e0086600f28068840c408e1215030)) [(0x08a594b175b2478196a67a05b2a5647065b3876b5631223023410, (packedPaletteRows 14 0x2b40178089a804520228113300a9204c5026221310898821c40921083030)), (0x098a137b4592640a8753a7b96b849729ba5b93875641123023140, (packedPaletteRows 10 0x30085440ba010cc022501124068840c408e1205048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03348abb742675477160a85b6aa9034b6743b56121552023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0342169576780b59878952a6a3829297830872955641135032140, (packedPaletteRows 15 0x5e082b010d440aa040cc012500924049105c482a2103102682434111a084f030)) [(0x03421975b9a806578b895a74a3b24297830872a55641135032140, (packedPaletteRows 16 0xbc0856021e9011402198024a01a440d120b8880c408a109705098244c109a0605014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0372a49b8b40a59b2857a94b389798a097a8556141735032140, exclude, exclude, exclude, color 0x351b7246a474a5473a59b95b47869750a971b6a021123032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x083612897540a5699546b4297b982630176b956341125032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0358987a9a62846427974208566a437a3570979a5611132023140,
    color 0x0431457a6923580a9788724a659a86787a0726195621135032140,
    color 0x062359484397a452476a780591a78987a03839a25611562023410,
    color 0x064438a9a86927582a4a37093516a790346279365611552023410,
    color 0x206503a8a7949754679346059857265048a3716a8a11223423190,
    color 0x4721538686aa49874305746aa74592a9578693155601123023140,
    color 0x23a5048a46379467560479a898732891a03a31985611226023140,
    color 0x72480a5968aa71258309458aa9365831907951325641662023140,
    color 0x0a24961053065785a1568479534794726806a9428921331734250,
    color 0x04345aa5297843a7887924056927a28093a728955611135032140,
    color 0x38a560a9834267494154293a067948a071685a755611283023140,
    color 0x25a880137a9074a6419179538aa62934860498755631225023410,
    color 0x098593616a4247074a87a9853287aa843504a7595611239023410,
    color 0x02641a38367a59754259048a89576739506a87625641132023140,
    color 0x341780756a342768459a14034a597026587986a56521123039840,
    color 0x03145265847a8397487264059a47328076a7291556a1135032140,
    color 0x467310393565784954a078642384a79685709983a921112026540,
    color 0x1773843a35824606a154586a97a2698197398a755601225023140,
    color 0x2a65436a34758407835063759259a90867484723a712112016850,
    color 0x27741a983a64850891617925a853663587a9564a5601432023410,
    color 0xa7150938657564a643647805742588064294381798211230231a0,
    color 0xa81498672435793a53a64908754a8276a95895165601173032140,
    color 0x15034836798a76915809a54728765a718037a3965641229023140,
    color 0x6913a537a7584927608974a5276898a0926a53965641123023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2240 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2240] treecertify1060_2240 (by decide +kernel)

private def treecertify1060_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa13836b67832049ab790978136b297898047b4565641226021430, (packedPaletteRows 10 0x2b8015880ac0856022b008340838901c42261086c08)) [(0xa1b8376653720934a9a73501b6b2a97075b6a4655641221021430, (packedPaletteRows 11 0x2500a2601128089201c480e210f03086404310218210c08)), (0xa17834668952ba3079870b5163b25a8059a484655641221021430, (packedPaletteRows 9 0x158103a803c440e210d08478183c050d9006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x38a527165474965296291a7046739a5836468a8021731031590, exclude, exclude, exclude, color 0x17643665277459a520a84375487189a36535898032112012640, exclude, exclude, exclude, exclude, exclude, color 0x74605a38a4207b399497ba5a29b58b97404b656131221021430, exclude, color 0xa360988bb207353640716852b87187536b56a76114224524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91a308b6b7a8273b58973ba106a89362069a84655641421021430, (packedPaletteRows 10 0x1f020580469401c8822181104278183c051d9006c10)) [(0x1957a7b6328083bb7542038a5639a5148057b84a5642112012430, (packedPaletteRows 13 0x178209a8035202688134109a0154c01a5015120a8823430121094c08)), (0x27a4349982b1807b4868032697a167b07846b694563b112012430, (packedPaletteRows 9 0x138807a011c480e2113084a8242b2015820ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4b2154573987012a870a84b7846a05846798bab331152025130, exclude, color 0xb25775573996a839934028619a6506847568b8a302112612730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a850476119b62893467a95401b7693308b4627a8b21231035290, (packedPaletteRows 12 0x4c0455402a901540899105c421e120f05078183c0521820ac08)) [(0x84737b9b8159a07a985042a98b9a52b2085676a45621154042130, (packedPaletteRows 12 0x8c0435008e600324039103c481e21030c0b8421b100d8206c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7a55172413860568450a2674136b8a097887994412332032510, exclude, color 0x06582427413a05a7562b68414879568470746b833b112012530, exclude, color 0x3247ba185613683540a35b7b736a897642a5756021165042130, exclude, exclude, exclude, exclude, exclude, color 0x470206b8396745854a05a27732ba567408648ab121331531420, color 0x7552871b46088945a01495648697036498642963212310312b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a748553b475936a648b165098aba428910b9ab8921726021750, (packedPaletteRows 10 0x2b40075001a081d009e280911048823c300a088f042)) [(0x81b5350a9862a098b9684047913a7a450b4684656b31221421530, (packedPaletteRows 9 0x5840aa401cc02a501722038903c42161085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39a039a4577a49753818753068b320768b46556621421021430, exclude, exclude, exclude, exclude, color 0x69b35a52734628a58978401361698ab61946529031224147530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a4953478623b845397a70a68b867985610969a5621452021430, (packedPaletteRows 10 0x2b40178081a044cc02e2111104782814108e060f014)) [(0x0b6493a875923874aa98b18b073817575019a47b5621452021430, (packedPaletteRows 11 0x560826a017408698034a01a480d22098884c42221085042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb42a7867ab352701460586773b4a80624956ba6112331038270, color 0x5b34a01236381779842b8a38753b068457a2448901152752130, exclude, exclude, exclude, exclude, color 0x0844913147285369a5677b60497b54690b71b56123352021340, exclude, color 0xba7054361b439a6a98168075273880a56b46598231421021430, color 0x69789b4525b043394557618725384807a3a4903101221827450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x983b750163729645369a514937b273a6485704650701221421630, (packedPaletteRows 14 0x2b02138089c0245202282114088a012c882a2217108a8485c122a0615014)) [(0xa59b3ba7816836bb98414a59732389a6705484650501221421630, (packedPaletteRows 13 0x15880ac1016021b00875007a402d021e501324088a01412220857030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5809b4143637ab2836635072ab6a181a6b465a7702415251430, exclude, exclude, color 0x97466787922a01a9041568758a46308479a49b1132231034260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36890a725147b96b8659026b8175b13478905a855612332032410, (packedPaletteRows 11 0x5e0826820d4086a0144a0064817120488224212a0853030)) [(0x3a8904125147b5a78ab902ab8165873478905b595612332032410, (packedPaletteRows 10 0x26820d408aa0144a01e44131106884242106090f030)), (0x372804594a4b92589a610a9862658a3478a05b685621331031420, (packedPaletteRows 9 0x158407a803d1006820f4087a010c24261095042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x871256ab5b919ba8b6839a55a27829467039267031173023180, exclude, exclude, exclude, color 0x568a72109b8593570685b212459ab70964847a9412291064750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x584693826a4107a68a3747a59138372a927464659801125052430,
    color 0x893615942787084a6a5361920a377610a79582a95634152012430,
    color 0x14278a5395a0a743884693679aa73815074689856526112012430,
    color 0x47a25678156683402980385497a614750891639a9712213035240,
    color 0xa14539837a9234875a48073159268a998547a4566901221021430,
    color 0x0978489743113560aa53527689a946262a8708a95621145024130,
    color 0x91065898a53236774a335a71482374967a480465a801221421630,
    color 0x093a3a94862487a8736a870639251897945014655611226021430,
    color 0x017a4a859249583758a93a7106823966907a84875631221021430,
    color 0x733a0594591126738a85790863a264a8989a60555621142024130,
    color 0x746a893a315326809957410756a39750867494575621a21021430,
    color 0x786907a34982047569346a9738a523882459046a5611a21021430,
    color 0x635705414760938853aa817346328679a85604657921421021530,
    color 0x9a8543936268405347508579365296aa084717696711223021450,
    color 0x523862479803a416a79195a67393876762a90465a701425152430,
    color 0x19744389a452853a737a983a5106a286978695646501221021430,
    color 0x56780134372a03498946725a497348267a1503968912219051640,
    color 0x4379623376a1054a89a68a0537a18590574688975624112012430,
    color 0xa6780962379403256546547819345a997358051a8912231017260,
    color 0x98738596528640349a3203497637465067485579a412112012830,
    color 0x2a8401a45357986a81590542166937a4368075647612932032810,
    color 0x620931379803a7495683816597275a6795820a855641421021430,
    color 0x35896592a7a4923237a148360996378620817465a701524146530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2306 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2306] treecertify1060_2306 (by decide +kernel)

private def treecertify1060_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x94a862332b5135a84ba0174698a489727657895b5670321012340, (packedPaletteRows 15 0x4e201aa003440698044a01a240d10868810414060857030a6402b10058214c02)) [(0x184465a2ba5097b24a7b7146897a695376592b815680231013240, (packedPaletteRows 15 0x4520228113402698014a01a241711068811c21020a15030b80a1b20258806c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xab45371374526849709623a961b7294b3b64969021513051470, color 0x31447a6259a964a909a3754976818a717132b56250263013240, exclude, exclude, exclude, exclude, color 0x3570b32986109845a917b686b25787b99816356442321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184a92b38b609a44596b734a6879681625923a5b5620113013240, (packedPaletteRows 15 0x5e0422880f4088a0124881e211310208283c122e0617014b6403b04118114c02)) [(0x175638a842504539a84b392786a7361467528a965690112012430, (packedPaletteRows 17 0x178102c013d402e820f40239801c482e2217090884204142a0917030b80a132015810ac02)), (0x643207515b698278a7438964a5b7a867950a26935941213031240, (packedPaletteRows 13 0xd820bc040d20128105280891004502e211510298241c0c1e028ac80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x769832797084316436bb4a6378a239b2ba91ab895610124042130, (packedPaletteRows 13 0xf820bc083e021f004d4086a0154420a108105056202b0415810ac02)) [(0x12a37358503468b65a4b96a273a78b14a589276a5640112012430, (packedPaletteRows 14 0x2f0205500ba084d009e600f12098810414260857030b80a4b04218116c02)), (0xa326745861b7439947b09b2583b15964ba7279655630112012430, (packedPaletteRows 13 0x15c00ac1056042b01158028a401d021a440f10848420414158110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x234753890ab562ab9797635971a4479a65a2756110246041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197883427b6034a694935b562a8764791a8793755620112012340, (packedPaletteRows 9 0x178108a8044482e221110888810414120617014)) [(0x75ab2a3928413084734580839a618a279b5a74656510921712430, (packedPaletteRows 10 0x27100f8205a802d04168113280a9105c212e0897014)), (0xa634725924613084787930938a61b57a928a74655810521a12430, (packedPaletteRows 10 0x2b04178089a4035021e6007280b8843c40a61097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x96a3a21598a8963b588459236281545720465b6021416041a30, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17406a3856037a6785257849a9a8418756ab856423112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0259367671343980592488a74925156b8707859aa541312021340, (packedPaletteRows 10 0x1b10114102a0134a00e20490c0684834212e0897014)) [(0x02b989695134a350ba2435ba46291563a7076ba96741612021340, (packedPaletteRows 14 0x22a00b4102a0144c02a44111408890444422210f10248604c2116060b014)), (0x3b290281296403a9586475a648737589b60ab8626741513031240, (packedPaletteRows 12 0x8c102e040f00575001a405d102e821540229105440921813014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06872a4423519430878aba8b74b175a57603ab729b53112015340, (packedPaletteRows 10 0x1310055006a4035021a8045120288854242e0915014)) [(0x815a964a35607b834493b7596ab497a3850263a96521712021340, (packedPaletteRows 13 0x18408c1046022300434801a044cc0164401140784854210a0849030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x274b6868130739a49374a952b58b37618923556140562021340, exclude, exclude, exclude, exclude, exclude, color 0x4270a697308516714567a489548754908614aa8132623032170, exclude, exclude, exclude, color 0x2783a46429a398951806574895711758a385656410326012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237817686a90391b7546582479495a857609ab85a143112052340, (packedPaletteRows 12 0x2c405e080b00474806a081d00ae4401140b8900c4222108d030)) [(0xb4570a81486a493839578945629617837502a3676521612021340, (packedPaletteRows 15 0x5e802f1017820bc084e022f004f4104a0454900228150c0a82854122a088f030)), (0x915784aa3b809b47b434a87952b475837a028a976521512021340, (packedPaletteRows 8 0x9c104e0206900340859400450222407044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5082a8b2737652843677496305b851919b896b3a691021a351270, (packedPaletteRows 10 0x2f010b802aa803d04124409120a8884c408e0907044)) [(0x084ab5765194208a4b335ba4797194a57602b7939732113015240, (packedPaletteRows 8 0x8a80450422810540269405c502e210d090)), (0xa4780b63b10398a87392b94876b1674576096a2b6523112012340, (packedPaletteRows 8 0xad0056082b02158089c012c2116088b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb7646529685b43763497805a2b9389719a534571102240216b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4215874396a0793849a76a2897646a581a5735a26510312021340,
    color 0x231897a765404935a58737a369a389249859a6476510221021430,
    color 0x01957639436832a07282649a57a875438907a5866541a12021340,
    shareSome 0x2745a9618393a749b47876a5924915b3760a62b56501512021340 (packedPaletteRows 6 0x2f04174808a083d021e8057280) [color 0x354a34a52b1768ba48b73a619a6b6750b768276202113013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x936589771a40426157443859a6527a82897a81376a10523023140,
    color 0x0a8981a67423201218434768595a9761a907639a9542613037240,
    color 0x2a86527a5014538734967943a5457a692783461989101230621a0,
    color 0x0946a18353754024983a3684957514857606285a8a21213061240,
    color 0x597a358418502734968979731a85a329627a64658610421021430,
    color 0x79830765649a0248394a342a985684937602a8576511512021340,
    color 0x294572883790186a4387446579a749592386a5395610621012340,
    color 0x0647925124aa908846a7384659a8164276059a826531513031240,
    color 0x87299386450a6293475034a576758644a89a29436a11213071250,
    color 0x074868a95a14902942a7984356165985760236576532113013240,
    color 0x8564a23369a59a0784a8607385197249327646549810125712630,
    color 0x755a2194296092768342787345a6654615996a83a810813031240,
    color 0x23350878a169048a572a96572816947693059736a741512021340,
    color 0x47a438263a70215696579612848639a587a2a5749810231043560,
    color 0x4897356839574a2a4286a3948719a455760256797602113013240,
    color 0x3a87a6556290483583106874199273a4753651977310221926580,
    color 0x8aa93492a0739456345745086a9267823a9357615618125012340,
    color 0x839a71439084536794847658a2a614737905a7626521512021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2308 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2308] treecertify1060_2308 (by decide +kernel)

private def treecertify1060_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x237a649b98508245a73801749245693b17a159ab56b1662021340, (packedPaletteRows 12 0x2c011d200e880740208a044442e1201044881844051d900ec02)) [(0x038a749157893260ab3291864746567a380829675641552021340, (packedPaletteRows 13 0x740279800ca02e24130c018424c12260885030b6405b10298214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x26a049938b89767b17284054758065b9a513256341362021340, exclude, exclude, exclude, color 0x3764971a540485a38b75b389a7a859205938b9b221413021470, color 0x7b90836578289643a7094a846583b107392a756141552021340, exclude, exclude, color 0x83571574348609a8709482b9ba09b27a47a95ba221413031680, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38296ab79150b3a2a741049b25456b5039aab9755641662021340, (packedPaletteRows 17 0x7c007c401e080f00515007a4045102282114088a014c881e180f09078420c051d8204c02)) [(0x927a0477531b839389b801942a46513a807629875641552021340, (packedPaletteRows 13 0x13804ba2054a00e440d102b8605c142e0917044682153202d8214c02)), (0x942b078248a16a3374b8135b09a5b70958a6a9245653172012430, (packedPaletteRows 15 0x4e20230209500aa041c881a204509078420c121e088304288184320098214c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a020916984ba5635b805643ab96568709a9b527b21213831240, (packedPaletteRows 12 0x4c102e0106900740269104c3022120308488183b1015820ec02)) [(0x085ab4942173608948538a659b67a298740719a55632125012430, (packedPaletteRows 16 0xba803502228057300192054882e2807110b8823c40860a0304838185b10298216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x078a5854273b093534967189184578a08ba45ba112223034510, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b78a016243875ba643546847a5867093582ba0021213531240, color 0x8b1b45284836467031a6795925532a78a97816700a126312403, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0648759834295830154ba26349783b4a725b0b361921116062580, (packedPaletteRows 12 0xac023d4026880f30059103c481e205508498244c11260855014)) [(0x0839754187b2395b4b789a4b8902467650a879365621312021340, (packedPaletteRows 14 0x2f04158101a40550412810f300394054441a208f102184254142a060d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5a93343976497176a96758a3484a2874604651a021115052930, exclude, color 0x54b07993189546b458206548978a18650763786321312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0983b5a358478a24947b82015967b193a08a21935641275021340, (packedPaletteRows 11 0x5600aea0074806a043c502e2217104b8813c301a090f044)) [(0x09436a9853b786249378b20159b7a193608a21535641275021340, (packedPaletteRows 14 0x2b00514809a044d009a600928049103c501a240d11068813c302e090f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x94886a37153204246704698a7510586762a3856751312021340, exclude, exclude, exclude, exclude, color 0x7b305a6571463959788647b4651648093b19898201352421370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x426b0675a39a39417a43285769b7596ab708942b7513512012430, (packedPaletteRows 13 0x9a004c0246008a901740859403488022811102a8285412220847030)) [(0x3b7a6988ba105b4249519847ab456a87590971a85621662021340, (packedPaletteRows 12 0x3d001e200f04078043c0125022e804f240791004500a0603014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0938364317a406a927a958b873167850748a965521412021430, exclude, exclude, exclude, exclude, color 0x23595683180798a580ab237759078465ab275ba443112012430, exclude, exclude, exclude, exclude, color 0x048634177306295887a459696a167850a379865521312021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b144789b0589a4697587605b4a4320187a785b15612335032140, (packedPaletteRows 7 0x550206440d12098481421220605014)) [(0x04a88161357390b6b793572968b9196b7802967a7a23512052430, (packedPaletteRows 13 0x95004a205d02128055300a9402c902a441110218422c12160847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x073558b627843a43769630553b94056a68a45a6112221071430, exclude, color 0x74a3595767848567349865a689206817196a398012325032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a679247b4a90527459416a673106827851a79a521335031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x258a3748a916047937493724184653687a919a289501162062340,
    color 0x394676882544572018506a5739a295076a87a3481921113036420,
    color 0x07238855416a379239a8963725956167850a79686541412021430,
    color 0x087564a781924389a9512a8407456a305799a2755631662021340,
    color 0x0257685136449a8a9848249a054a57805619a1325631362021340,
    color 0x012aa4678243709684795784a2465793186839565631512021340,
    color 0x0183997a83a65046597742659824889a120a25375641316021340,
    color 0x2987976a584734a096894042816746530a789a325611552021340,
    color 0x038475a17a64692085972327895aaa895709a8436521413031420,
    color 0x24750396974839a75a73408a4245638a1079a8525611662021340,
    color 0x35a90958a177839524660a854746518a4099687a7421312021350,
    color 0x04a3378a6982407795462594a8465856910568232711312056340,
    color 0x423769675198a53659820a987156483a106a89767a01442142350,
    color 0x467893a53a9201457a457058426135a87043a7896912231018750,
    color 0x2889a366397051a2472494658a735797560976533a14a13018240,
    color 0x2a68489391597643aa43745629895136807723a85601512021340,
    color 0x3647015635aa021848685431799a5584260748a92912723073610,
    color 0x4235079248a68437a459832756a5989a5706798a5613112012430,
    color 0x84a30592490a71537844837a69674298730759a85612125032140,
    color 0x4657a928471350a3468072639a156a096482a9486983112012430,
    color 0x46839354803257aa7366285749576791680286a99a14512021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2312 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2312] treecertify1060_2312 (by decide +kernel)

private def treecertify1060_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x12b597aa758358906450a9b6796b1603ba7b63878a32112012350, (packedPaletteRows 12 0x9a8015200a804912068824c408e180903046402310118108c02)) [(0x14959876b3404a62776328b4287a1b64a878a639a720113013620, (packedPaletteRows 13 0x94084a012cc016500b24098904c4226208104436402b1015810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5244863197875664734958ab9409a8269653aa7120113053240, exclude, exclude, exclude, exclude, exclude, color 0x4a1298657a0745639a28771839a874198954a56330662012430, color 0x08b9763b475836a88b209796214308766735956224115014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06234ba89477a83ba6929ab717369987b06ab7265643112012430, (packedPaletteRows 12 0x1c043520225007220489024411220450901824132015810ac02)) [(0x12330696b48a83947b8873b9ba97198b70679b465642112012430, (packedPaletteRows 13 0x5480aa2015009a5007220a8a054302a0a1504478212b200d810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x92346a78180347a60a275a157680b4567265b56348112012430, exclude, color 0x3520696285b721a9b89a7537a97654088b9735a181263036210, color 0x9a704b326a1378473970aa1b6980ab696b92a56243112012430, exclude, exclude, color 0x0b36728a6983a35b239081953b8704ab95a275644a112012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a7a838b0968436ba7b9a139136740b6a81849b5642162012430, (packedPaletteRows 9 0x54802a0104502a211510208282b1015810ac02)) [(0x724b0a94810385669ab96ab83158a8a4590a89645632112012430, (packedPaletteRows 13 0xfc007c203e081f010f8047c0115200a804d22038844c24158116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x96558aa1269748467361582a953764084873ab1130221023450, exclude, exclude, color 0x0a78bab2194548572580919357950ab77249a56343112012430, color 0x204776183ab53a454a27881ba457840695246a6630112812530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x126b5377a98867a4b945834506a86910764584a9b952112012730, (packedPaletteRows 12 0xc02152022881540869404c8816210110438481c14220847030)) [(0x276a139a86439487b95b4b516383b6204b5a84855610221021430, (packedPaletteRows 9 0xf4807a083d020e480d22038605424020893030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x84972332580375a646687152568b5a7984a5479110321042360, color 0x972a691b87490648bab3a2762a48067458a8787310261421930, exclude, exclude, exclude, color 0x837b1a8323a49679a4a65839253b04ab5948756610221021430, exclude, exclude, exclude, exclude, color 0x437578b6029b85a543251678967461a37bb6a56130882021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51b8a4339760289748b7995a36256640ba8476857631221021430, (packedPaletteRows 17 0xba005c40061017040b804aa800d20268203402a9805c902a241510868825440820a13014)) [(0x1984416374b72a93665372b159ba80895b6a96b45630271021430, (packedPaletteRows 11 0xe00a6900f440898044a022440912048821c241e0901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b60ba12946943543127658a956b4597a09a4278b13612052430, (packedPaletteRows 10 0x1f400f8207c0415040e81172805910045006108d042)) [(0x6b1a834a5689701546a497a2395b4076458284967b21152028630, (packedPaletteRows 14 0xf01018048a8055202e821740299202c482221130c0a8421c12260881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa600275a147858944a90671459058467892a596332112712830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2694798a5865b4743651b4a7578a2356908b8a190910221721640, (packedPaletteRows 10 0x2f004d402a9404c880e208f10288601c210e0887014)) [(0x26057ba9b560932437539576a851b17934bb432a8910216461250, (packedPaletteRows 10 0xb4015808bc013d402a810d40248903c421e2049030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x50a2b967753a43561359776a5b34790a98716b9210241631250, exclude, color 0x2a4142596583437573a463876a65a8799783289010251671240, exclude, color 0x20699a576ba843767ab35687b23487018ab59a5110225821960, exclude, exclude, color 0x4871a6a5230a48694865a725390574689a65756310221921430, color 0x05a9a328170383473758a1738a745a90a824565492112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3987139691a02a5674687395a75244578165a6482610223053190,
    color 0x35a8664972a14986879475a214983057468a98577220112015630,
    color 0x485a2a467280137943539568a96387289a1987655610425012430,
    color 0x14a40717359298167a9236049863450647889246a635172025130,
    color 0x052124978a63785895a1924774a696574084a7519833162012530,
    color 0x1875a982303468a7495a3596395616074582a6975642112012430,
    color 0x9376864a1490273a547a5357962a93858764a4966510221021430,
    color 0x3a59281867a483201a1450956379a706458624a99514273037210,
    color 0x763853683974279069a48537254a86074581489aa901221521630,
    color 0x638475352868023417994763397840564782a649a710251915230,
    color 0x064569a7828794334655860792a86a309548957a7a11221021360,
    color 0x287a5971604693a854939576a3762607458195a85641221021430,
    color 0x06693415a94728a539437a3795231864796015648510225721430,
    color 0x248935478a51a837467a949608916a5639aa37865602112012340,
    color 0x5273619347a9506a82a544852765409817aa89738710312421350,
    color 0x7657698345202495a642861595a38a37864891274810231013750,
    color 0x723a59867350928937a4a93686534056478a98762810112615730,
    color 0x56a7713450298433a6547618248a68567a3683959310221027540,
    color 0x4297427a801368584a6756931583a69a478a86245630112012430,
    color 0x2a164415304267879856193a9573aa7869282a955630471021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2320 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2320] treecertify1060_2320 (by decide +kernel)

private def treecertify1060_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x29716053b67a849460839475b9a76748a168613b5a01223423190, (packedPaletteRows 13 0x78802c045d02065015140b88454142a084101456401b0415810ac02)) [(0x265b709863254294613967859875ba48170398b10701243143250, (packedPaletteRows 18 0x2b00858026a2035021a804f30089405c882a2087102586054212a089501456405304298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a57488a0967362970685846a540951a9785aa5121247024160, color 0x0b7a2745a80b1643768595a146b18a2068a5786342513013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2950b468364a7b4680a6915b3685945a027b1a81821331032460, (packedPaletteRows 13 0x158087c0115400a810540298824c1122061101496203b041d810ac02)) [(0x6370907b128a457468943605756a15068baa39261a21213543270, (packedPaletteRows 14 0xe901141099804c5022221310898825c24161091030862023042d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa572378a759b013089765b91580869a463b8216421213043250, color 0x354905a3972546106874575a616731a92697bba021234143250, exclude, exclude, exclude, exclude, color 0x1356b73a98464678630258a791278ba9b64a7ab040113213402, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02386751496428107b4856439a7948a973860a955631572023140, (packedPaletteRows 7 0xd200a821722068843440861091030)) [(0x2b850477961971458463678405a489218a56956a6b31223923170, (packedPaletteRows 12 0xac0405402e9017440ba085502026011220388804410e1213042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2747ab16b5483ab9985471a5a982357860857a9031221025340, exclude, color 0x61380b25a446a14638427955a843a95680965b0021312532640, color 0x4770365923a548b45948a023a879809617a5668121532027140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb28938b1a57087a9b657265948475951860a7b625614a12021340, (packedPaletteRows 11 0x6102f02178043a801cc01a440114038821c409e060f014)) [(0xa8153b75378279401469036485b560689576859b7941223023140, (packedPaletteRows 10 0x2b40158802c2056042b00958026a011c408a0913030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x51494b6b7505a4b90965137a692709b4368714a721321026b50, color 0x5a79868443b506740497b186a920ba86b674a89121523032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x261458735b808759646807a5b9542a0691b97a347631223023180, (packedPaletteRows 11 0x5e022b008d4086a010ca02e210b104588154212e0909030)) [(0x2917ba8568409764145809a66a492a06754341787831223023190, (packedPaletteRows 14 0x1710175005a4035022e6017140b8885c422e208710258485421220611014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9844a5a567075a987096558762607218ba98426112423013450, color 0x269054348507a64687a95a54829761505693878131223023140, exclude, exclude, exclude, exclude, color 0x4930861897045a68a931735176874690294a856721552023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0685319914bb70a73a28564b49ba818739027a855634512021340 (packedPaletteRows 14 0x2b020d5009a4035020a805128089105c500e2053090b82214109e0615014) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x2546383a7554460749865a584276018a8367a98101223a23150, exclude, color 0x0591149a8503a73675849714b96592702738b98423813071240, exclude, exclude, color 0x073b74a5b829018a9a45b42a8b1839709715a56341225023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0945628391983077a27b5a49a81b5b198a0823ab5643512012340, (packedPaletteRows 14 0x2b01178046a804d02268049300491034501a220d108688234408a1207084)) [(0x394886b2574320aba07458b369815107b8aa52965612513031240, (packedPaletteRows 13 0x78027a204d042a804930049403c90124411102786014211e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x513287a6a5464574630a4985a29518461a7796329701213023650,
    color 0x9538a7634154087560a6382575a81820a976724a1621413023450,
    color 0x250467a9a376458463980175a568217469a83a917801223123450,
    color 0x694a20521a8609546037864515a67503a19873a27931214843260,
    color 0x834a5526995072a461698745a9731637180278967001234143250,
    color 0x87a5039538412a84646364790524587906158a597961223023140,
    color 0x8aa9085657120476a4672694856a9537810179459431234023160,
    color 0x8a70396167829817545453a6a258465a409531469701223423180,
    color 0x2574a8963719804953046a784a9520879a587a355611223023140,
    color 0x854296869209a573609a4835548a67a0416a34286711213034250,
    color 0x09975568a237409a842687598149a7a3180382a66514512021340,
    color 0x9667035a3415029188425869477458638457079a4912132073160,
    color 0x847839493711962a5462756409653845678a21785601239023140,
    color 0x46a7098237630a54964953741a238786520845a65912129017630,
    color 0x7359863951828514a469a47532a561a9308a48796701227023150,
    color 0x7314967351845074608934656754880591756a89a921223023140,
    share 0x8423657b996240756387965447183b91480a594b7a12315031260 (packedPaletteRows 0 0x0),
    color 0x5378569172471054637694858294aa5689018a369601223423170,
    color 0xa203413a680675979985672a278943978106598a5641235023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2336 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2336] treecertify1060_2336 (by decide +kernel)

private def treecertify1060_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3495837278417657a065ba289162bba469764b58a520113013420, (packedPaletteRows 15 0x1e200f02178043c011520128811300888444411a2057084080a4320258212c02)) [(0x32754376b541b6278068937a91a24b96a84846a9a820113013b20, (packedPaletteRows 12 0x3c0125400a821340859802c90122417104080a2b201d8108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa3647559726a9682a3695694830498572781b58130142024130, exclude, color 0x7596473826a84b580193457ba79349257845682130621b19630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a2434b97658b84952897a36b539a07a69579b645630112012430, (packedPaletteRows 13 0x15c001c0435102a804d240389014440a120d04878210405218204c02)) [(0x4b58937677a92a24b3842509598a40754862a94b1b31112085730, (packedPaletteRows 13 0x18046a405d042e8105402891004411a180705078211c0c19810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23729684614376049ba75795a3a8725661a5956150124042130, exclude, exclude, exclude, exclude, exclude, color 0x6357258964354604689374982a9a4851a845bb2110223031560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b59247a45337b97a4917036ab932650287494568b10621a12430, (packedPaletteRows 9 0xba00ba805d200e881340859105421060a03030)) [(0x384925778a31b89675b0576ba1a498592a578b365610321012340, (packedPaletteRows 9 0x158082a8024c012500924049101442262081014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x26a395782317848b74186a594576052a37a6556430621012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06853277b9418b5b89629b8674459a79860925b35614312012340, (packedPaletteRows 9 0x158047a4035008e601510428485421060895014)) [(0x0687194a8b64ab97236295a3783b8ba8160948525613412021430, (packedPaletteRows 7 0x5e010a820d402a9403c48121817014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x20654b94656271824371a56ba97562a0a758b89110994a74210, color 0x1692a49832b6b687348972a789076485839b74aa20113013620, exclude, exclude, exclude, exclude, color 0xa4b23ab985949735329765a7b31567808459756610412012430, exclude, color 0x9475347924358a6472a8695a98157860b35a756610312021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x914a68b31562638b854517498b43906547874ba5a530221921630, (packedPaletteRows 9 0x138809c023e0086804d120688114122e0601014)) [(0x56b87a9173a2906a9383094692b6a0654788a7b54013221521730, (packedPaletteRows 12 0xbd002e2017040b8086a013cc02e5017240b9103c48220855030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26b5542388a9443760781965769ab94857a18b92a910241071260, (packedPaletteRows 13 0x17a005a803d022e6007280b9102c421620470c038481c21220901014)) [(0x874b05937146aa934249a5b6b16759ab67067b295623112012340, (packedPaletteRows 11 0x46802304118108c04460123004f410494054881a2047084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x566158abb3437680734a5b43a878064b37a4629012221471650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x719423a58494873640a296578175aa3879192a766530582012340,
    color 0x17a8923236a378754320a94664871506487a95864605112912530,
    color 0x758663556149393a48902467319a70287534a298a420114712560,
    color 0x729a882a64593547601627a313798a87469964a16530182012430,
    color 0x69455a3315807a68a69a08193473489980a454652712221041630,
    color 0x187a35954a84653964709146787a8a28795839616520321012340,
    color 0x3a879747869043562535039aa4986506478198a24621162028130,
    color 0x03a71983416485837825476946759913a7079863652a612021340,
    color 0x2609682a875323475587349681946471380953a4a310215471260,
    share 0xa2783319b0a979b68294b6874781b15786083b925664312021340 (packedPaletteRows 7 0x56802b1015820ac0856022b0095802),
    color 0xa54793a892337842498538761a7a6290847294566210125015430,
    share 0x79622a934854182987483b795a574895760ba537a510213013240 (packedPaletteRows 0 0x0),
    color 0x3857258827679a3a93705a6928645463a87632949a10112016350,
    color 0xa83053a13566098748990746976830564788a4724621152725130,
    color 0x3954618435a2678640783645724a58651a995a71a810223023140,
    color 0x94493a83672342859026451a6a578836759a68195710172026340,
    color 0x504757529190667832640839a139808647594a858932112614730,
    share 0x78875624343a9b3492496758a5847973810396285610512012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2368 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2368] treecertify1060_2368 (by decide +kernel)

private def treecertify1060_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x19a7052834605684a29473859669731386720ba75624115013240, (packedPaletteRows 5 0x1148079803c482e2057042)) [(0x74903b23954a1684268b835a0414a9b20a6598695625113013240, (packedPaletteRows 11 0x3e401f100f8407c083e021f0095240b84854109a0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x34743956507283960b51462b18592607b98a169127134024750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a938ba6943436b7a162094715b280a5b988b7955614367012340, (packedPaletteRows 10 0xb02054108a0104410e204509068422412020885014)) [(0x476289ba36419380b8a0ba3956356b062a89a8475625421012430, (packedPaletteRows 8 0x1c203d401e90034407a0854a0060a03042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x92349aa5430562870a627897894709a163a5756112346014320, exclude, color 0x0224985749856317671a20378a850419a195756334682012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236034b4825106859b7987467589b872630a95675614921012340, (packedPaletteRows 8 0x2c0456008e900f4083a015440860857030)) [(0x294347b78a3608a5bba10276a5183076418896245631552012430, (packedPaletteRows 11 0x560226a0134809a204d021e500d240389034301a0917030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4978387580564a1a03297a529362097579a5156213481012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x316903875ba0b62b48195476496a527b6a0a87215642531013240, (packedPaletteRows 16 0x3c401e020f00958028a085500a6600f28098a04c4826209310288484414220611014)) [(0x7a6923838b74a0915807465bb547803b56a298ab5614231013240, (packedPaletteRows 15 0x5e021f008f8029a8055202a810d30098904c4426211310448601410860611014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x04326998a756a774903b6651a717b20a8924156231554014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb04a06b375290349527395a6795161576808a2476813412a21430, (packedPaletteRows 14 0x2f0817810bc045e012f004f4088a012c902a2415108a8824440960845030)) [(0x029a47b37526304b96ba35727391a1756804ab698615412021430, (packedPaletteRows 9 0xb4402a0154c0265015120a8822c1216084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2676ba37579b04a5536899381619853b8b39240018712521760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21675a523908b468bb19045749b87072b3a387a15634521012340, (packedPaletteRows 13 0x15880bc0816022a9009408698054a026481314098604c11260851030)) [(0x297a83526107b68b7418075a89654072b36681ba5643521012340, (packedPaletteRows 10 0xb01074809a204d04268055300a8845441121209030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x097a26849561a48158347a09651973807567a836562421a013240,
    color 0xa5679a852170928450473956819642304686834a9032115413270,
    color 0x15a43798490782645830a256a5961687a493649a2702113613450,
    color 0x2940187a46857a63994305978a8a36278a5066546513221021430,
    color 0x4980872274a106593a56a239875a77145a092a645633816012430,
    color 0x7940246386714758aa5a940891a76803596568a36523112012340,
    color 0x79804536537816a3810a7936a34974a2895918a55622146014230,
    color 0x73a0865476598439a30795265187a291608462378a12413021450,
    color 0x79805682904518a461a49567a284725a39891a735633126012340,
    color 0x367879565740256134a98401a529834506897a47a413221028630,
    share 0xa7423b7783a8b41656a14596083a8475b27b268a5605136013240 (packedPaletteRows 0 0x0),
    color 0x437902635746915828308a763995a274805568a4a412613017290,
    share 0xb47239a827b19a843a827956315b74765089a85b5605112012430 (packedPaletteRows 0 0x0),
    color 0x139429829437a358534a7869685a9750681a78625601254014230,
    color 0x368407957924563a807814a629a58783605539a16514221027340,
    color 0x486371764762519543598207947282968a483594a102113053670,
    color 0x963a74738056a497218405768a79130528aa15825624136013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2592 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2592] treecertify1060_2592 (by decide +kernel)

private def treecertify1060_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x0b472ab9847380b6495157429aa9684873a602975631182012340 (packedPaletteRows 11 0x5602269017410ba0434881a240f10838604c212a090d030) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x46258a8704793a8ba036287175368904b5b4576523112012430, color 0x10647456487369ba2368957b53919758b0ab65b320112712430, exclude, exclude, color 0x48a5b73ba20578b690637416714b02967b12656231553013240, exclude, color 0x084792643b5aa8534956807658a97a836b1b8562311a2012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a62083436789a57916381720ab930758699a2475654452012430, (packedPaletteRows 9 0x59001c020e00aa9007410b8844412220847030)) [(0x26b742a389445061563907653b8b9079281a91575631425012430, (packedPaletteRows 8 0xac0135009e600728078903c42120853030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0635a7947a05214b789431aa69b926701769a56432551013240, exclude, color 0x089a279b1b383a9772ab308a896b04799862a56434112012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04923873796160b89b469487b256775a290a87535614321012340 (packedPaletteRows 11 0x5e022b00455004a0455008e5011220b8840c109a060d014) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x082449ba69a3a7682065918a9b95680a7a25856334112012430, exclude, exclude, color 0x7a4039386289947a074a8ba9548327091276556251136013240, color 0x5b79a5478563482330546a681b0146282ab876b120713421750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26484a3377954b387180956495b6a5b0687a78130910221521340, (packedPaletteRows 10 0xb01158027a203500ae441712088841c211e0917030)) [(0x50392b66a7a8243758470b361863bb7186529475a610214541230, (packedPaletteRows 14 0x1701178049a80450426600728098a04c4826221310898823c301e0911030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa3107a9b0ab126736594728756539a7079625b1424112069340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62b39529714767a5495a2b0341369075486847a5a903112612730, (packedPaletteRows 9 0xd8206c012d200a8057300b9104440a60613014)) [(0x0b7693546185291a7a87b90643a892908738713a5624551013240, (packedPaletteRows 14 0x2b0207480ba205d022e804728068a0544412210d10468815424060a15014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x397b8a670a6341698049a69b4820a9b6ab83156124321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x175428972063889752390576683a1a064989a4755634112012430,
    color 0x147267326097a857428a0536693a8a084579a8565634112012430,
    color 0x064824a3475a5067189978524a5a9781968708396523362012340,
    color 0x345a1579638286587490a9471628965047878a344910223623510,
    color 0x38a045329a793a67a46075898792462930a156875641125012340,
    color 0x047462553a80621a7198a473a86359a82108719a6532564014230,
    color 0x2950184a88a6434754703596967a368735aa53977310221621840,
    color 0x944067a6515a46893029837a31859a7480685a965623112012430,
    color 0x8796503435a23a97a5904976133241859817a645a610226124530,
    color 0x3898354279314056479457689a716a82a73a92765602115013240,
    color 0x08486a3596732589561629741a54674019823497a710352124360,
    color 0xa77938a8429450738651263969378156a972a9465601452012430,
    color 0x598a639754a28566443018759278a6803193a6740410224123650,
    color 0x4883769572754645a96a03187294a0516875a389a910223123540,
    color 0x2443a98651a477a9882973063176967948aa98265603112012430,
    color 0x78472375a6a0948961093647a945705928a936a25621153013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2624 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2624] treecertify1060_2624 (by decide +kernel)

private def treecertify1060_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7485a0436625b74ab530691537251b8146708b8a9031223721450, (packedPaletteRows 6 0x1f010d240891034121a0855030)) [(0xa370b8924149657658380b2937b1578974b0646b5623112012430, (packedPaletteRows 9 0x15900ac2056082302158089c021d02221211014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3aa51304938686b770b1a53b973a4805765b297612241041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2ab609a3797345a435778549061820935b1851b65641227021340 (packedPaletteRows 10 0x1aa0154108a0134c026481722018843441260911042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4617b59a5708294a0a82b93a6b8096275398a783125130315b0, color 0x074786a56904398a83a95249585816706a72326142213031740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x258a64b36057a84b4574173a68132130598798569b01227321540, (packedPaletteRows 9 0x159007c015540024811220a88454412a2057030)) [(0x8b67a8936165a04ab85245765126905273847ab89402114712360, (packedPaletteRows 8 0x8c041d202e88174084a013c481e2115030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x890b17326a7464937a90b2936b079b86a541956413221021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8159476a92705654830856494651901a86779428b732213031250, (packedPaletteRows 7 0x4602069013300988254302a1207030)) [(0x075189695270436454a62857654a8814760a4879b732213031950, (packedPaletteRows 8 0x1a803d022a8043108984214120a0847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6a5037379314842b38659294a8b895041564a4b0211b6526130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa673a1726397549680891643b4a988764059154a5b03221821730, (packedPaletteRows 11 0x16102b0415810ac020d201a810d40249101c42221085048)) [(0xb9517a738b609894503845ab74a85206b496a3914721123032150, (packedPaletteRows 7 0x5e021b00534086a0144880a108f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x06a872a8093576874153a947a61876404918556231265041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1a295698046a737a828705399563104785a7a8295643112012430,
    color 0x9573a9846a072535841623054a23a790647187688411295026130,
    color 0x548397563208417a79803645a1269760458485a69a11223023710,
    color 0x27a7695361a8904957394758683a740853654a128301132426170,
    color 0x23495a836496569378610475a7842103789789135a01225721360,
    color 0x8692190604a5735745703486a358904783a798a24a12216361250,
    color 0x365077587469a654304819379a78142580618945a921123062570,
    color 0x53725863109a5376a474091a85947a6860947692a712231041250,
    color 0x917174658237509384264387a5865a45189a52964902613031270,
    color 0x4972035580526a33a4763a4792798861940a46879712513061520,
    share 0x356289a87a1873973842b35a19a56476508926745604112012430 (packedPaletteRows 0 0x0),
    color 0x964604935281a3487038a6757a359a5870989a255712216016230,
    color 0x48303762a35a975a49a6278369587a79640829565614112012430,
    color 0x87569357238142347942360a169456987a548a59a501172026830,
    color 0x5249796385607634840368a5768590a1549897a2a512213031260]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2688 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2688] treecertify1060_2688 (by decide +kernel)

private def treecertify1060_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x12734856b94580348670798465b97616097a2a575632115012340, (packedPaletteRows 13 0x178082a40150226480922038905c420e2095102986044212e0913042)) [(0xa360413952b548778368061b35b273694b6074595617221021430, (packedPaletteRows 11 0x56202b0815820ac085602270091410ba044c41221211014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a024846b17860a598b950823646560594bb63a97b21143932180 (packedPaletteRows 10 0x231007820aa085d0096441311028821440861803042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x4a0b3a690b821659259386785a69ab10b3a6498512813013420, color 0x640686395847a4979078a63b1a81a3047543257132217091260, color 0x4b3859029a748b4391a8b35256594a806ab95a5130221821430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19823a34908a5b747356083b39ba1708b9ab58745624112012430, (packedPaletteRows 12 0xac405e00a6a013402a94044881a2205102684834141a060d014)) [(0xa63081375275b36486b85b07b23699078467b4185614221021430, (packedPaletteRows 12 0xac4056102b04158089c025600ae810d40239104c41261093014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08972624a34b81469487096aa59472967abb7a895613318012340 (packedPaletteRows 10 0x2b0101804bc0135202e804f120a8841c300e0845014) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x048791ab75032a7935927686585918b067549b8123612061430, color 0x01483274a80587651a86468a71956a707912356243352012340, exclude, color 0x063849180597b3429576859164819670756b9ab234512012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2761592546a2b43760689375b5a83873504a83493910219471260 (packedPaletteRows 13 0x178082c0105041e810f40269402c90062103104a881442122088b042) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6514373854759849a75629786a2a9670a873984010314621350, color 0x75270914a8a16943a657898645168a208a25665342513013240, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x967a481a402896347a930916782a37558074a48a6513221021430,
    color 0x2993775380846a1547843609217598064576a897a611253023810,
    color 0x07a987265145973498a608a3319585864098a4266523112012430,
    color 0x17a392354a80698347082a3559371048796826576546112012430,
    color 0x934765602539834755078946278468603a16a937a811225021340,
    color 0x0131945583a074783627584976a89859310a35769a24612062340,
    color 0x69a533879820375975a7689413234194581a05640410226126530,
    color 0x2774a63841435799a353269708a19366a858942a5608112012430,
    color 0x83a2492585902767a51059a7366544791a8387616410243138250,
    color 0x738322793618a7498566a89319a53458607a24955604112012430,
    color 0x5aa36983782097a650379614268a47415686748549102231235a0,
    color 0x276a382974305739609a2365386594096879a5875614112012430,
    color 0xa5658474295a39346793150a28796047618376488a10223127450,
    color 0x28a742830457645760974a819862a670592a28915613361012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2816 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 2816] treecertify1060_2816 (by decide +kernel)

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
    color 0x08942376a531896a4a35674a89017959502363575621821012340,
    color 0x478068283a4a1739539a4079482a45697320a5a86512661012340,
    color 0x3894096974aa428257a71a5608a43760832796895612631013240,
    color 0x62a01674683542a7984987a50637456508294a974512331031260,
    color 0x1387a948525609373644038a72a67388917a65646a02512421530,
    share 0x8457396a738916a5439742470685185a785b96b35602112012340 (packedPaletteRows 0 0x0),
    color 0x597a58463a540681924a9364072537508347986a7912112023850,
    share 0x637a39628547b19434985429579178a1507868b65602312012340 (packedPaletteRows 0 0x0),
    color 0x404507925613a0817647892465a38646789508a99612332532140,
    color 0x6a482394523754917252386a1998a723607855a37901471016420,
    color 0xa5374893a254809896340768a2679a30816733569a12512021540,
    color 0xa9856357a149726675876034824187a5a48092958903113413560,
    color 0xa20899456819743698a05462a7481761758097355632312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3074 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3074] treecertify1060_3074 (by decide +kernel)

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
    color 0x0872a69785453814946a315a081879402a7a94766532125012430,
    color 0xa4703581496054739a76879532869751860926a85621412021430,
    color 0x6932098560a143879544257968167815390382a557a4612012340,
    color 0x238054397097435a46897846a57a81578608a5925661312021340,
    color 0x96820a3a38737498649a60a3941787a7652086455412124012630,
    share 0x67345a2379ba13674b94324596081b562979a78b560211a012340 (packedPaletteRows 0 0x0),
    color 0x6387295248991a407857328a3916547a685a95465603112012430,
    color 0x648207335a7a3459864048a9157868952079a1675712321012340,
    color 0x234620746357a39981553a98167a5158260a75488901429612430,
    color 0xa8745829a205938934676402a5394081463543a76912715071820,
    color 0x2856a46899236476742539720838a14938678435a901517051420,
    color 0x9423a2846056197a48687203a1753108a4969a785631552012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3080 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3080] treecertify1060_3080 (by decide +kernel)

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
    color 0x2783074639a79a88a160846994a5119275aa56935641326012340,
    color 0x7a29640378529742a536a539319565816024958a0410714621730,
    color 0x03847423a19a605a34956748654877a3980978a38621621012340,
    color 0xa374689694a829031934a573a8283177408596540510226126430,
    color 0x9653279a82414870387a44a5692946556a873a895601321012340,
    color 0x53a463075a4a72819835997852654698301289a30410462126350,
    color 0x97965a84386265a095431a46826975a3189a83710410224123560,
    color 0x2756349829638a4a7484057694675392768187595601521012340,
    color 0x7673a946526480389a751792435870564189285aa810332125670,
    color 0x070459a5318a42725a940637a1369567408698a58432112916530,
    color 0x840a6243a01643518759768367589a598707912a5632452012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3088 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3088] treecertify1060_3088 (by decide +kernel)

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
    color 0x7055178374365824326a0495a954734a6876839a9a10912621350,
    color 0x0862939271a04975a2485a7671685a836905a9766543112012340,
    color 0x48563a9a973267838a594315a7729815601986450710224124630,
    color 0x2a1874692534706659a1a82497749583756386915603152012340,
    color 0x268035a97457381a57652796a86454a1890398768610342124350,
    color 0x3259a54847a43796973a23657398a120587a72655601416012430,
    color 0x598859a6945276a64437081532a75761389a78340410224123650,
    color 0x974a869562a733a8406314898245969071a57a344310223126780,
    color 0x3745a4576a8398a542948a676897417935093a675602612021340,
    color 0x408a963848735a4857a54206972641079a8357265621315012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3136 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3136] treecertify1060_3136 (by decide +kernel)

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
    color 0x73842a6259084437680719655639769573a1267a9a01241531280,
    color 0x453803a3607685469477694518a572928673089a9a12521012340,
    color 0x53773a94628740394a616485a3a294557698561969012210217a0,
    color 0x486a0543707398459a7987256496a753610236956a12812012340,
    color 0x73582342a57620343655a6879481a169843a84696901217071250,
    color 0x035276867748039644690815a87968054a7931a55a12321412360,
    color 0x78492635a9582387a4387962a631415037a6725a2901412041580,
    color 0x24587a90948a77264847652a689151a936097a535631512021340,
    color 0x513843729a35478569a20564469a7a49608624788701312621350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3200 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3200] treecertify1060_3200 (by decide +kernel)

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
    color 0x348278356a6701957369483751792a36291806540510425142630,
    share 0x79a48a4921946088759368a574b165a675065a725823113013240 (packedPaletteRows 0 0x0),
    share 0x8677929539530b1a8535298ba7654b3a8603a2180610442142350 (packedPaletteRows 0 0x0),
    color 0x767392a45135847a937369a591a56458607846a95602112012430,
    color 0x207749a8553a897658271604396a1658149a85264610332132570,
    color 0x143a665398a74817424758697a59198375037a895602612012340,
    color 0x698345772a563536707384192579489160546859a410223128670,
    color 0x5a78346097a5231542586749769811a953098a366742612018340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 3328] treecertify1060_3328 (by decide +kernel)

private def treecertify1060_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a5960837894065a73837aa73961534729924580654451126012830 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6146 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6146] treecertify1060_6146 (by decide +kernel)

private def treecertify1060_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6148] treecertify1060_6148 (by decide +kernel)

private def treecertify1060_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x399a70a5275463481a8439458290664506837a52739a81112062340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6152 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6152] treecertify1060_6152 (by decide +kernel)

private def treecertify1060_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6160 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6160] treecertify1060_6160 (by decide +kernel)

private def treecertify1060_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x609837815a37824a096403a986524957a56417461a5791223523180 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6176] treecertify1060_6176 (by decide +kernel)

private def treecertify1060_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6208 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6208] treecertify1060_6208 (by decide +kernel)

private def treecertify1060_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x84a7701356297543354a03654186238a48670a56a989a1221026730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6272] treecertify1060_6272 (by decide +kernel)

private def treecertify1060_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x73a8456793918604394680632751a5930478594528a562112012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6400] treecertify1060_6400 (by decide +kernel)

private def treecertify1060_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x832079579331476a98a4a9238061a68506a49772a58654112012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 6656] treecertify1060_6656 (by decide +kernel)

private def treecertify1060_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8510a4937a0789344a767469528a84566178503958a562312021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 1060, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1060, 7168] treecertify1060_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060 : Classical.choose (branch_form_goal 0 4 [524, 530, 1060]) := by
  apply from_cover_form_goal 0 3 [524, 530, 1060] [1090, 1096, 1104, 1168, 1216, 1282, 1288, 1296, 1344, 2068, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 1060] [1090, 1096, 1104, 1168, 1216, 1282, 1288, 1296, 1344, 2068, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1090])).mp certify1060_1090 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1096])).mp certify1060_1096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1104])).mp certify1060_1104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1168])).mp certify1060_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1216])).mp certify1060_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1282])).mp certify1060_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1288])).mp certify1060_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1296])).mp certify1060_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 1344])).mp certify1060_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2068])).mp certify1060_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2096])).mp certify1060_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2114])).mp certify1060_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2116])).mp certify1060_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2120])).mp certify1060_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2128])).mp certify1060_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2180])).mp certify1060_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2192])).mp certify1060_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2240])).mp certify1060_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2306])).mp certify1060_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2308])).mp certify1060_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2312])).mp certify1060_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2320])).mp certify1060_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2336])).mp certify1060_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2368])).mp certify1060_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2592])).mp certify1060_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2624])).mp certify1060_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2688])).mp certify1060_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 2816])).mp certify1060_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3074])).mp certify1060_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3080])).mp certify1060_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3088])).mp certify1060_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3136])).mp certify1060_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3200])).mp certify1060_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 3328])).mp certify1060_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6146])).mp certify1060_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6148])).mp certify1060_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6152])).mp certify1060_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6160])).mp certify1060_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6176])).mp certify1060_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6208])).mp certify1060_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6272])).mp certify1060_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6400])).mp certify1060_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 6656])).mp certify1060_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1060, 7168])).mp certify1060_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1060])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 1060])).mp certify1060 ht
