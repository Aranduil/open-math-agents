import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1042_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7534a2879270586a6365a478b4a53164597316948b012120321a0, (packedPaletteRows 16 0x9c403e021f0053480ba04248802281710868485c12118110b009510424221204a842)) [(0x16394287329058679a584a73475a3a436988a394b601212052910, (packedPaletteRows 19 0xe021a8115404590804502a088b03078125b202d880ec08b58022882d405694084845a40ad090a842)), (0x4968305778b52462a93694a86b8491a8976b7538a901212023140, (packedPaletteRows 16 0x4d0026081e900b440b90104502e204709058282c1216089704266405288152116848))] [exclude, exclude, reject 29, reject 29, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, color 0x73869b2aa5035471568439a54647a38661a8783001212452790, reject 29, reject 29, reject 29, reject 29, exclude, reject 29, exclude, exclude, reject 29, reject 29, exclude, reject 29],
    shareMany (0x3106b7455a8026aa3960b25745763b5849a28a17891231243b160, (packedPaletteRows 21 0xf900ba023cc01a441321008a04c441e2093090b8422412020893030a6403b022140489404488224099120e842)) [(0x2458496a387572065a098632136790854677a648b913112024530, (packedPaletteRows 26 0xb004940889103c80862113104988154242a0a0b042a8185405159016c40b6045ac0114216a02b4a05a442d2116902b4485a142d0914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24684799a706b783401a93b61408547676189a9113232028730, color 0x9446ab5762a02a3094687b36740864755ab9175113232029130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4677650b98b1354a308746b58a7294830658256b3a12321018270, (packedPaletteRows 18 0x1340098084c01352006880d40879104c2406085502476404b012d600694094821a12250896842)) [(0x1203476045708396a57864b9857a75136b0935a28a24112625340, (packedPaletteRows 22 0x70117408aa021cc00e4413202b8843c40aa1097048a82254052d9016c4096045ac02d405694064841a40a10890842)), (0xa1036b9045753878507569725642b68307467a419813221416350, (packedPaletteRows 24 0xae005640131015840ac0456012e601122039015c502e221710828825c408a0496c0495801242252088902b44222122d0886842))] [reject 63, exclude, exclude, exclude, exclude, exclude, reject 93, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 64, exclude, exclude, exclude, exclude, reject 30, exclude, exclude, reject 94, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareSome 0x17347059564a683b66957a4882a49956742b483528021210173a0 (packedPaletteRows 18 0x7040f4089a021c882e405514008885c40a6109704238121b20298114b00a5103a80952112890) [exclude, reject 63, exclude, color 0x7946308a511b73b5576494675325394b82465b8102321046270, exclude, color 0x46ab05957410628478143a63483578b68173993021231827540, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 94, color 0x8baa75064b348298549767684336784a14b3693011252027150, exclude, reject 30, exclude, reject 63, reject 30, exclude, exclude, exclude, color 0x96365091542067241897387a41397654a47354a081232529610, exclude, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 93,
    shareMany (0x9a773058ba62475293697486b491436957b485366b012120231a0, (packedPaletteRows 13 0x13c001c024e00aa8811408490104410e121104858183b02152108884)) [(0x13a93057578248426a49687894a8476ab936b837b901212023150, (packedPaletteRows 19 0xe010700474803a04548426405511008822c241a085503066042ac0194416a02548432412d2048884))] [reject 29, reject 29, exclude, reject 29, exclude, exclude, exclude, reject 93, reject 93, reject 93, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, reject 30, reject 30, exclude, reject 30, reject 30, reject 64, exclude, exclude, color 0x135086549a90baa40686b4a202b48a6954736b8231213624510, color 0x367052954a0547968a38a376a1094867765a9b8122132461530, reject 93, reject 93, reject 93, reject 93, exclude, exclude, exclude, reject 93, reject 93, reject 93, exclude, reject 93],
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    reject 63,
    shareMany (0x27339b66798043ba505984635987b146035874a7a681212052190, (packedPaletteRows 10 0xb20058801c022d022e441314048815c0c2e0486c08)) [(0x30a828b57474304571607983a265b9b842165b656011263532470, (packedPaletteRows 15 0x4e011e8801404298024882a211310418483c1226089302476404b10258114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0734965a2a48537a107681698782a790639a365281515032410, exclude, exclude, exclude, exclude, exclude, color 0xa5502a8437637b6027b84b64821b6470a575989241313035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a75240ba51b056388947a9687a72b63850457363911224684510, (packedPaletteRows 10 0x26811540428845c241e108304868183c091d9010c08)) [(0x487a0599a4239672318b463154868a7504956437b901212625a10, (packedPaletteRows 11 0x45200e811530079102c809a108f03076401b101d8116c04))] [exclude, reject 29, exclude, reject 93, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, exclude, reject 30, color 0x9731377a96b6192064542b875086394784b93ab082121648920, reject 94, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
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
    color 0x408798353a2970724640a9383a56806874591654a511212926730,
    color 0x863842629a904754a05794637a358705368a34856711212032190,
    reject 29,
    reject 29,
    reject 63,
    reject 63,
    reject 29,
    reject 29,
    color 0x362097a40587895a38491642769980a5427547366711223a83510,
    reject 29]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1312 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 1312] treecertify1042_1312 (by decide +kernel)

private def treecertify1042_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4ab56037ba86571436981432183948643a5324892902512058610, (packedPaletteRows 16 0x7c103d0806811321098485c211a084f03078123b2005840ec087580328095090e842)) [(0x98456017ab76842b38284539b5394153976734593702612065180, (packedPaletteRows 22 0x278013a00ac404520228103404b88414242a108d04818122320298414c08a5805288294042920a4840a40a10914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4732109787483b98a96b5a765837b892a2b4956102134014230, exclude, color 0x4a956087ba7361432834b3259a28465a854199b106221058630, exclude, exclude, color 0x348062729ba56134998317a7a58b576a9845687100232142630, color 0x9275056a458331874687945486299876ba29606120313432150, exclude, color 0x9a356171a77b682348b97b78244689052543684025121061570, color 0x478a5282b953a4709ba7337ba993478b8937b60110242132450, color 0x3915276b25488637178395b598b16b91754560a100232482630, exclude, color 0x8a950367a641285374286643795789642749596102132017530, color 0x7832a9170924968485367a84131a728556b9765302159041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa739b498279168a7b6203849384ab086475b4a785010132612730, (packedPaletteRows 20 0xac4056102b020548049804c8092240d0901824340c15900ac0855805a8411404491054842a4095090a842)) [(0x7b2103a758729436563b82a985a91086475a68459b10132518730, (packedPaletteRows 20 0x7c015d20128417408ba0224882a4047108684834140a0849030080a2302296000a104481221411090c842))] [exclude, exclude, exclude, color 0x07617856ba48683b5b36a935a1a308b72487339212152017850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x7a3386095a611b534b08357b647354ba2465795022141716230, exclude, exclude, color 0x178390b46393a58984a79035a43b9a8527b5a65422151014230, exclude, color 0x21b465158a7ab7533094718a348b06748547597610232824630, color 0x123858349807364550b46399647bb748a4926ba629121018230, exclude, color 0x79a363bab74223a704638598610684756874584110282126730, exclude, exclude, color 0x7a68139ba9254568468399b34808546769a7480510212427130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75a3682a69813438907548a896420435976b594a9b17221015380, (packedPaletteRows 21 0xf8807c043e009a900b40849101c8082221710208280c108a0494c8046022a8089210090444812212010886842)) [(0x67a9813635924a3b807548476958057a346b93475b10212426310, (packedPaletteRows 16 0x6c4016101b004f4807a104501264401210a8900c422e2051084b8215302214052842)), (0x71556a83b383089ab075484ba972a305b7669b719216221015380, (packedPaletteRows 25 0xfc007c4026022e900940889102c80aa220910828825440ae120904838211409158108c0445802280a1210890444815221110888842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x2154b780a730648a0654856827a045b7835b194316221715360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49609587b223650874675b69178a6345637b58b310212527390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65307b1218b9ab25830875648493b2564a8794657a20131461230, (packedPaletteRows 18 0x1b040d808aa102d022e6015220a8905c442e209710228421c0c219006c2096044ac0254412920)) [(0xb3507a3258a814b597a84b93697b520974ba54659620131417230, (packedPaletteRows 17 0x17a001c101d020a8095300090834422a204f09028423412220885024864052840d2110884)), (0x5a607832ba291485670845b3387952b5748964656920131417230, (packedPaletteRows 15 0xe082e90154203a04550122204f0909828140919900cc08b6025a41291214884))] [exclude, exclude, exclude, exclude, color 0x61b3059a78b7928396481289730568394785643210321715b20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04856475b6a39145126048a93a8b8653a0299ba212331016540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x178b2836694a2a375043a87935a48967a8547ab65602151014230, (packedPaletteRows 22 0x2f40038207a403d02268091300b9105c84124041110988244409a120704828124b202d840ac0845081280ad2056890)) [(0x17a3408a876962b85b354a67a58b7257ba84b7255603121014230, (packedPaletteRows 22 0x7040540439105c841a240111098284c1226084d02496401308258112b0095104a8425405292094884a42212046890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x136577048998352a0a8963765a37769542685ab2421a1051230, exclude, exclude, exclude, color 0x62198743a848346902587914565769a479a52a5103612027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b2346775669835801497918b3879b6334657a7120215425610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12398367658b847a2a029b85465075849367964a5a20131416320, (packedPaletteRows 20 0x1c101520264415110388154242e088f042a80a5b082d8096b00b5100284214056920b4825a40ad120e884)) [(0x023677985a813172a85a2794465a45397809654ab820131415320, (packedPaletteRows 23 0x6800a9015404698034881a421320278843c40a20a14c80b6105b01256016a20b5083a80a52416910b4823240ad1208884)), (0x023763725488197aba598276465ba5679406854b9b20131415320, (packedPaletteRows 23 0x680070405420ba023c808e241511038821c40aa1217084a82844111a085701436101b01214052920a4823a40911214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3241799178752a359028ab530685497b87a50b420131541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1753908b8b9a926874657b2ab69b78456396359b5603121014320, (packedPaletteRows 16 0x1c101502124205108088224242a089504246401308118108a0224904242112090902)) [(0x1723904883bbab8654a2692796a9a4b7638684a95603121014320, (packedPaletteRows 18 0x7040f42039010441121213084b8245c10959004c2056042b01256016a2055012a4811210a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x18a7623a854632892a461974630568394749639501321075820, exclude, exclude, color 0x1b357983a7828497b267286940638b57964b565042161041320, color 0x27198353ba8527a06794a87209b457825728a60140313423510, exclude, exclude, color 0x39650468a4493727358675815189674a7245aa8102132015430, color 0x187b0a25968b472896575986094685374365856342171041320, color 0x36650878a9417a34589469b8634a679372436a9205121018250, exclude, exclude, color 0x18637249b3a2959ab78275a8049837b58579a56403151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab940712160537286536078b6873980b754247569624131581230, (packedPaletteRows 18 0x2b8015a00ac8056102b0415810ac045600ae9007420ba04450112440b09028214b08218116a02)) [(0x735a468746922348110935a75a897075498895a1b610232125430, (packedPaletteRows 20 0x7c011d021a6015220689034441a210d10468814410ad8414c0845805a88014208a02b4905a442d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a956287647512734386054a35693607ab4874a3b411221039750, (packedPaletteRows 16 0xaa4055080a21051049842241222085301496045ac019440ca0284904242212096902)) [(0x485b9108ab7a387250768452a4b274930a593a746b13251021380, (packedPaletteRows 16 0x4d00452022811730039105c842e40431027824141126084cc2066043301194406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x89a4916a870374288452475653049867b67356b022131571320, color 0x47a9275a985637308a9296a1085269a75389760110243132540, exclude, exclude, exclude, exclude, color 0x723964746801578250b63b6357385967286959a011424534210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a90698ba72562375704389157ba118576b9a4568b1023212a630, (packedPaletteRows 14 0xf010d4209980344826211709018423c14120848c8046102302118088a10)) [(0x8a26948541362b9351072a489ab3805873946b5a7310321461520, (packedPaletteRows 14 0x23100b480aa1055011a440d20248845c109d900ec2026042b012d4400a10)), (0x21534678930356982a8601b3ba63890b86a454567b14221051430, (packedPaletteRows 15 0x16020b0091480a90854442e2113104a8484c112a061301476403b0815810ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6805981962453a747043861a67875a4169465a2310232179530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1358496a2bb87b653037b6586785447562a2ab875602131041230 (packedPaletteRows 21 0x3880aa401d0212809330029013c48262213108988104142e091704448122405259012c2096042288114208a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x12678a9370b39a5225678a8965758a695a87465403121041320, color 0x358547a76849460263978b69819b46356b4597a102132015480, exclude, exclude, exclude, color 0x59206397b4a6840371485713828a367934675a812021545b610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1577883948632a394b0a7546465069a37b8396b8ab20121461320, (packedPaletteRows 16 0x5e000e200a840b40479105c841e405112098485c140a060ec8076102a8801420aa02)) [(0x8b7ab58143639a25b26079484653094876a756980920121461320, (packedPaletteRows 15 0x4700071017480ba045d012a601322079012c440e208702476403b082d4216a02))] [exclude, exclude, exclude, color 0x0256a842834789348972a059a81075a4b543967317112052380, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a563819543b743697461859470472389571459ab01221075360, (packedPaletteRows 16 0x2c1016021a90174206a045c88264217120388104112e061702486404308298114c04)) [(0x1a87b5397bb66328730481243b7057839468a4634020521615a20, (packedPaletteRows 20 0x1e004e200708038029a4055082a808b30079083c80962113090b8285c112e0850c8096102302254412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4877a28b2aa5569390476a184a360b98731936710610242132540, (packedPaletteRows 14 0x2f100b42059101c841a20970906842541126084b02476045b012d4206a02)) [(0x249837a5a637a3464087b5957b810859673b87650610212532140, (packedPaletteRows 17 0x5880bc0125202a84094081a0244881a421720298841c120e084d030a81253202d8086a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x12387a8098b46470285b54724058637b9765456326151041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x38b50476752612346a06b4974965a754390819a4ba11232025360 (packedPaletteRows 14 0x2380114808a043d01164213102a8483c112a061501476405b08258116c04) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x08a63558739528476098a2649aa45710927459b121343027180, color 0x87606750435b78536b874ab36821879560456ba122134041230, exclude, exclude, color 0x2879b384b4379aa0b47155a4780538a7b9356b9110252a12340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14763972a308a3596908a282659b0a89375753a65642151041320, (packedPaletteRows 16 0x1c800e202f00894204a0425012a4417104b8425c111e0857024b80a3b202d840ec08)) [(0x193a80547a392a579072a8b286578b45039653b75642181014320, (packedPaletteRows 14 0x70803820bc04252026810f404a98014881a4051102b82434108d9016c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8795a0742a156533a68902b3698068159a7274569b12132067530, (packedPaletteRows 12 0x4c40460092900f408a98054422a204909048420c120d8108c04)) [(0x09a5b9667b1b4583274809736a985709ab626457a412132016530, (packedPaletteRows 13 0x118044a1045012e600711078845c4086090304438182409299006c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a20687b9926474769205a54867095b438349675632151041320, (packedPaletteRows 12 0x1c405e1022841510868425c142a0907042a6405308158114c04)) [(0x1b2978a70924389a05b246486a2674053a8354675635161041320, (packedPaletteRows 15 0x5f00071011480ba105d022e808522099084c808a240f11078845414299010c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b80922a7a247293904786b839b77a9085657895645131041230, (packedPaletteRows 10 0x2f40039001c4045021a404d10228425414220915042)) [(0x1b43a09376892a96508a4953658ba925086725865647121014230, (packedPaletteRows 8 0x1c200e080e9005420490134422a2095102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1507362946b88a76960a85744567984a53223874a520131412360 (packedPaletteRows 10 0x708038209a402d0826120f084b8285c122e0897042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7348a1969ab685720a41565a724058639471b78a9420921651820 (packedPaletteRows 9 0xf8807c201d02124055120a8825c142e0917044) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x187306872952594a603a398404695a8746a78652a5131041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1768925a0589273279084b4a8b730b7684ab4a83563a121041320 (packedPaletteRows 11 0xe402f0049408698034881a420d20298844c41262057042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa37092524867356480683a4149761584169a76458a10232172530,
    color 0x78a93171a5258742a43508969435a286457624975606131041230,
    color 0x9a07865a4628328696081547546453781a9534a97910232125360,
    color 0x98564371a46774a3582351825933520846921489a901621068470,
    color 0x6840295a253576403871659638a57a18439743a88a10272132460,
    color 0x32a3698476251730492a587694850873946986538a10721516320,
    color 0x476954863a2384602a1569a5297905a4817865717810323135420,
    color 0x984767a383a923702a9648247a630489a67659375615121041320,
    color 0xa882a397911a5970764a582596870458a39635975643121014320,
    color 0x56a1715a408a73269807353469707538a64784569328121061a20]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1344 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 1344] treecertify1042_1344 (by decide +kernel)

private def treecertify1042_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x36702a61428a84014978983156b937658267a4657a10231592430, (packedPaletteRows 19 0x1e082f0117408a9804c842a2815110a884544096109305088242c092da00ec80b6105ac02d4416920)) [(0x24b36690787a065a4182158679b873492a3875ab7a10321913260, (packedPaletteRows 16 0x3d002540129009404689034422610970489822540c15900ac2056042288112406908)), (0x13b570386a894a98a231284b57965a8b754396477520112026380, (packedPaletteRows 17 0x38083a40251016440b20208a05c412a121508448245c112e0496d0096402308118114a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93250249845786a47678945479a55732a8365a8110231012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4391a082373497aa2685264a59659ba6931859765610124014320, (packedPaletteRows 19 0x3e20130047420ba0204502e208f09078425c1122085702486805b202d8416b0075102a80ad240e902)) [(0x452a30ba2394967173b9794b25276b937a68a75b6510154014320, (packedPaletteRows 17 0x98025a042d010644152108901045022205104218124340099004c20858042880d4050920)), (0x432160743586972a98b67854622a8b5a7318a79565101a4014320, (packedPaletteRows 21 0x7c004c011d20268807420ba0204502e209708498284c1122084f030b6801320258406b00951032809d2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93268057471a782349b0b4625b863a077a16b56141832021340, color 0x64524978378065581743986a93832a79735a49a120216063510, color 0x084275a3b93a59a65648a0931459048298a6446123216023510, exclude, exclude, exclude, exclude, color 0x142875a978609386224985ab9a7a13946598a56340125041320, exclude, exclude, exclude, exclude, exclude, color 0x49172a5b80279378b7b54822b8a597318a34565310194014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723988463680567519434b92866b51317a498b54a420112052760, (packedPaletteRows 16 0x7d003e201f041320208a044420e1207084b8212c0c160494c80a6204b08298114a20)) [(0x21754b3a8b60698684377851393a527986742465a510221041630, (packedPaletteRows 15 0x1e022ea01730059103c84022817120b8885c42262093084b6404b10298106a20)), (0x63a54057158b2982968a914a73a37968169a54657810232021530, (packedPaletteRows 14 0x1b10178403a805d10264201140b8285c122e0889042b6405b081d8108a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43268b74a76054873ba517ab2628a9a31628a1675610535021340, (packedPaletteRows 15 0x2620130413404b980045026209710298424c111e0492c8096204b08214412a02)) [(0x3a77628454202458b39a9ab786456193875ba8796810132091340, (packedPaletteRows 18 0x171007802aa4055102a811540479105c8082280512028881440961203084b8213b0825440aa02)), (0x41b7ab64a5908a5394876184ba28492316b836a25610535021340, (packedPaletteRows 15 0x3e800e841730079083c80822813104b88134242a109304468183b201d8804a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47821039a3b927879b59487b2534b5a16b54356120187014320, color 0x41273054a839a737b588b7468b87ab369b13856210662021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x047964863a94a7138187206938680ab48249656213a12032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7168937b483025459627569895867a29784b32866410413023150, (packedPaletteRows 15 0x3e0086808b22008a01c442a2095084a8225c108a0615024a6405310298112a02)) [(0x219857ba56707353a4a902b6ba846456a979b72a6413412032510, (packedPaletteRows 16 0x2e00468003080340889801c8822421120278883c422620490840822332021810aa02)), (0x7128509453829654793789b69b568a37648b86376410412023150, (packedPaletteRows 18 0x1f100f8081a021c842e4041140a8825c40961215084282854110a0855024a640331029810ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31a02894b6584042795a8b69b568b9a554869ab210313623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x948a17b83b9031a629894a7bb7a3862a718247655620164014230, (packedPaletteRows 13 0x78809c044e009ea009480a9013c480e121704856402b08158106a20)) [(0x9381b864a750775a2bb534686349842a916246755620137014230, (packedPaletteRows 16 0x9e000e802b10138209c011d0822600322088824440aa121705078184320298414a02)), (0x17ba8063b729a3a478849365439ab657a49246575620151041230, (packedPaletteRows 13 0x38803a103d022a420520288483421220a1304268125b080d8110a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x824710ba4a36678b29468533ba7878baa284756130126014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x127a269893084893298a26554965874a3465756730151041320, color 0x493565775a382713a84a58a415a746081846769021212084350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa03b392687b145071684258673568a96472854569820131712430, (packedPaletteRows 13 0x15c00ac4056102b040b808b9805c882e420710896805b20158806c08)) [(0x395b013849a64272784b7a58b9a87491b97838a55620135021340, (packedPaletteRows 16 0xac0425201a880f21008a0242406108d050682434111a084503028122b2011880ac20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0388395a917a40926745678932756847852a565141239021430, color 0x13542b6297048767481974865a8953159379556830212032140, exclude, color 0x185621729704a937496867aa8356768a319a556430212032140, color 0x031a487b525749958892a0478a532908a79a846123714032150, exclude, exclude, exclude, exclude, color 0x37b0164a52745b489672a946569b23ab9395a56120315032140, color 0x87a02892ba3ab77956a571864645635981b3991150212062370, color 0x37a720928305a4473945a36614a949176558789160212562730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a70476a84b652835458ba69b8311ba58252ab76510134014230, (packedPaletteRows 11 0x4e020a90134087908045026211304876804b20198814c08)) [(0x3247075aa96b1829384692a5189658a3596569476520134014320, (packedPaletteRows 17 0x15880bc201e00ae880540879082c8082280909088425c142e0917044b8213b40119016c08)), (0x73a8048628412b3a7243ba68b39a7927ba65b2986510154014230, (packedPaletteRows 12 0x7c403e008e900742008a02c40a6108304818224c0919900cc08))] [exclude, exclude, exclude, exclude, exclude, color 0xa32b0ba91578701b775467658a58369a9386248210132625370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13483b57850a92987549a73a978529b5279a865420131014230, exclude, color 0x64855363759a677b47948a49122798051348589021213023560, color 0x7912046a47b257b045b925839a82a907397b846153a1b023150, exclude, exclude, exclude, color 0x1374979602839a548a367a84678574a25a68965230151014230, color 0x159078b63484b353a36589b789456ba949826a6220171091230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3247b5a7302ba8b732458b3a9a8351a927558a746510184041230, (packedPaletteRows 15 0x4e0226810f21008a05c422e209710218424c121206110246640331011840cc08)) [(0x73a91bb12045a238b9453986a84698956b4594826520131041230, (packedPaletteRows 14 0x1f800f8807c203e081f010f8023a0404502e121108428125320198814c20)), (0x2347b5a87076a8625346758a9a8251a863753a646510124041320, (packedPaletteRows 19 0x4e022ea0074809a0444881e4041140b8905c44262117104b8810c2126090903096404b10118416c08))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x98643758b204254b107869367398b569784657a101232126430, color 0x1588039a772b23a983b75a4ab458b925745a965420131041230, exclude, color 0x803659498140172835476b45a83a8574a54b99a220131b15320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1878341943707a66942a25b681b89a975489a4525650313023410, (packedPaletteRows 9 0x114806a1034881e420f20208a054212e090d024)) [(0x12743b8543609b46a1978217a5b92a9657297ba55650313023410, (packedPaletteRows 9 0x9480aa02348822420114088482421220a0d030)), (0x376918a24250794a46b7b367a59b32456b98a4965610217032410, (packedPaletteRows 10 0xf0407802a910448082280312018885c24220855024))] [exclude, exclude, exclude, color 0x841b263aa382709763567851a54657917a895b5310242018360, exclude, exclude, exclude, exclude, color 0x2ab164868303897b6533ab14882751ab624654a150224051630, color 0x3265789426087489175ab25949a357abb186556140312032140, color 0x2ab508a731073948295984a2b539b58a8913a56141542021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5393a7860189167386874254568463729a743a7220151014350, exclude, exclude, color 0x73214356b90a95b46890721ab70594b229b7556413616023410, exclude, color 0x3984242707b561479a675988a67986452956856150313032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x126b0873436b594879a8657279b5831b765975125640312023140, (packedPaletteRows 10 0x1a4415210690104502a2209090a8285c10aa0611024)) [(0x2764860a37605a9937193478b8913a34986437565910212824610, (packedPaletteRows 9 0x5840bc043d021e8097108888154212e0915024)), (0x2365069b78ab7835a714a5969451a87435943756a910212024310, (packedPaletteRows 10 0xb081744008a044411e1217050b8245c112e0851024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x756538a481049642873158632734ba56a1348ba120621053420, exclude, exclude, exclude, exclude, color 0x6a429973054a75b197a362851757429343756b9310216062410, exclude, exclude, exclude, color 0xa3448a0306851b9693b74814637b14935b724b5270112672a80, color 0x748408a20586ab759247196453b7a594237846b190a12592810, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1857043669a95b543148a536386b4ab846926498732011202a950, (packedPaletteRows 7 0x5e080701114808a105c88022817030)) [(0x2934407865b068b46575a981b752456947216735a913221013680, (packedPaletteRows 11 0x460822841340848885c4212204f09008285c1202088f030)), (0x179b324a87508b9215549a2624a6746b31aa63756530165014320, (packedPaletteRows 13 0x118801c045600a2900f4207a024c80822807120884824212a0857030))] [color 0x6539718683ab089432a4785473a97546a289595140112027630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78290464ab076b17994586356a84978431825a5132713032160, exclude, exclude, exclude, exclude, exclude, color 0x28b59a4b870693487b481a46853b2976169344a610231012380, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95627279068143978a4564375a36489765487a4180212032910, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a0b9275434502394617456857ba972168565987b610323831240, (packedPaletteRows 11 0x4e40230115440aa10550106420d20298884c411e108f024)) [(0x903658404849ab36721b7654ab5972765387291b6710321831240, (packedPaletteRows 14 0x172013820ac0405102e84154082a022cc016240b10288284412220857024)), (0x48a76390906753164729a68b18ab37b1a985b824ba20112382760, (packedPaletteRows 11 0x264013010b8020a2034c02a440b20268843c210e0607024))] [exclude, exclude, exclude, color 0x1a968473459037519b42a68583b14a3b2376469720182012780, exclude, exclude, exclude, color 0x47670285359aa953789468a647943a625641828130221061570, exclude, exclude, exclude, exclude, exclude, color 0x3541b679a7763a8254a8b174ab683541a8b2384020162012670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85716b0a9719b356892ba3b8a69ab83773482a2260112038760, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x934b15569058674638b93275815a367489127694a320112072650, (packedPaletteRows 11 0x4e082301074803a023c88124201140b8885c242e0a17030)) [(0x38659442504981b6752b7654784b6a267b8b98275610313032140, (packedPaletteRows 17 0x78403c103e0222900f408aa024cc00a420d20208a04c48262213108988254212a0883024)), (0x6b9a804850576a3659263987179a35a1398793543120112872560, (packedPaletteRows 13 0x98806c042520028817420ba045d011e405110888811424121095030))] [exclude, exclude, color 0x948734a35560b471676b4895187421a6786b86a120323013240, exclude, color 0x654a37936075a41b6290465b49094587795a4b5121323013a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x478260394896a152a35757849637458a657928a66510139014230,
    color 0x07987a13464a25402658697a3a159957864483675613212023410,
    color 0x8712a024963873a46983a37961356899a62874655910241012430,
    color 0x27691043a8753a93925753847a4a95842a6a84656510127014230,
    share 0x62a89738a3790655216404257854945068798164a411323013620 (packedPaletteRows 20 0xbe005e802f2017880bc105e009ea017480ba105d011e600b220b9085c80ae2417110b8823c40ae1209084),
    color 0x2839740983a4416a6715a2781927a7a3984584a76501626013420,
    color 0x42a71039a73a94582537398a74568137689985266510124041230,
    color 0x31685274a29607579a6340984a513039a84a89649451212082650,
    color 0x2758178446a03499a3765a37683892761a984465a910225051430,
    color 0x78192a56246a04853a49374598493259731183766506218032140,
    color 0x253a80749a139484783987a40546509387a7615a6511262021340,
    color 0x13a4861a2465047a385937618725a978534792486502516032410,
    color 0x7a138256952806a495590a466934504869a2a4934613812032150,
    color 0x13574289a39978723a4538a998a532467856a8755600121041230,
    color 0x96850326364749a2154757491847a56a187592988a10323013240,
    color 0x30788639a1972609587247565a21915a843495786420136a51320,
    color 0x7296028a843a153865459687937461475925a4676530128014230,
    color 0x724a2a918035789745458796a69181695425896a6530127041230,
    color 0x83470258246a6945173679a5349a475978a396176510212032140,
    color 0x7a3402782395809913a6651847546a43678867a34910212652310,
    color 0x254906818767102a83964187637a95a743934756a810252394510,
    color 0x34a772836850696715054382259a45309744a8958911626013720,
    color 0x28697a5040394864324815675769a32867a91a68a510321731240,
    color 0x7893484270546619a5a27534892a72396873a7295610615032140,
    color 0x067a821923a37406493aa43798453789758616455910212862130,
    share 0x739658a7b42624049853a4287b645351786258b98b10132061340 (packedPaletteRows 0 0x0),
    color 0x9334021727a856a4535a4896a68976583474865379102120621a0,
    color 0x237a0943987863265a8425a9a6589495378549736510121014320,
    color 0x074a54894385093256271648729a686751a6582aa610323137540,
    color 0x2468154273796158948a25079138575964aa94785603612032410,
    color 0x32036a8a9a749298654975839871575812a547266510134041230,
    color 0x64230a928067547589576a838964334159a7a384a810212972160]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2068 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2068] treecertify1042_2068 (by decide +kernel)

private def treecertify1042_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x325079603594894469a14a2867a8157678305761b021312873940, (packedPaletteRows 18 0xf01054802a10550212440121098824c409a1095048b68053202d8116b0045085a44192116890)) [(0x07518a4238a99ab3b79b3587025937164057a4652621142015430, (packedPaletteRows 17 0xfc00bc0845201a8095300b90854482a210d104a8815c241a1093050682234051d2106890)), (0x5731a0b9449b857a6b53702849b84612a870695a6021163213540, (packedPaletteRows 18 0x1310015008a203d081e811320238881c240a1097048a8181b400d9008c0845803a842d220c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8531402829643967729380446891075486a7497651132012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0731548929788a6326b29406bab4aa63408648795621139014320, (packedPaletteRows 11 0x3d101e840f4087a0214242a1096c8055802a8415404e890)) [(0x03215b84964896075a3493a57ba752a6b508742a5631128014230, (packedPaletteRows 18 0x2f20175003a404d102e600f220b8a03c482e211710268484c11220849014550142441d2052890)), (0x042153857648790a396893456796a279a80b78255631124014230, (packedPaletteRows 15 0x5e00aa8415220b9015c409a109704288185b402d9016b00a5085280ad2212890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x37a14294b85967925a8a547a584306a96793556021137014320, exclude, exclude, exclude, color 0x062358768491a078b3a974385b455790478a55623112a014230, exclude, color 0x6543782aa93873b614357684a5781504258741a012126065230, exclude, exclude, exclude, color 0x4a351026689784357a97406965049768b648387221113039a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x482ab703427b106578a30264b34980654789678b6851132512730, (packedPaletteRows 14 0x2b40098028a40548426405710818244c108e0612c80a6045ac0194052908)) [(0x7ba3b6485934253a78b87ab51562703958648a795601164014320, (packedPaletteRows 16 0x7c404d200a8817408ba021c880e404d12008823440a2120304826404b022d4044908)), (0x45986982432713764b323a89738b6065487b5769a701152012530, (packedPaletteRows 16 0x4c04260096841330089104480a6210110418245c109a0612c8096045280ad2110902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x59a6207ab14787494369a37a49065487697a5b4302121516230, reject 0, exclude, exclude, color 0x32981074294586739a46378657896985a875256102134014230, exclude, color 0x9378216a718798b26343568a869350675a92465204151041230, exclude, exclude, exclude, exclude, color 0x5a9384807ab2056453769461790564788749690131212628530, exclude, color 0xa9725137126a648949257582a6780a9634657b9803131041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57a182096984753a35807564b6471364708634a884211a2012350, (packedPaletteRows 16 0x5c0415401e8417408b88414408e1097048a8184b402d8814c08b5801a80ad2816902)) [(0x0b66835278a4790a54979ba69471358a9602354b1921112062570, (packedPaletteRows 21 0x17c003a805d20128817420ba045d010e601522069011c480e22071045842241412088f030460442c00d404a940)), (0x4899523a8b370543ba70756458719640738a74981a21112062350, (packedPaletteRows 16 0x4c0415402290114206a021c88264205102b8425410998106b0065015a502d2106902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7188604995a3b7a3a5106359a70654875978662231212079830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0341796869a2694ab457853206b35715704894658521132017430, (packedPaletteRows 13 0x178082a201d0826601522098904c421e120b084b824540c299014a10)) [(0x015578a3793a4963b85b3401799862367950a4652612221041530, (packedPaletteRows 15 0x56102f0211500b9084450222211104b84834212e0a15048a8213405118810c08)), (0xa54601877320875498627904639ba438036953b4b621112392870, (packedPaletteRows 15 0x2f002b4015880ac20560427010b4805a102d0212440d202188444212d8112a10))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a213659b7438678b6229486059714309a77583b5641125014320, (packedPaletteRows 15 0x57002f1015500aa40450826810f20268823440ae121708498244310294214a02)) [(0x129978767b5a340b843048569746563a97b385965625121041320, (packedPaletteRows 17 0x3880ac2006042a880542099101c80a22817120888254142a0915042080a532029420ea02)), (0x247b87836931350ab6590a25878a706ab94354ba5641125014320, (packedPaletteRows 14 0xb8017a004a403cc026421311078823c409a120304898183b20294210a02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x04213a683789506379784563a9a172402567a56841125014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x857392517930a8684a0963845a6505672486956412129041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x574b721a9254698a38536714638b70674588b54a1a01232062530, (packedPaletteRows 13 0x138808c013d082e441721098484c21120901044a8184b1011810ea02)) [(0x152b53b47890782467a62b452647a9784ba84a56a903131061320, (packedPaletteRows 17 0x17a001c401d4016900b4405a042d012e440d21089014c410e204f09008223405099014a02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x23b7040167194ab95716504a4591065478a4695531232a26730, exclude, exclude, color 0x964a5870781205237446a36918056478576a440131232826530, exclude, exclude, exclude, exclude, color 0x342563885904a96b4527658856b6a483a93429a101112023450, color 0x2138496398056849a5678485136735949635457701212042980, color 0x8a3564a6512029833985a946570574867a16949101232726130, exclude, exclude, exclude, color 0x214985869a7073868791a379a6057486a659465431232012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7233505a486b98743507938ba6b8398b50a6482a1912121075230, (packedPaletteRows 12 0x7c043e0092901540869013440921209084682153202d810aa02)) [(0x098536244b33a8b6379806baa7498b78a04247561612121074230, (packedPaletteRows 18 0x1740158086a804d202688134209a022c8816420d10868821c140e090f03056402b020d4214a02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x329186a974389568405367aa56b175288a246560211a4014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x795b82443a531753a3586398a7a498072475686012121074230, color 0x763a5b4482298b5096ab4b6a5404a5689462a19312131075230, exclude, exclude, exclude, color 0xb803237993469879648a3a67946a74802475618012121467230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x056a34a765b17409346b96275a2379872b4904568b21135012430, (packedPaletteRows 11 0x2d08264417210388834212e0a03048b818434021900cc08)) [(0x0264854a63598b33ab7a710b46b4721786a021b65921373012840, (packedPaletteRows 15 0x56042f01054809a2044c012441314088904440a60a1304898224c10ad880cc08)), (0x06ab2748748192a9b63389067aa3968879a0b4b65621134014230, (packedPaletteRows 8 0x6a0214480a208304856802b20158806c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x639491477a8075a86b58064245a906354778a58132221061390, exclude, exclude, color 0x032a97445a27958496687094a46a98a6017b656113535021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24580633574a39b8a5094a1b66456514089b8781132620213a0, exclude, exclude, exclude, color 0x14889596653238b74256789b67592548737a497030101231062, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2174043998460a8a5878671b35ba978b640b9a575631252012430, (packedPaletteRows 15 0x16400b10178029a40351006810922049014c242610870486821540c29880ec08)) [(0x36b4a73bb91924029a67451385a9b0754685691a1401232527630, (packedPaletteRows 20 0xac801e021a90114080a022488124055110888454411e12170849828441226088b04286804320218814c08)), (0x759a134b6a1280748799651b35b89075468b69a48401232625730, (packedPaletteRows 16 0x7c4016101f00474081980248806210110418814c242e0849030980a1b40259016c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x526387ab399b504689a454a8366054aba952104102329163280, color 0x782103a5874a64573420aa36810564784a85695261132018730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a39b4879182565734957b08357a678059624b975621134014230, (packedPaletteRows 15 0x57002ea015480aa2035082a808d220b8a034482e211710448480c122d8816c08)) [(0x025a7663948799358398a50687a531408a7b47255612129041230, (packedPaletteRows 15 0x5e00a28115220390854809e2407110b8810c21120a09048b8215b20218814c08))] [exclude, exclude, exclude, reject 0, color 0x4a368256792638a4586407851a095347395a81a201112495360, exclude, color 0x2851b39873a7a2b870a5b8337491ba494982556041125014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05a82346379197083b97648b52456b67430945b86a25121014320, (packedPaletteRows 10 0x7080b4808a105d012a601522079084c80ae088f030)) [(0x069a84175972309382a7b02a89456a50274168b4b821313435190, (packedPaletteRows 12 0x5c403e041aa00d4806a103501222111104584854110a084f030)), (0x0a671b939a842b027b839a4b7687676a390b396a5641212023140, (packedPaletteRows 5 0x3500aa100c409e1091048))] [reject 0, exclude, exclude, exclude, exclude, color 0x8a963740639409268a04289b8708546779a684a121323713620, exclude, exclude, exclude, exclude, exclude, color 0x35268477536072968345837a188a5b96423951a091114064270, color 0x4786392395a0266508756946a5580a712597897112313083260, color 0x41973743698a7685502649a8a5289567a961265021313023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a92581b8470498a8a479325467a9540347b89b121523035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2358842b6581645a993402ab7a43b075486b69a4a901132612830, (packedPaletteRows 12 0x7c0416008e840b210590144481e211110298484c14060913014)) [(0x2639164a789a35b489b7054a84a79085476ba6984701212526130, (packedPaletteRows 12 0x3d000d401a900d40839101c842e4043102a8225c10a60613014)), (0xb9144ab68562134b75703a4963a8707548676a95a801232526130, (packedPaletteRows 14 0x2f1017810bc045e00a290074209a044d0106404910808822440a2120b030))] [reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1a942078596a7563093465a38457690787a6956432121014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86a62ba891420b34730548925a43808546747b6a7251132015630, (packedPaletteRows 9 0x78108c0135082a441521028814c21060917030)) [(0x05b7157a396434632685490a74a85a30427234ba8921116067250, (packedPaletteRows 13 0x17a009a202d082e441721029014c50062107090a8424c12260893042)), (0x9b5b1890a2a746473348650946573085467879ab7031212628130, (packedPaletteRows 13 0xba002c204e0206a017420ba04050116440721059010c40aa1215084))] [reject 0, exclude, exclude, exclude, exclude, color 0x9317a37465905a98406538a49106547878a2440221132516730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb905844355173183a3986ba5763b86a98b024756a802121619230, (packedPaletteRows 11 0x5e801f01178024a404d021e21051024848242116090b044)) [(0x24851a5733029b5487a3084264a3808547698645a961112026530, (packedPaletteRows 10 0xf0805802ba105c881e4213202b8903c4406210f030)), (0x8543b93a910737ab424a0b93673a808546795874ab21152012530, (packedPaletteRows 13 0x118808c08360227004b4206a043c882e280d108b8825c408a1203048))] [reject 0, exclude, color 0x614523325934ab79b4a190393a76075486b6a8a501212962530, exclude, exclude, color 0x5b7a308712072ab809a53a35b8075468685199b191232825730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x043793875aa9636849a0531a899801672586456124125041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x06475328197a16205648396a8396557a3804a879a921142053460,
    color 0x0351672938923466a48479a3029a641570486475a821152017530,
    color 0x294165089a7637a75838a5436938a71269749a286501124014230,
    color 0x09823843a69a720a69775624982593768a04a7535611154014320,
    shareMany (0x395587a3967120628a440b53a9b870654878b6144011232725630, (packedPaletteRows 13 0xd8803c045e00a69013420aa044d012e440b202789004411e2057084)) [(0x653b597b4ab1206246aa03593478906548779a144011232925630, (packedPaletteRows 12 0x8e0046801b100d8028a40450816811122079014442022095084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0753921a5898346a67347893059a375809664a875612124041230,
    color 0x496638214952a3058a707954a54380754687856417312120a9630,
    color 0x782a40453671536697349372055369a0584768699a21182012830,
    color 0x238a379589410a87562948356a567a326974a9626501174014230,
    color 0x1825879339643509a68a046872a4803a56976a596524121041320,
    color 0x649150a9781a25823a44750683679075468578149a31232067130,
    color 0x156357264970834a880a3596a39876408a7247567a92121015230,
    color 0x1938502a68aa7a89779685035769805679a247564632121015230,
    color 0x3878702952a1604a97825036944a3680654789a59461132512730,
    color 0xa754179693a204382a4205694938a065478568a96831112025730,
    color 0x08a9347896412569a5370a98a83577298a647a286521134014230,
    color 0x075832a918460435732756986a8972965a0972815611434042130,
    color 0x0973185494a6a4947563290758853a7750aa72385621616023140,
    color 0x9647649a73a8042a2830895234a17580467256791231112085630,
    color 0x641002939a373a58a4856709a758150769a357468921124614320,
    color 0x238430416759656784a57103a6794085476786a5951123202a830,
    color 0x27a31927890a4765805932848a463580476468a56431112052730,
    color 0x46302aa5213089573285034a87349086457698575a71162412630,
    color 0x4538896797a6013579a7a40891a49280854766452612221014530,
    color 0x508503273687849496a6408a1764597610529a16a712323153240,
    color 0x27758634a293a496a973265493518560478498a61401112052730,
    color 0x731a4892824a5359a6453a98a9861260987958725601164014230,
    share 0x8395207a94826a5893975a047643a0a4598642b55712131081230 (packedPaletteRows 0 0x0),
    color 0x23757446a6295a596346980758614842975972831901113038260,
    color 0x490a8767210633a9583649a7a8397976a2074a295621184014230,
    color 0x54423923a0785847aa08196368973350497953847916212062510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2084 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2084] treecertify1042_2084 (by decide +kernel)

private def treecertify1042_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a05774894651b0948b306786873a8592346bb450931221315470, (packedPaletteRows 19 0x57000b0115500aa400d102a840d408aa022c842e404f140789044211a090cc80060252c0292094884)) [(0xa0b8423953847509278b04a81576447812ab56ba5021313a73290, (packedPaletteRows 16 0xac040d0202808530099103480ae22170907828240925a00cc80b604330119210c884)), (0x6597a23483789b0b6294b7a8157640821b57989aab21313053240, (packedPaletteRows 14 0x1b400d8800c022d0806810921079015c48121213048080a2340259012c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x516b449328a5a739a80654892ba6081367a96682312150b5340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357294837962142a64b08546b4a6769ab377ba988a02131015320, (packedPaletteRows 14 0x1780078025a402d0216808111048822440a6121704886803b20154050908)) [(0x3a78a64095b826313470654748ba5b41358753899102112528360, (packedPaletteRows 19 0x36402a9005440aa10550102420f202689034422e208904828215c092e028ec8076044ac0294048902)), (0x6a339846a7a81475b4307546482b5b723a82b8939702121018340, (packedPaletteRows 14 0x1b400d8806c043600aa880b420aa042c8802221708458125c0515900aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x9145632742a36a653b754a59174805767ba95b7031212062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a8b1043a9796a692807548716278930a658973b621215024310, (packedPaletteRows 13 0x7c004d00260113004742069105424260a0b04256401ac02d4046884)) [(0x549a374698632809a4108547b58307a19866a7341812152026350, (packedPaletteRows 19 0x3e400a88094084a0254841a404f12078841c110a0847024b6804b201d8096b00750122412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0xa56682031b83b4493b0754892a349a86b548684112125065320, exclude, color 0x2076053456995a7486a791b3ab8960a715456ba113232172630, color 0x2a98306157113b489a075466b747a028356477a981225085310, exclude, color 0x59a6732038106587195a875a24089756a6974b0112323863910, exclude, color 0x126604ab7830948707548a8257b0a4368b3674a352121516320, exclude, exclude, exclude, color 0x726b05a5b83a471808647b821847309563ab55a312126016320, exclude, exclude, exclude, exclude, exclude, color 0x370569692b1a94a22b750ab814a07856481b580521343613420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x325166098877a41a89b07546576a99a703849532b812132025360, (packedPaletteRows 13 0x7c004c010c8812404d12048813c10a60288c40b60422c02d4048908)) [(0x948368b69ab10736a5207546b79a52309785387a7a51221018360, (packedPaletteRows 18 0x1380138024a800d101284094084a021c88222115090b8240c10a18108b0045012250112108902)), (0x786a43896ba40176b92075469b7a52409781984a5a51221018360, (packedPaletteRows 18 0xf200f8023a804520228107300a91054840e280712038821c40ae1209048362033020d4050908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x926384a7384778a108645546a9135047b57924a062112526380, reject 0, reject 0, exclude, color 0x2b53948677a683835b560476a7141948178a5a4031212052360, exclude, color 0x725144687b78b9635a654596173405879b83a8a012132021360, exclude, exclude, exclude, exclude, color 0x276854a698104353497454b98735298663b78b9071221016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a5384ab5897b01745087457b5363019748667aa912312023150, (packedPaletteRows 13 0x98082a203480a22811108b8481c21260a1304898213320298114c04)) [(0x763899a5a420576b5742b059581734601b89a1a43021812482650, (packedPaletteRows 13 0xf8807c024d401a900d42089105c4826210901436405b102d8106c04)), (0x32009976465a71569788547075839b46038291a65821321413670, (packedPaletteRows 20 0x3d0056102f00954402a045d01224215140b88244242e1095050a82454112e0497014a6405b10298114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67349069420568583b0b9b149380915764ab41a327112572630, exclude, exclude, exclude, exclude, exclude, color 0x0384b85a7618265aa7530675295a70648b465b2131223073410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x947ab36856b1039b9570754628a45753468856b76a21221018390, (packedPaletteRows 21 0x9c009d004e202701034404a101cc02a4415210a9011c4802220710278420c10ae048101476401b101d8106a02)) [(0xa896421732607564b9a90378157b3b3a96556b947b01212a52610, (packedPaletteRows 21 0x11c003c4056102b01158028a8045200288094208a04450116404912098485c212e0889024b80a4b20258106a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x4237691b31876589378496542357a8631b934ba002521061720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8946013849a2504b8397b06351b076539483a478a361212726410, (packedPaletteRows 13 0x118802c205d0816810d202b8903c241e0a17024b6402b102d8094a02)) [(0x92ba3354687743b49b705846b6915869037876955612112028340, (packedPaletteRows 15 0x4e800a8809420a98054882a421120208881c409e0903024a6402310298086a02)), (0xb263849b75aa453634a0584694b1385609787a625a12112028340, (packedPaletteRows 13 0x17c00bc405e012f004f48069101c808222150509824541106048ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x043748b39b5a70ba8735a89a9367894b2056429121221014730, exclude, exclude, exclude, color 0x4a8b9348ab1350694505746964039728853a92b521221018340, exclude, exclude, exclude, exclude, exclude, color 0x72886ba639b557b607846967103789a5ba352a5312112028360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218769544563a62a708279897a654083796ba561ab01421914520, (packedPaletteRows 14 0x1f40058083a2004841e405310238281c12160887042581243200d8106a02)) [(0xa9386129b1834673a754962965a0756394848a375b02121071320, (packedPaletteRows 15 0x57002b10158044c015d2026841130089103c84124057090b842040515808ca02)), (0x7a36547a36926b5410854759864104359868ab95948211202a370, (packedPaletteRows 21 0xfa007c403e020700954802a205d082a811540469103480ae2401110488104140a0857024b6405b022d8096a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7941280ab2a09718374a067b3619a60b793a84565a31242632410, (packedPaletteRows 11 0x5e201f0111420891034211a0490d0056402b10158108c04)) [(0x8977b60a6531083ab98085462b4953952a4675794231221617380, (packedPaletteRows 17 0x118808c044d20068815420b98004842e2817110b8825c40860847024080a3b20298808c08)), (0x9600127428975483b76b69505b1a384306957456a631212532410, (packedPaletteRows 16 0x7c204e021a8111404b9085c442e121705078243c10a2049101476804320298814c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa95514a78732802793085466918a0495877694b3312120253a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x849b067327573a6a58a9b604560a8349b579b96131212052310, exclude, color 0x49855242ba804a56073953a78979305b4aab7b1132112073480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4872a50417b59a4623784ab7486a59328083a36051661210542, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8672a9b3130945b308547672453598a47654ab8b802121416320, (packedPaletteRows 13 0x138801c2056022290114208a042c809a2113090080a33201d8112c04)) [(0x618743379a3605792086458957420486937b43919251221018350, (packedPaletteRows 16 0xac2036021b005544079015450122417102a82854122a089504286405b10298114c04)), (0xb45a1238723977ab808546618b4593ab017975388a42112095340, (packedPaletteRows 16 0xbe005e101b01178024a1035021e4415210990104441a210b08428212b2015810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x475758203964980874689b67386094759a648b6131212025310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a7658439b8490ba6193a6748392237b80132ba5612515023140, (packedPaletteRows 13 0x15a006a803d08128117220990834501a210d10468814414220853014)) [(0x21473168a5970a4b85909765985a680796a693585634212023140, (packedPaletteRows 14 0x2b10058407a200d082e440d202b8901c440e211108478243c10ae0491014)), (0x784330a6b470a241b896ab97ab478983b70257165612312023140, (packedPaletteRows 7 0x45201244092103884342426088d014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247397516a8095640864558ba185b4373458bb9161232027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097835642344710576962a7887516a28940a4982b9213a3013470, (packedPaletteRows 7 0x5600a6900b420591034241a0a0b024)) [(0x928a6034456387558ba05176ab9b45930181368276124120243a0, (packedPaletteRows 12 0x9d004e202f0093802ba0234481a210d104b84254122e0897014)), (0x0548358963ab794246a826b097816b0429a74b1aa921313023480, (packedPaletteRows 9 0x178405a402d1016840340479015c50221217048))] [reject 0, reject 0, color 0x58783b5993a6706b5806278b64201765949baa7121323013580, exclude, exclude, exclude, exclude, exclude, color 0x2a5373439490684b86079636abb4108a9556486181212052430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07885915389716a5940a83a546031a2914572b9221347a23480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x375918969a62348a708547641a587a03496b6748ab01212426310, (packedPaletteRows 11 0x1e800f004f4807a042c8802420b202b8814c24221097042)) [(0x618b3984987a0b59a075487a92b2047593647ab15231221014380, (packedPaletteRows 14 0x1b400d9006c403602130057420398044880e2053090a8283c122a0885024)), (0x0b53273445690376818573a4297685a34908a765791242101a620, (packedPaletteRows 10 0x1b0097500ba405d082a811740459104c141a0891042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x135860a480685b47970349a928394023765273b44352121971680, (packedPaletteRows 12 0x1c8056021aa00742069802c8816404d10288484c212a0917024)) [(0x07382519457409b6a674b813a89a6835b4084572b921312063510, (packedPaletteRows 12 0xac022d101e840f4087a0214480a221508468285411260495014))] [reject 0, reject 0, color 0x0587259668ba76a3a20b993ab23687a095458b9121331015820, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a5764ab95122b48820ab638b48950a41465a49321331016520, color 0x325764994082a768087b9465853067917913668112532051340, exclude, exclude, color 0x86a04155597a382876413496398647509742a46021312732510, exclude, color 0x5486057a17928693a689384a3678504974596b9221331015720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48352968b1346934808547a29b8b954302656a397b01221615380, (packedPaletteRows 11 0x2602130043440aa0404842a2115048b8220c10ae0497014)) [(0x7296ba695139437594b5a0a4625058637498b37a5a02121416720, (packedPaletteRows 14 0x1f400f8801c2046008e841540889015c500e2417108b8824440921211042)), (0x1b7a6545726599ab858a60a49b8081437693791a8902412624150, (packedPaletteRows 11 0x1e00ae9005440ba023cc01e440f210390134420e2045042))] [reject 0, reject 0, exclude, exclude, exclude, color 0x82394776974851830956a82505763948a145393102621516720, color 0x87a91bba20486839086454a9766b0947974a3b4331212027380, exclude, exclude, exclude, exclude, color 0x615398b2a895ba68a507941b05873649928a33a201612b62810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x076699a5335834629585704884a75a83270467a44211221017350,
    color 0x2653046858793177a69580469a72543a62718739a901221418350,
    color 0x617a47a698352302874085478a130987456956384951212026310,
    color 0x821496547546073798a507a35290789354696a843a12321016420,
    color 0x46a80380695a241275407546768a55370a8534979711232128360,
    color 0x7156a56498a0481a658705327a680234976498279321331072450,
    color 0x896470895a31345a564087462576879a260354596231221017380,
    color 0x2831a81976a9750a46707546459a10614585486a6931232028370,
    color 0x925873857a9407264975a0684650136895438496a612132041370,
    color 0x130793206a905764a6947998453546a387026374a782121841690,
    color 0x34125627a970a895694087849a27068254a578466812313053190,
    color 0x418952747a6096375086472749a83a09425a93815631221018370,
    color 0x203734696579a18a8655804676a14485a10379758011232427360,
    color 0x5847763a6971390a64254648a95320854979a3482001221517360,
    color 0x267418a6753a0534958046491780385a4678a7499631212027310,
    color 0x24850176a1439a945086458764a635290879a6785931221086340,
    color 0x96372a1972880934567580461476558649763547a801212452310,
    color 0x8a65947aa791380734208547264204359863698a4951221015370,
    color 0x34a9982345606574a5807127863607534898164a7a12321019420,
    color 0x8a64134a9562025970854776185507984a647568a931212026310,
    color 0x853a208961347476a0854672a685934a027a75396491221015380,
    color 0x951605a8682412974087455476947891036639877a31232026350,
    color 0x45763729a372096615858047986a4048125962488a12313053170,
    color 0x96731a2981337086754580462986553649745679a802121451320,
    color 0x639a75a6a874023387958047946095138a6245898612112025370,
    color 0x6973347a96a40534808547a8295405238968a5632512121016370,
    share 0xa0256780548b536740a943864b9ba237058534a29b12161321560 (packedPaletteRows 0 0x0),
    color 0xa3949a58607564735350a885413601739a4167347921212042650,
    color 0x5370849a1a64137590854769a25479320a6187a98421231062350,
    color 0x3716484560389874365072985a7a0953468549767921312025410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2096 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2096] treecertify1042_2096 (by decide +kernel)

private def treecertify1042_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x024186793b89baa357439586025631876058a4658512142021430, (packedPaletteRows 19 0x56082a840f404a91034501a240709038284c121e088f014768053022d6016a2095085a481d220e908)) [(0x75b1304376938ab52812859b03a97b1948b7a4658a12142029430, (packedPaletteRows 16 0xc803e0416900b4405a042d012e440110468481c1219a00cc206604224819220c908)), (0x9541380973b763a5382b8462096a719084ab74652b121520a1530, (packedPaletteRows 18 0x27400d808aa102d012a441721088a05c4422211110238485c142a0608c2046043ac00d420c910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0259ab16461803a91767b95a2934575739404b67123320251a0, exclude, exclude, color 0x16458935a7393a745ab79028936520a95646570072141216430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046571836ab67b8293578a36b3a2929548a7b9473a15221091560, (packedPaletteRows 17 0x9c000c805e020300835004a40251012840940899010c409a0910d0066045a88212108904)) [(0x8a4579016180b7b2738783412a3483b624a5064543612210a6570, (packedPaletteRows 21 0xba009c80460126a01542099805c8826281312098884c4226209310238421c112e0608c2096044b01254416904)), (0x06357251619a84b24399830149a833420598a84b78615210a5260, (packedPaletteRows 15 0x5e081a880d4206a045c8826420510238425c0c2e0494c08b6023ac01d440a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x185260748432b98653a9774b28307684a554aa9623171051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65324147a87068359869a53b727ba95b259464658702131021430, (packedPaletteRows 14 0x1b10138106c045d01264213090a84204142e089702486404b080d8114a10)) [(0x32b5886b96ab87713a40a735626541315498b465a402112025830, (packedPaletteRows 16 0x3d001e201f04134807a102480a2205309008285c121e048ec8096103b0225440ea10)), (0x1253897456b0a6a4673835a7927931b69a41b465ba02112025430, (packedPaletteRows 16 0x7c044cc02a441312088884c40a2120b08408283c1222060d014b640230815810ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8645339a6995a39286052483aab82a5b1946571102114024630, exclude, exclude, color 0x96a73b834238692a05b98a3a853928965446551102151064230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa342b028689157718969074a63579876940b2465b93213a014830, (packedPaletteRows 10 0x2b800d880ac1014881240430481822330105440aa10)) [(0x02683674ba993b128a3749a65b4563b457a985b9a917112024360, (packedPaletteRows 17 0x11a000c0806012e900544069803c8416404d12038424c121e0603024a64033082d808aa20)), (0x02663745b89a395b8a684906b24563978401a9ba1a12112024360, (packedPaletteRows 19 0x2e082e9015440798044841e280f12078881c411e204708488285412160607024b6103b010d4408a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x025985434637663b7876b0248b16307459ab779812152021580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21556687a8b36bba739483919ba3707925a6b7458901221015630, (packedPaletteRows 16 0x2c1016020e8817220590834409212090500822240c120288c8046102302118086a20)) [(0x239568b76b448918a32a8769976ab0a76934b743b401221017380, (packedPaletteRows 22 0xf800ba002c0416010e900342059802c8816420b20248a044422a12090504824041106060ac8056102b02158086a20)), (0x49256ab78a5346251391845679a4b07629a43b436301721017250, (packedPaletteRows 14 0x2310114803a202cc02e4055120a88144210e090104486104302218096a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x159244a9a3309652387058a87b5a8a4596456a0032161814230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b589a283906862bb093a58168542950b7a64ab7512113063280, (packedPaletteRows 12 0xac042c88124053140988424408a109705046403b02118088a10)) [(0x584b63052370587b9680457aa762410a786424899a12313263150, (packedPaletteRows 15 0x5e801701114208a040d012e600f220b9082480aa211504868182320258112c04)), (0xba3573b64a207894270a435b15874245096a86ba8912113053270, (packedPaletteRows 14 0x2f1017808bc02551026841540859102c808a208710278483c0c19900cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x39a74043896b948b269874ab876ab17a90165a7612312023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96887a64651753955b7385ab9820483976a3b73024121016250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45a63497078867604295a538a49a10365818678212312053140, color 0x2154745713974a3a986719786469a53820832a8036521615270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b97296456150512a42a79bb97866705389487b0604121417520, (packedPaletteRows 16 0x3e0056202b01158043a801d100e840740859104480ae090d024680a4320218416c04)) [(0x1365048385997a63b72b736929a63a75960484657b02141215430, (packedPaletteRows 12 0x8c400e082b0081500b8885c242a1097050a812540511a014c08)), (0x8baa07894651655b96a627847923a2574308998b3204121417560, (packedPaletteRows 14 0x2310118080a805d202e8817408ba022c882a404d110281253200d8414c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x425832945874669175104789a87573862575aa6031621013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85b70423367a9b93760b9832b3a81158690b74652712152014530, (packedPaletteRows 9 0xb420490154501a0a1504468182340199014c08)) [(0x98051a60b6aa37629257390434589019456a84657832112425630, (packedPaletteRows 14 0x2f10114808a204508062403108b8485c212a0a15048b6803b201d810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x04536a76912b08935164a9ba46959a38b65057b12324102a340, color 0x87521646a49a3582367850aa439872861446519032115074230, exclude, color 0x1873547b892065b848756765986b2157934529a023114634280, exclude, exclude, exclude, color 0x027a3464937188924970a68a5995802a711a756312554014230, color 0x13b6885a90aa4768a375b5a7b32764b85046570032141216430, color 0x07245265417813a9165a7088357a80a573683a9912434084210, color 0x648205192358379b47685015463809175ba56091312427a2340, exclude, exclude, exclude, color 0x73a53817451b6a608ba722687a5842b0733b819042161248560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1538a6b847033987426a73b59572864b87a204650702151216430, (packedPaletteRows 18 0x2f1003820aa804d0216808722089082480aa2413108a88114241a1093048a6404b080d8116c04)) [(0x1583abb3a0432567969472b38a369749268a04659602151241530, (packedPaletteRows 14 0x7100f8040a202d012a2815110888454409e108d05078223b2021840ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67326b48a545924a30785961ba977b968446595012135071230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x240486a33b085270964835b7a4830176a5a89b6175212a57140, exclude, color 0x07a466580853b169584a7b84373457a92074a93121236056180, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6428349aa730858b741937046279b641867ab597ba02113623840, (packedPaletteRows 8 0x6c10552016404710298484c14260613014)) [(0xb608243793b1895793a3948a028a563ab27854657502151214b30, (packedPaletteRows 9 0x17a00bc1035201a880d42009801442261095044)), (0x8717349029a687ba682065a49353b6a986b72465ab02134214730, (packedPaletteRows 13 0x3a008c4046041701075007a402d0206441712008282c122e0613024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb18762a6a807525968789056b53694b87a9b7a9301321513260, exclude, exclude, exclude, color 0x192438b4757563823805967694a576b894a5485002131614230, exclude, color 0xa952b38b2857036ab99a5877851417a68b67587001232162390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa29814725683a0836ba0b5946168bb046285a4657512313034210, (packedPaletteRows 10 0x2740158805a4015082e809322049015c412e1091030)) [(0x1250ab0386a0854a5893846972b84954136b06a47932112623580, (packedPaletteRows 9 0x38209a022c80aa2815110a88454412e0913044)), (0x03582a46a3b4a97413b1b708369368267409a648b971221018430, (packedPaletteRows 8 0x5d00450116600b22059082c808a2405108))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x234a10a964587769839568a54695783a14875a8013212025360, exclude, color 0x2358705456b7aa48797a2034b8062149589188a113423031570, color 0x73429486a59a08397a0817965a382086754a656114239021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab339208ba6281a716847596b4928a37b057840071321913260, exclude, color 0x48730367086594182594876a74689215707b990121323653140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57a4130736a085264ba5647898624874926a068a4012313283150, (packedPaletteRows 14 0x1710178105c043d201e8117210b8880c41062057090b8284c120a0617014)) [(0x2387758a467a6096310b45975942804963528b496813221514370, (packedPaletteRows 10 0x2a8801404891044809e280f108b8810c142a0915044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3084195b6958065a9026b7825674b28694a9448712313723150, exclude, exclude, exclude, exclude, exclude, color 0xa4073043459a56208697559726759b604165ab6121323173420, exclude, exclude, exclude, exclude, color 0x49b20286086564360547b675347041b538159a5813212372160, exclude, exclude, exclude, exclude, color 0x25b734671a83a67a0456b84b97654a302898ba0083121615270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a2537947b70693820378564568a48026a57b465984213101a230, (packedPaletteRows 9 0x3820ba203508168117140388444212e0911044)) [(0x36571236b7b0487399084761269580487932584aa951221085360, (packedPaletteRows 8 0x1a80250826420b202b8485c21260a0f048)), (0x9b2503247187a138b3a78905875ab50798a244656842131014230, (packedPaletteRows 8 0x9d004e08270115420ba02548816108b044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0258357378467a3295608a4a9485429670834841167210912a0, color 0x0454298a6809861a359b6a489a45758920ba326131223053140, exclude, color 0x2589725b701419a336857a574990a6582463a38064121496270, color 0x409b082634637489045762765851974082a8978125313532160, exclude, exclude, exclude, exclude, color 0x95a29b0473469a6b30a172673870a43629465a7113225065410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a63745758467158138b6747836b845236b0b350901221413570, (packedPaletteRows 13 0x15a002c1016022690134406a104d02268095300a91054842a4051084)) [(0x9b58a4457317218a61b7260967298064539787988a04521615420, (packedPaletteRows 14 0x271005820ba401d102e8417408ba021c502a2215108a88254408e0a07048))] [reject 0, reject 0, reject 0, color 0x1707639a83783a5435826072658a46a729465a8502141216430, exclude, exclude, exclude, color 0x350597464862694a28495a8725692150877688a101323137640, exclude, exclude, exclude, exclude, color 0x0345896b780467812a7432974b68472950a6bb7123913032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x4b38a6753957813827a2048369a96b3b4985756476021b2024530, (packedPaletteRows 10 0x740038801c100e02269017420aa040c8816404d120)) [(0x9631430a72b854754825608973a87917964124658a02135216430, (packedPaletteRows 16 0x1d005e202704175006a405d081a8117300b9105c842e4057120b8881c422e204b090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1782a6937574a096531034895a42a8064a927465a532115028630,
    color 0x2435690671957a781357816485a463a824569a436401221089370,
    color 0x8237a316545940a698409476824589607853a56a6712132021390,
    color 0x736052348279a08459194a836a8955897a460465a011232162730,
    color 0x05834276269a6571a8469784054a3988510a79359713212032140,
    color 0x82a54137964364739866038592a589795781a4651702112025430,
    color 0x923780764595493685a6748a0245601638a95a958a12132021340,
    color 0x8741739839a065a624109687928646a1087945644521323073120,
    color 0x02186a85356a4645768a390243a787930856153997127120235a0,
    color 0x1257863a97a93a42883594a659846a06284974656402131015230,
    color 0x0549127a286836738194a8079565947961850a35a731242032140,
    color 0x834510a3697286a297437a915768a7a5910864659601242125430,
    color 0x3985a46327a87092750729636a58901495a684657612142015430,
    color 0x13a548769a0997583639287a897632867a5404655002141216430,
    color 0x5994a2433a7085481a717508698356408975468976213210132a0,
    color 0x84a523983a708576294401697a27497a0861257a6911323013840,
    color 0x7a34463929605226860854935387681405397a5195182120a4160,
    color 0x0357a2164654982377589a046948524a079533451a81621036280,
    color 0x80932647a17051a83a90853775698678a25944650432141516230,
    color 0x5730272a4836a9643638479114897789164504659601252182530,
    color 0xa71465378164582a4599380a67368a7914a855647802132021430,
    color 0x95386042842073438a976483956782731946059aa912165051280,
    color 0x12572956a8984346837847a193a873570462974a6401321015280,
    color 0x26586519375780947807265a937a404a38659468a912312043170,
    color 0x2579041a65068671367584a243a5838475190a499012332824160,
    color 0x5a6364457a38961a21279603792342705394885a3401421917560,
    color 0x642783935a0916374395a682857635a9026874657802141215430,
    color 0x742846457560a75933087691698a7029538648599613221314570]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2114 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2114] treecertify1042_2114 (by decide +kernel)

private def treecertify1042_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1b3243a8089a24597820657497ab5749a384576b6820131571320, (packedPaletteRows 17 0x17c001c805d202e84174043881541426091504258123308198114b00951052482d210c902)) [(0x659253824471a7b187906584a7b6996ab37738b68b20131012350, (packedPaletteRows 18 0x1b04158083a80252016880b4205a045c880a404111048425c0c260288c0845802a88294050908)), (0xb84752634951286172b0657448b79569738378a6a920131015320, (packedPaletteRows 14 0x2f40078028a40450802220510848241b40298414c08a5102a80992114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x69a2578415871a138907564786a5276853629b93201310623a0, exclude, exclude, color 0x35182734976a984709672a495872849a296b446150813023150, color 0x8b65493268931586075847528b94a5b6a36b72b12013104a380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6183495853a276a2b530ba4738759b8b4a8954658a10212024130, (packedPaletteRows 16 0x6e0036201b040d8106c040d0806809330098a004441e211708436404b021d4412a10)) [(0x92b380457a9176a1873874953b54a78b5849a4656520121014230, (packedPaletteRows 13 0x7a009c0415080a8095220a89004442e209109078421b20198406c08)), (0x7133804a54627582973b948a3595b78659b17456ab10212024130, (packedPaletteRows 15 0x3e20228417210088834412e0a13048b81834091a0286c80a6101b0219440ca10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92a4105816634735a9089657446978a78963557320121831240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62a751383188799753a09b5a62465a9b587b367a5420121061320, (packedPaletteRows 13 0xd820bc0125022644011103842441412091104286405b0825420aa02)) [(0x43513928b7a7436872b0ba7284265ab51368a56b5610164041320, (packedPaletteRows 17 0x98029a801d202660131409890044426209310228243c10aa048ac8056101288254206a02)), (0x43a19082ab274b657b992a7584265b5a986875695610164041320, (packedPaletteRows 15 0x1f001300475003a401d100e8407404890104440a0917014b64053080d4406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x98364065742743b9a2a895645671a954a5b38521102320b1360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79411354985203579806574a68054168b63946b223167071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14273086687a95293578a976b76283b948595b365640121014320, (packedPaletteRows 17 0x3820bc045510128111210790154502e2107084a82454108a0614c80a6105302254416a02)) [(0x387291b59a5623a238973684b846506287545b895604171041230, (packedPaletteRows 16 0x3c401e02269015420a9101480aa241309098425c121a0855030a81253201d8116a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x29657486b8a49841358627ab2802a97b69417a1105521076980, exclude, exclude, color 0x93827784655a4651437681aa36570469754568a102231029430, color 0x47391a2a8208927ba6869a33947667946548756102138041230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1739ba298263b4659b63a475390678256549756204151041230, color 0x73a901295a4b5b16476329a3b96a869712b9656240515032140, exclude, exclude, exclude, exclude, color 0x1856879406b429373769b97b6aa793688b4a76a204121018420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51a39b3883b24745708b47597b95697a4b3a749b6410212023150, (packedPaletteRows 12 0x5d002e20229003404390104442210950426640530219420ca02)) [(0x21836b5a854597467075638979384973684a38466410212023150, (packedPaletteRows 17 0x15802ba800d012e6009220b8a004442e2113104b8814c21160915042a64053022d4216a02)), (0x134b79a8a8675368a03649874975a82679a254795620121014230, (packedPaletteRows 15 0x5e802b10135003a401d080e8113300b9105c842e404111046404b020d420aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x213967858a749b577ba384893b3b04a9594b864015212023510, exclude, color 0x5926370a64a653b78097519743ba659447b2984210312532610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037a46598a92893980546854a619864aa743864512213023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a480b969a372339ba123745a8b17a5568b794561520114024630, (packedPaletteRows 13 0xd8806c102d010e440f14008885c121e08450305812140511900ec08)) [(0x083792486953aba8b65b5a04971793646ab982655641125014230, (packedPaletteRows 14 0x2b04178108a40451022810f300b9084c409a120705026801b200d840ec08)), (0x804b732a59715461358356027a27ab8a964b84569620131812430, (packedPaletteRows 11 0x46201a840f300b9083c481e208f10258425b20118414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x253a749791b86982434180b254653785b685a65160932021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1aa08978097384967b4368a893ba6792b04ab56224131041230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7238304ba2b65a187290582a498279a8437b5a785641135014320, (packedPaletteRows 14 0x1f10178026a204d0106440d14038814c21020a0d048682104052d9012c08)) [(0x842609732737621382bb8a9791ba83a4856a596356401b7014320, (packedPaletteRows 12 0x8c012520128103220a90104440a120f04218125c0525a004c08)), (0x843a092b27b675b29167369a31a7b16a47b9564a5640139014230, (packedPaletteRows 13 0x11c008c8046202304118088c01250202220508468245b200d8414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x182a73139665973b95905b8489637b46b578456240125041230, color 0x247a39865198578694078654b785a739395ba56110232021340, exclude, exclude, exclude, exclude, exclude, color 0x73204a3b95b18a37057ab49837b7a42825b9856841125014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b3104527baa972836a38409376ab879265427655651164014230, (packedPaletteRows 14 0x320138809c044e00aea005420ba0204411e12110843824541091a006c80)) [(0x36920a34745ba98729786a53a54711289a4427565610136014230, (packedPaletteRows 15 0x1e021a90174406a104c842e280111078425c142e091704298185b40219010c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6b38894798217a433ab04699b6a44a61b846557110232028130, exclude, color 0x1427a848b963995b09a73865612b6574a462756330129014230, exclude, color 0x142989b3567837097685ba43568b79546784956230121014230, exclude, color 0x03a2758ab786092b645a837154377b45a026556431126014230, exclude, color 0x763483b5a2989309b543695b7117b9284276556210164014230, exclude, color 0x14743689ab69283a09a72865b13a9514ab45756220136014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x764893ab725b359a20357694b9a6712a56b427565610134041230, (packedPaletteRows 15 0x56201f04174088910448422404111098824c40aa120308448214320218410c08)) [(0xb376987a5a9213257059367a894b62a5964427655640131014230, (packedPaletteRows 15 0x5f002f1003820bc0846022f0047408a8a04c48022213102284244122a084ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x125b7a67b96a36298a3473945a470a569a62556042131014230, exclude, exclude, exclude, exclude, color 0x23765a169b77894b05783464a384672949b2656130125041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a7260b6541a99153a0498752456b84a765a43b8b20121614320, (packedPaletteRows 11 0x1e2027040f5007a204d082e808121059015c21260497014)) [(0x365601321787482a79bb5a7628456856a39987a5ab20131091320, (packedPaletteRows 11 0x1e009a840b220b9080444122117090b8283c12260857014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6985253b37a467b39847b0835398567a2946529110224041630, color 0x152694b637b38a8692045629b456854a953a28a320141015360, exclude, exclude, color 0x23b73588476b7542094a386ab25846b77856446110213023510, color 0x7524369b1838943296702a5456378964a56796a120151047320, exclude, exclude, exclude, color 0x0487b9b368a74ab22970846a8987619a3a69b56123124041320, exclude, exclude, exclude, color 0xb5608545176614b33289a57879762b544a2b8a7230131012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19b52709a877838363408659564a963497a437560920121614720, (packedPaletteRows 12 0xbd0056202a900b408b98044882e4209202288814420e1211024)) [(0x19a769a0ba34738540895463765813b25172567853201248192a0, (packedPaletteRows 14 0x740178806a804d201288134089a0254882a420d12068825c24120851024)), (0x481b9840a9b76369a07854935196a3a28b62a67bb620124718290, (packedPaletteRows 8 0x5c042600968107404191054240e108b048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x0b5736816575029794a3882496762b504365798114223043510, exclude, exclude, color 0x273b398986846a7b05a7b346a3574ba78646556110212042130, exclude, exclude, exclude, exclude, color 0x964b87076a88240785493ba9622413b613697a4310217326180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354705628184b1367298a3746a49b9736ab7b386a620191012540, (packedPaletteRows 11 0x26800f010b4405a102d012e441712008884421260485014)) [(0x85a591631372ba345047a3866348528ba7576b4a4920161071230, (packedPaletteRows 14 0x2340118207c014d402e841330098a04c4802221310898824c40ae0605024)), (0x5794218bb8baa862406a752967a39149ab8436573920115065420, (packedPaletteRows 10 0x2b040f4207a024c80822205108b8483412120843024))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x258574a936bb87166a0499781aa926584365769110224084510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3560863a48a17382a7594694528749a374a9595220171016820, exclude, exclude, exclude, color 0x9560758616431496824ab37438b72a567a295a5230171012930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17840393b3876b572b864753a73862456894256b5690121014230, (packedPaletteRows 11 0xe082b010d420aa0415012e4211202088854422a0917014)) [(0x187a26956b93a753803594a638a76425a98694a85640121014230, (packedPaletteRows 13 0x38208a405d100e810f21079015c500a240111028815c142e0917042)), (0x1838069a374365ab8b3a7654a765b4ba728245ba5620121041230, (packedPaletteRows 11 0xe202f02114807a2045020e440111098484c211e084d024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x18956286a4737a8b7049b8664789b74a4975656032131041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92772ba42685b745806b331765865197b468756130134041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x37521024a9a82989357a486572895468319679355610167014320,
    color 0x14758036a725a93697249568a92758349579a4876520131014320,
    color 0x1647a03725a8269231537498a6a958194a5485a75620136014230,
    color 0x3a4562a712846087593075847519a0345a6694859811232062370,
    color 0x28aa375848637a51493064938a95364614a854657910212026130,
    color 0x13653a749858a3792650486a93a789696a5429856520121014230,
    color 0x2a17838a8a99746739506475a84565697a1391654510232021380,
    color 0x15698237a982a98742636759349a84752a87a5866500131041230,
    color 0x5819735a6497a9928025674aa8745348a692a4784610312023150,
    color 0x1327a7848945a39260453a979875a4a9786659a85620131014230,
    color 0x8753064867398719673325a9485a293a915274564120114025630,
    color 0x12490a7836973292563357a8a76498a627958a966540151014230,
    color 0x098a4275a3473862937605a88953656a879247656511124014230,
    color 0x16857334aa29897a50a84573935a1798216427655620164014230,
    color 0x197207346828a29385a3a85497a57968a2624a675640131014230,
    color 0x387a567084315391a82029854654664a9574759aa920121617320,
    color 0x285901677346a96a44538a199a73485a63734657a710282025610,
    color 0x781a3052654993a58894a706a4976074a25429685621138014230,
    color 0x78850394a54261597462a378927181a654934756a920113083520,
    color 0x18a7362979523a2590498a766537889a4757245a5640131014230,
    color 0x964307156a42738259a350894754368a897166457810212a26130,
    color 0x426309378a538a78912a4569737852a576895a465610124014230,
    color 0x6495483a7953761a28537486a38952a06758762a5601124014230,
    color 0x07a62a6042895847383491a5759145349676485738102321726a0,
    color 0x63a7024854872a74189364a574953329687985a65610121039240,
    color 0x3978a5847a631523903a467897465487a656a4895620121014230,
    color 0x6705939a378639a82a8547368457124a85942a855610126014230,
    color 0x3102a5789a53197868369a756738998752425746564012a014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2116 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2116] treecertify1042_2116 (by decide +kernel)

private def treecertify1042_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06243185687ab937492297056b79ab3706495b375614125041320, (packedPaletteRows 20 0x6a4055101a810330049010c422e2091090a82854112a0850d00a61042c0294414a10a5014248212210902)) [(0x34768125aab78029a43803975b93b097b84b528a5614195041230, (packedPaletteRows 13 0x178022a100cc01a440d21069010c4222120f042281213401d8414b00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x563208074aa953758689436b1984b4982a45676112236124530, exclude, exclude, color 0x2a5737819b83ab87929a75412b4930a83a45956014125041320, color 0x8324605a64a7449b01375827a891607a2a73b57135612023b40, color 0x7834b1431a9ba298a470b353790567485927a98225181051230, exclude, exclude, exclude, exclude, color 0x3692607a890a41938b78b3a96ab89b4045726b4271136017230, exclude, exclude, exclude, exclude, color 0x23169b87967754a848026a9a8165a2b754768b7010154241592, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x429967834a73495781a08574ba613504896853266b21152012370, (packedPaletteRows 12 0x4c015d021e601321099013c422a108105065105280a92400904)) [(0xa54b79824473608531b0857479a10839476239786b21152012350, (packedPaletteRows 17 0x15c00ad004e402b0415804ac012d022e421720298a04c4826220cb0065101a8099240c902)), (0x65493a7244836075316075848a91073948629a87b821152012350, (packedPaletteRows 20 0x6d0056401b004b40899104c842a2815120a88854410e0856d00b6105b012d6016a2035015a482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x839260677a47b9348204a86ab3678490ab456ba112231081730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9683429785304617b985083976b757610b854465ab13212042130, (packedPaletteRows 12 0x9c0235201a810722059085c421e108ac80a6105301114414a10)) [(0x25638036b718a96a47b104a8739b7a47860294567913221041630, (packedPaletteRows 13 0xbc00bc402d4016900b4405a102d02168097090a8422410a14416a10)), (0x12437a356859675978680497a37a8058194a6465b623112042530, (packedPaletteRows 13 0x38202a404d102a600110488280411260856c8046105b01254416a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x534977b86526869b1338972b89189670544657a021132014630, color 0x536680747a718a2981a5904a842046597393509123721536280, color 0x52a384aa687643717063259167915674a845687023112052430, color 0x7451167a9728084325085467969a50291673596323148031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24aa90388b779a18b396054a37356b620a8947b85651164014230, (packedPaletteRows 17 0x5c002d0016080b0049480191054809e280f04468180c092e028ec8086101a8825420ea02)) [(0x1829b398b537a6a94620a549b346525a9b656ab46403121015230, (packedPaletteRows 19 0x47000704114807a20450822811140439804c809e281512008283c111e084ec8076103a881d420ea02)), (0x349a27a58536b21b239076425a256b6a37894b3a5601174014320, (packedPaletteRows 17 0x15a008c403d4012900322099013c421e20570840828341086049701496404308214410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a83637954b5a3875279286465079483a5a94875602161014320, (packedPaletteRows 15 0xe082e8815202b8a034411a204f090b82804112e0848c8086105b012d4406a02)) [(0x1243a87295309b73b4959b72465b9537a6467543a602161015320, (packedPaletteRows 17 0x3820bc0245400a90113007910445022241110888823440820888c808610430121440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4673182bab0369342a2a9487a1983ab7a867b56102184041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a4b83726506547b5678a37a63048719786b4ba101232812650, exclude, exclude, color 0x8a794702350651592653784a83624780678a490312215483610, color 0x459736273a098a23196a9255198a53678a34556201164014320, color 0x492060378483a359b8a06a8706a89b273574697112214624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x125766b987aa87b420a824b74653b7860a598ba55432131016320, (packedPaletteRows 13 0x18109c0115200e808f202088824421a205304256404b0119420ca02)) [(0x17534628873a80b9620b965446509a74658567439832191017320, (packedPaletteRows 14 0x2e840940829082c80aa2805090a82854108a061702456405301294214a02)), (0xa2b79678845190b8a08b49524653049b85a954ab5632131014320, (packedPaletteRows 15 0x57001f40158802a8015200e808d30079103c841e404d140688834411a204aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7395815a1482098b0593a476740a95484a279a4223171081230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4627384b37772610954685b6984065b2658948a012313523710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x804b1a365192703568770a8352689972468ab456a623141521430, (packedPaletteRows 14 0x2310138040a025cc00e440f21078482c21260893024980a5340259008c20)) [(0x135a974684a5702a83b0b9832769ab021785a4567923114024530, (packedPaletteRows 14 0x2310038203a8035022e809314098904c41262057084b8222b2019840cc04)), (0x034a68b37b65701528a9674a2bba7275198604568a23114024530, (packedPaletteRows 13 0x38209c081d200e840d30099084c441a211305098184340119012c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3272980a467687a44a839629a5174685905a480061123913720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa897083b937b5a37a25295066b710648397459675641165014320, (packedPaletteRows 15 0x56202b00958028a204508228107220288814240a0a17044b8210c0909a004c80)) [(0x86b2729339205ba731590b82b4a10748396459675641165014320, (packedPaletteRows 17 0x11c008c801e202304118026a1035021e601522078883c42260a15030a81253200d8414c04)), (0x0b29793a684870375b225ba949b138479a0a57835641125014320, (packedPaletteRows 14 0x2f80158026a405d102e808722099013c441e210d09068424414060494c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a4059a7959b2163206b8a5b486834a079a4b655621135014320, (packedPaletteRows 12 0x7c401e009e90114408a1024840a120d08468224c1086048ed00)) [(0x347b94b37820621382087695685a59038b4894635621157014320, (packedPaletteRows 17 0x158044a4025022a8093300b9085c80a62413108a88254212a0883024a80a534029900ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x324b6059476b383b562b7794197836a49847556021185014320, exclude, exclude, color 0x546908aa732763a581734096970912587646578123214094530, exclude, exclude, color 0x627a2854831077a33875696a805196245a64335014123468270, exclude, color 0x468972b3b5ba38204678574515734a6b8a74556021168014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a696980a8173908ab524657890ab568a67957242171016320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6579733921a8b182a24b6805465830b6479a864b0502151416320, (packedPaletteRows 11 0x5e082b00574205a024c8826404f14028883c421e204ec80)) [(0x079862958158513272ab94084653840b7a5ab536b642131014320, (packedPaletteRows 14 0x1f80078047a403d0222404d120688834412a2045090984254108d8412c04)), (0x347b738b269a15a7b04a5629256a960753b9a6875621134014320, (packedPaletteRows 17 0x118800c081e0092a00948019104c809e220f1089881442422108105018125b20218410c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1238698704a358a205287a597490356a6a53756472161041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8712b0252586b7375a80974a8296aa370b543b6a5641138014320, (packedPaletteRows 10 0x2f20118023a103d02064409202b8884c421a0a0d044)) [(0x7b8332a4985095293a64029a85a8b103786659835641165014320, (packedPaletteRows 12 0x7d003e401f100f8207c083e00ae90174402a102424261083024)), (0x0382495768a2607321b97684b5a72137960b54675641135014320, (packedPaletteRows 8 0xbc01448826421120248844c240a0a13030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1384264379a4905a90795483b689087ba4668ba5ab23121016230, (packedPaletteRows 9 0x7480ba042c881a40571082882144092084b024)) [(0x08581a709167a6475b624a03a492403b967376826b231413218a0, (packedPaletteRows 11 0x2e802710114808a20450116420b202b8884c242e0a17030)), (0x0a27456364b83a798584170617b364057299357bb912218025310, (packedPaletteRows 11 0x5520228815408aa02245012240910848811c21220847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa902029b45965807954833745b41a076154a7b4716212a62190, exclude, exclude, exclude, exclude, color 0x687ba4360859281ab4567a715802a7437536424312216573810, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8543256a9784173b8a6704b5643047b85a3ba8733921162012860, (packedPaletteRows 12 0xc025e00968103220490114440a205309098425414020883024)) [(0x0a48b572829094618573694273a168943b063a483921165015820, (packedPaletteRows 12 0xbc805d402a8815420aa025cc0264417140b8885c422e204b090))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1b275899802469a760ba752576368754a84b979024161541820, exclude, exclude, color 0x068954a47a6a8b27681099373870645aa472856121552032410, exclude, exclude, color 0x6389a5bb58049b164267389310a4965825984ab021132412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a6933b813b517b86802a494658956403bb39480502151416320, (packedPaletteRows 14 0x1f400f8807c083e011f00454802a1054c02a441520298a04c421a120b030)) [(0x7525b73ba13481b3a0692784465a873406564a879a02161415320, (packedPaletteRows 14 0xf100f8205a4045082e600522009085c502e2217108b8823440aa0895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x12a562987847398aa076246586a3b0543468707502131416320, color 0x25497b56805a49789081372b727809563859606131423143520, exclude, exclude, exclude, exclude, exclude, color 0x0b2566958a04673a49b52495912ba650568a9ab132113023640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x125b3a094983a7378924257a4787a43b958897b35602151014320 (packedPaletteRows 15 0x5e8007040d5002a4035081a810d404698034881a404d120688434411a204d084),
    color 0x15486082aa673993a2520469a7a97974065479386532151014320,
    color 0x378842640250654a3510a3789a7a5094876576a46911232182430,
    color 0x73620397891a50457860168a43984580a47294566a12231421530,
    color 0x582976a3a951787136230a9768465846a952a5796403121015230,
    color 0x7485467221aa503a69890856729093a5874837946512136041320,
    color 0x94a78274258065371a8067846398450a763a69345311232062a10,
    color 0xa682607537974a457094358691885a96021438695112213023a70,
    color 0x125780a98a78a942807524a646564975038934655632161017320,
    color 0x109aa73158647035276630478984970a815424569622136821530,
    color 0x378920a7824065a7359465786549513a84056a844a11232012370,
    color 0x3472098385972a8a26a94207256a0673958947535611164014320,
    color 0x6207878a91345189279a0284465945a7036a36970532151416320,
    color 0x188a049357675a92365364890aa7602a985295786543121014230,
    color 0x80923497a646827531649087a2513608795578a90a21134514320,
    color 0xa308826a4955804596741a382a776058429356479011223736510,
    color 0x6327392aa181187954a5068256480564739746899502131476320,
    color 0x058913a7a5806871934a2965a64469517a0725849721132062830,
    color 0x577924289085645178350469a4840695781968141a31232062730,
    color 0xa64982375a40852593638a097191a705961a45466713228014530,
    color 0x671a78a323432982376498075aa85528716952485601164014230,
    color 0x87382a479321a9a1523a65784656930a874754835602161014320,
    color 0x0a86982a4535708252793a84a6434518690735646012117473520,
    color 0x948a20765138a1253759a6085640785a964463956832171014320,
    color 0x2379a2857a90178a30a589724653057a896986455462131016320,
    color 0x4a6573942390135720964a28768a0397865879a65621154014320,
    color 0x8173a6a25029298a5907248667818906735375465645134014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2120 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2120] treecertify1042_2120 (by decide +kernel)

private def treecertify1042_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x532a81b52792a38ab94b79a2478ab04675894b786930141081320, (packedPaletteRows 16 0x5d000e4017010b8027a401d082a4041104b84814122608570146610130219440ca02)) [(0x325a81739b694a7a82b436756498307564889b275620151041230, (packedPaletteRows 17 0x39003c105d200a880f2204908548082209709098224410a9840ac0875805a80ad240e908))] [color 0x9831609a6a2b7352965432aab489b64a194567a2701320b4630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94380915673853b7a7b6227864b6a8495a6897b230121041320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x85126534ab48773a8937651976256709b8456b9120231082430, exclude, color 0x6524a367872a537859a8254546038467746a898110132041350, color 0x1322576ab7a9478439b62968254b07655473b69830181051320, color 0x2518342ba49a587579a2339b7403874bb749346150812032510, color 0x9835b1531693a298ba0966879304675845276a6224181041230, exclude, exclude, exclude, color 0x1a357674254b826334987467a89807565472669820131051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a57b8696541a1843738945836450432a796649a510221036780, (packedPaletteRows 19 0x4e200b0405808ba803d2016600b202b8a05c482e221710808824412060616c80a6104b022d8096a20)) [(0xb825707696471318a32684373468545398a62a462910521054b70, (packedPaletteRows 18 0x2f8017a00bc405e080f01178049a40451016441520208824c241e0903030a61013020d8086a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6208195754a78389a659a6bb781593b65775b4b132132621380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x214b0a88ab79b6372545857893a857621946595310214024b30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x192b30584866a3293577965837ba887956aa56275640121014230, (packedPaletteRows 18 0x2f4003820ac014d401290134409a0445012e60172207908548092120d048281243202d8114a20)) [(0x1934875229a62b37ba90b852b28a584b759a57395604131041320, (packedPaletteRows 20 0x1c405e022b004f5006a204d0212440920268a03c441e2111084682434111a0847024a6403b0821440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x531737668b8a32769898a13b6895097b56456a9120221051730, exclude, exclude, color 0x35182a9946a8482706879674597982642946746105313023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7193a26ba2b97a86a936598b45605386b1a53678b810212052390, (packedPaletteRows 15 0x3e801f100f8207c02450812811122008822412160848c8046102301114408a02)) [(0x50937245826738948631965a4566a703918b6891a810242172350, (packedPaletteRows 13 0x7a005c105e008e405710218483c121e0852c80b61053011d440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x23771029b84b55a9b1854a3a51506847b9a8798130132472b30, exclude, exclude, exclude, color 0x42556a78977399783584136a104856a368435a3012912024570, color 0x8430607698976b2425819ab371954a6037941b0124628138720, color 0x526a97337ba8a369954624560346ab57647a371120121054320, exclude, color 0x736990ba478936b23769545615a430972375150012452124360, exclude, color 0x74857a2332989a3609872658109385769385756214164041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2174ab598b359a7629637aa624708a74692397626410413023510, (packedPaletteRows 17 0x7802ba80452006811730049105c502e221710808825c40a2120b04458211b2021808aa02)) [(0x2133bb7a8745a6467943baa8b470689a4b77a65b6410212023510, (packedPaletteRows 12 0x5a200d022642072020882442416089303036401b020d8092a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x613270b654b9846889467987362897baa937474310214023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79850b45a326a45a3968b93a54836b9aa239864110412023150, exclude, color 0x8364487796a43329647972a80675394831a97ba120521016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa795023685648797145178423429a264a9583641b830a21013570, (packedPaletteRows 13 0x15880ac103d201e811322008823410a60616d0056400b082d8116c04)) [(0x2b3438a27b2164a14858ab536a875045987629685650131012430, (packedPaletteRows 15 0x3e200b010f480ba205d082e8117404388404411e1213042a8124b201d8406c08)), (0x82936239a3516441ab595ab27a8b505489763b785640121013420, (packedPaletteRows 16 0x8c4046081f0105408698034441a2101104688154212e085303076403b08258116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x531734864b9578298493b296b407859642a6846120713023510, color 0x927840651853b659a7348683720548672945676120131924530, color 0x127083b7344156a58472185a93a46258799a7563208a1012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x195469848ab7324a675ab26b850a89b462476ab320131021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1238345b9866a2a96b4825754a90789453a49a785620131014320, (packedPaletteRows 12 0x2a0404410e2053090682434111a0857030b80a5b202d810ec04)) [(0x164493287933aba86274858b5720a954836b86a75620151014320, (packedPaletteRows 18 0x1f100d4806a20350226600920298a04c4826221310808824c408a120f0843821540c11810ec04)), (0x72b9047338a89bb3a46258a28611968b37a6389a5610124014320, (packedPaletteRows 13 0xf8807c043e008a8413210088224241a08570304680532015810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2573498a738609270ba461b7590291a7689b756413126014230, exclude, exclude, exclude, exclude, color 0x17b4978b95836a8a5476547243a0578ba973b56220131014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1627033b9ba6a57324876b2ab85974b536a83b575640121014320, (packedPaletteRows 15 0xe082700918026a0454882a240110448484c11220853024980a4320158410c04)) [(0x13b829984a63b9236458b76485703745b86756b85670121014320, (packedPaletteRows 18 0x70407480aa205c8812421514028881442022093090984254122a0895042a6401308298114c04)), (0x1673027b4a35b2a734ab68248a793b4a8678a47b5680121014320, (packedPaletteRows 17 0x38209c0235401a880d4089a025c880e404110498424c1126049301456402b0815810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26a577839863514b475b6864a301b8647a465a7130212042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8362695a09468aa58795781a4a5968203475679101223435610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a7437b689265792589824b82b69097835b59a75640131014320, (packedPaletteRows 14 0x2b4003820bc014502126015220a9082442022089102684834212e084f030)) [(0x82a347923569a61b75a67348ba357087265724b556401b1014230, (packedPaletteRows 15 0x46802310038208c0446008a9005420ba0434842a404910808824c12260893042)), (0x39570156b6a4781963268a7bab3498b5a73254737820121035260, (packedPaletteRows 9 0x158089a804d2012880b21008824421120891024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2507364845768b19a67a416b85374603a59b35a79810212b24710, (packedPaletteRows 11 0x16082f00475005a201cc02a4207120388854241a090d042)) [(0x2a9b03686453871693b541b845685b93a7678649b910212025310, (packedPaletteRows 12 0x2c103e00aaa0154803a20550816420f20208824421120907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x24835b7a6537668a5354879798096ab4714659a110212042630, exclude, color 0x5a864372394827a65869a725074689153849691120113053420, exclude, exclude, color 0x5793b38398a185ba8a4694560a49b361a416b62210252014350, exclude, exclude, color 0x34604258a6581ba9a76b498b62ba74892947ab8110323036210, exclude, color 0x387087994a1642a1b6762b9a589a758161a3756420823013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b9283445638083760a75ab795540b37a8738599a21421514320, (packedPaletteRows 10 0x1f0055408b91034841e4045110288454121a060d014)) [(0x7106b837457380836a92652469559043678638579021421514320, (packedPaletteRows 14 0x2f200f808ba805cc0024217140b89054442e2117104b88154242a0615014)), (0x6034129898b28479b8b736b56395730468943657a910212765410, (packedPaletteRows 8 0xbc042d010e440311018842c212e090b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a8249b7938937b7a864275607a349858196a56150451014320, color 0x9670245359323838147b4a97457ab6927a46b8b160521074630, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176a0264a8b7392ba2596745ab6b7539a649b7535630121014320, (packedPaletteRows 14 0x704098088a2025020e440d20288a004412a121708488244411220857014)) [(0x1372035a8a28b59624569a2a69b9ba45638674b55640131014320, (packedPaletteRows 10 0x70413804ba103cc01e440f21008824c112a0857030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x28a39307378961856478348965510a6479456b7150212642130, exclude, color 0x5439374b6387186228945465985061b7a756286120172059340, color 0x315743686a97293a8454972520483769a647398051221014350, color 0x0342897597475aa50262b1658625a0477962b65141889032410, exclude, exclude, exclude, exclude, exclude, color 0x1670965a4b38473238495584b73a4897724899b250121071250, exclude, exclude, exclude, color 0x394b8a85368a5916a92427560a96543bb5a1956210421041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9376049873813687254698543606753948586a4b420121a15720, (packedPaletteRows 10 0x2b1003820ac04560126810140439081c809e0845030)) [(0x7ba6954565a3621378947a3452929463780134a60a01221714650, (packedPaletteRows 12 0x7c043e00ae9017440ba101d022e809121098904444262051090)), (0x9a57066893842a4384821b8527674b3a56913497b610521051320, (packedPaletteRows 13 0x13a002c104e021a9007440aa043d0116440110448483c211e048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8235a01674564a769839486aa58470798453765949121320213a0,
    color 0x9a55603878381562431845276944a927386314a6741022106a350,
    color 0x5a17363868938a475a2847139a457026974854562910221041630,
    color 0x127349a8836a83923a7476986594784796a7a9265600121014230,
    color 0x8716a98757423442683956a745603956a14364a8a510212029370,
    color 0xa28752a896130487931672647955067384949a371301521456820,
    color 0x2517874aa578654a6398676389a0936845a9a5374610212023510,
    color 0x21873a79546497354306786592846083a29a98358001221a16470,
    color 0x3729086a9431848a9755627127195a14759686376540a23013420,
    color 0x3285043992745869a87a537195aa74681598a4275610632012430,
    color 0x938601457a12782598736445671679a843553469a410232026910,
    shareMany (0x18392658a92aba573268b976b95a470986537a566540131014320, (packedPaletteRows 4 0x1c104d10228411408)) [(0x3b2b5a6759821865374ba94a96504398675a964b5680131014320, (packedPaletteRows 7 0x1700070407802ba405d08128117404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1359075a3468a47284646879a84366957a39a3256520121013240,
    color 0x263703a9a849848a5466517945671985a34598734510212027360,
    color 0xa803509164580376278a944276a2937a480357469611225485310,
    color 0x48650347876a267387895139527a2359846514639a10221015470,
    color 0x500a2837646067a81a16548194373894a203465792192254a5710,
    color 0xa6874575408a631a74906292a8450763948184973921521015720,
    color 0x49860853953571631723971aa7694248a79565467210221068530,
    color 0x63743a92892180a1798467a528a69457a38958465602131014320,
    color 0x03862569629a17748534785a54638704519571a49a10232412360,
    share 0xb693251762587946348b97798a404987653a746b5810212042610 (packedPaletteRows 0 0x0),
    share 0xabb6652a5574824712986b4a97b07694853795ba9410121036520 (packedPaletteRows 0 0x0),
    color 0x728453a363989785a2a9866542a08369745496755610121041320,
    color 0x38056289719761258a746927a989043a678739a55642131014320,
    color 0x670435865347256385814992865a8927643734a94a10221091750]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2128 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2128] treecertify1042_2128 (by decide +kernel)

private def treecertify1042_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa14250576338a959783703854a83927b8a0194659712214042130, (packedPaletteRows 14 0x2b40158086a405d012e208d090b8222c091e028cc4046103302254416a10)) [(0x965375847a8043a278916509732ab7909b658465b814221061430, (packedPaletteRows 14 0xf400d4206a0454882a240510818484412220855030a8121b022d4416a10)), (0x6733808aab196781a93b0497329a24829607a4655724121014630, (packedPaletteRows 13 0xd820bc083d022e4217110b828440c22049701456101b0215440aa10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3a5676812495a31420439879871a74918545681026132072630, color 0x60975868793a43a4977841a0b4b198a207895b0121323531240, exclude, exclude, color 0x18b73a526987345b304a2799864b57902b46569024131271530, exclude, exclude, exclude, exclude, exclude, color 0x165077a2894938466b839073ab57879652465a9024131281430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064a29837238b6b73622947605892150498459a75613157041320, (packedPaletteRows 16 0xad005e081e900d4086a0254882a4213140b8901c10ae0617024a62023082d4216a02)) [(0x0b43263b79982a478922948a05a6b1504a785a935613158041320, (packedPaletteRows 18 0x2f800f480ba1055022e808d300391034501a240d110688234408a121304898223b081d4414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53896274670582396504b953897ba40916b4216812113034250, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24651748b097123806853794659806b45872ba9337121064230, exclude, color 0x05176a9397b64b87485076278596805a8b95456213124041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52967135a53a648ba92ba657427a90467587649b9403121071320, (packedPaletteRows 16 0x8c102e0217005142069105c8422241709008221c10ae0290c40b61043022d4410a02)) [(0x493852b61508677b2a3376b96945ab79468a79855602131041230, (packedPaletteRows 13 0x9a004c102600a69013440298044880a2805102082243100d810aa20)), (0x725400989419036ba31b56a7a675b5b4690347658a23121674320, (packedPaletteRows 11 0xe100a84054084908544226120b02486202b08218116a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38921a6730a239873247a95654785746a49565610215a041230, exclude, exclude, exclude, color 0x726414a4503a9923653964aa986b892675ab865501123031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074652894538a5b23597460a873a9a9078393a721612114034250, (packedPaletteRows 11 0x3d201e840530069103480960617024a6205b022d4214a02)) [(0x5972965a46802bab50ab75367ba95340798b34261612116034250, (packedPaletteRows 13 0x118409a4045100e808522088a0242422091104238124302254206a02)), (0x13640a02688527598976450a79a84076a4824756b832131591230, (packedPaletteRows 12 0x3a0454c026421510298284410960493014b62033022d4214a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x073b5233a186429889a760ba6853b7a55476267912191085230, color 0x543a852b91a2b9768b5640346508465a26ba869312131084230, color 0x5107825453769683326492497893b05886b45a9012716432510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x685784625a487393a65027a3b834a7b8a4b7310012116236450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba745129958b236b73675a4974835046758582b66902131041230, (packedPaletteRows 16 0xae005e042f01155009a4055102a8415408aa02248812404101436105288194210a02)) [(0x16327b758974a529849a368738569089645948255602131041230, (packedPaletteRows 20 0xac105d401a8417300490854482e2217108b8825c409e090f04478215409020286c20a6045a88294208a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x986417264096b73808564a7b91130b9732948b4238172012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05a813266b2840758ba3607894b7385a6b7254569b21134741230, (packedPaletteRows 12 0xe002d20066003108b82454110e061501496802310258412c08)) [(0xa598903a6b170431846230895a7ba29027856456b524131612430, (packedPaletteRows 10 0x2b080b4805a044cc0262413104988114241d8810c20)), (0x2489105a8b037839ab7b473a98a7395692b507b45651124041230, (packedPaletteRows 16 0x2e0016082f02158084a103501066007220188434412a090d04468123405298410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2189567453049739a2956a88a74662a857a8557061323031290, exclude, color 0x06718a693347ab933970684ab91682976a479562211a4041230, color 0x034951b4582762a8673a60567934a6854754a76181232021830, exclude, exclude, exclude, exclude, exclude, color 0xb9646a1a303736a9549087b174b607582638b9a221143b71240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04321896876920a753295678726a8387460b573a5641159041320, (packedPaletteRows 18 0x2b04178024a102502066015220b9010c422e205309038223410a60615024b6801b102d8416c08)) [(0x0b321896a6792037452975a6625ab8a54b0457365641139041320, (packedPaletteRows 15 0x5f002ea0174807a20450106600310898483c121e08930303812440521a00ec20)), (0x0432187992b950376527ab29a29b68b54a065b3a5641137041320, (packedPaletteRows 15 0x5e102b01094204a04450106600d202188434409e120f05088221c09220290d00))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a36179b2748527b33950674b56a392605b847565621194041230, (packedPaletteRows 15 0x57002f01154804a2055082a80833003908448086211110238485c121e0490c40)) [(0x04312783977890b5a39a584765a13a29680847625621154041230, (packedPaletteRows 12 0x4a10350222405712038483c121e0887030b8125b402d8814c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2a59361876087739398564a1798a4967486a556041135041230, exclude, color 0x953182a748697ab5468376a814274095354624b021153031280, exclude, color 0x1752726968384a50493a6469356a4958a4982b9032171051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa4825b829374633574a89587a1159a827398097010143215042, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367b139840288a437057a639a85b6790a28246575621154041230, (packedPaletteRows 13 0x78086a8035082a810d40489105c842e404310848285b1029840ec08)) [(0x3781b96a45208937a90a3574a4b18047928274565621135041230, (packedPaletteRows 14 0xf010d4807a04448826421714088905c442e209710268485412158816c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x751879b094a9360963a45a36176a02b72475656321154041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85302106160593b73496957b424569b8750749a8a623121741320, (packedPaletteRows 9 0x11a008c10460416901722039015c481a060d014)) [(0x769b013718a05bb87a45462a894568492603628929231410613a0, (packedPaletteRows 14 0x1f080b8107c0155102e840b2103901545016121504838212c0c2e048b014)), (0x96b01379753a4026978a74268b4560b6749846a95b28121841320, (packedPaletteRows 11 0xe400e8801404b98054842e405509038221c10aa0601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a182573b656b09484756a8b3481a84b270732a46921176041250, (packedPaletteRows 8 0x5a201d022a809322098901c12260613024)) [(0x0917856467563248ab85940634b17240893a32747921196031250, (packedPaletteRows 16 0xbc085600a2a00b4409a045c842a405711088844440ae121705058245410ae0617014)), (0x06b745a3938641a1838ab50974b6a2803b7538271921125075260, (packedPaletteRows 12 0xbd0035201e8109300b9012448122209104488144120e0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38594a746a49a5208957b7892617b98aa721865012313032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x630591721ba847283836ba75796a45a0b6424756b802131461230, (packedPaletteRows 14 0x26a0074085a024cc002421314048904c4426209310288482c110a0851014)) [(0x380519325748a72867640a53ba57964a758247569802131641230, (packedPaletteRows 9 0x39003c0445202a8411408a9105c42120905042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x276a86098473715903751848a9316a15895465110423242a630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b72186a982a348b24937805a56938957a6279645631154041230, (packedPaletteRows 8 0xac045d202e8817408ba020cc01e4403108)) [(0x03148675a397654734830a59b9a142790a697a565621125041230, (packedPaletteRows 16 0xac205e020e900d4203a0444c02640511408890444222209110278485c120a0489014)), (0x975048ab019217a263a4075b8b597607a5924756b832131614230, (packedPaletteRows 9 0xba009c104e00a28109108488244120e060d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x869a47329a40711685a580649a568048537327595721132042360,
    color 0x865509847a92062a78343709813647109a756465a711232124530,
    color 0x23614382a980595729a4a7586398417728979a646501135041230,
    color 0x02663579a982304785658a46924563487a0798359a11142021360,
    color 0x56789824453046739614769a16a57207845a25919a01323135260,
    color 0x02a5456745937a648872460531985a30479783266912116032a50,
    color 0x073a5864549221a653a8760496834890a756472547121310a8230,
    color 0x0683165989a437924787a83406372a85702a95464921156021530,
    color 0x13797025a904a62356a586799a43586194068a925642137041230,
    color 0x793501641468299a7a0836543685445a0898462a5a22131081230,
    color 0x023287584962974633a80675769a38a6029a479865111a4041230,
    color 0x7a841072a929583269508635a4938a6608956a946541135041230,
    color 0x038531641848579246a67204a5456a790385a9827926131021340,
    color 0x5860719246a30468a8940a732a4859a6845347560712213532610,
    color 0x37697091464aa63480284579184568a3976957685a21132021340,
    color 0x64a9105602977834a53289a691a28469310357468a27115035720,
    color 0x5614076873493918a8a91502925610758464758aa821323035420,
    color 0x3675507261a78923a810a43719849a29560786454912231086530,
    color 0x932480a1357823a5472693570879a08749a478655612165041230,
    color 0x629318922345a3794855a862a7862350867846795601174041320,
    color 0x8479206335452835908a56349371a69a087a62795712114046230,
    color 0x3784012715452389640a3697589a7a68045756929a62131041230,
    color 0x94277445132aa286138956707a09686349256a896901105325403,
    color 0x941379837820398a5a038947675a30a6925457265621154041230,
    color 0x82107995692835a62a873604739a5085a79275645641134041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2180 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2180] treecertify1042_2180 (by decide +kernel)

private def treecertify1042_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x94864293b5806a16385078545ab4975104396ab73b13212062180, (packedPaletteRows 11 0x4e801f00894407a0234809e208f08488243c091d840ec08)) [(0x7a6403298425b06912507864b49671a0469755a49b12313573120, (packedPaletteRows 15 0x3f002aa011480aa2055082a810d220b88444210a0910c4086104302218090a20)), (0x374560974b10a669832984b1a86b9275a9840847b215221085760, (packedPaletteRows 14 0xf80078403c041e011e90034407a102cc026420b20268182310118112a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x17356b78a47652983a8979856aa0286b53b4864025121031270, exclude, color 0x01a564749579723a380467365b2439a057b49a9621521031260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a376b856527405a923086544872936a8b79b4a68542131071320, (packedPaletteRows 16 0x9c015d400a8815408b9803c881e4057140b8885c4226204b024080a4b08194416a02)) [(0x3a6b92467941739ab580756464875154b785849a8b02182012360, (packedPaletteRows 18 0xf8007a003c101e008aa015480aa0455012e6017210b9011440820a1303018123b1019840aa20))] [exclude, exclude, color 0x31692b4460547a7359b863295b79564a8a31956201521031420, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02183695a347895a640a7ab846748039986a546152312032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28597939504a53a840189617a383495a35746ab107212427510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3985624b7580ba6a2730876446914309785b7a95a512132081360, (packedPaletteRows 15 0x4f000f004f4809a102cc01644051406890144086108904888215b10298412a20)) [(0x346a56b7950719b87141908529a5408b29689ba57012343836410, (packedPaletteRows 13 0x15a003c201e080a810d300a910548416208d102b8185308298096a02)), (0xa26534973487a36579208654b5414359087784ab9b12162081360, (packedPaletteRows 11 0x56802b04158042a205d02164041110184244120d4406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x796056a24538058b75a096ab746102764982ab87b912313832150, (packedPaletteRows 10 0xf08135004a404d0206808d30068815412160608a02)) [(0x63780265450a97982570347429815086479a3946b912113435620, (packedPaletteRows 10 0x1b4007420890844808a2815102a6205b022d8096a02)), (0x91584b7546302428b079a56b9a5734059a8a792b5a12312037410, (packedPaletteRows 13 0x11a006c045d4006811130089015c441a211710478421c122d8108a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x647a3a99810243086747892a89604375b3789a4212161b78320, exclude, exclude, exclude, exclude, color 0x7356259468aa4834096648721078562a957638a012113237540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19825b247b6a53768076844b5928963a725368a9a4021310513b0, (packedPaletteRows 14 0x2690134204a045cc00a4057120b88844211209010143610430229440aa02)) [(0x1739732a6524b5627058a484b6549a57836a84b65602131041320, (packedPaletteRows 16 0xbc1056009e880f40899804c88264213202388114122e0617024080a5b0225808ea02)), (0xa7b251a469455326908674b48799843a2753972886021310513b0, (packedPaletteRows 13 0xfc00ad0056082b01158026a405c421a1097048482104050d840aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a56885477b4360753834b286783a924b3476a8101221041650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025691874734957849ba46038964757309618b281632112032540, (packedPaletteRows 16 0x69105484262213102584254140e091704278182c092a0294d00a6202b08298114c04)) [(0x0157a2769634856845b4b80389b4657308926b1a2631221031540, (packedPaletteRows 16 0xac805540269015300791024842a2415110a8845441161087048b8215308258114c04)), (0x238b0b1946a548837567630217952602457ba9765641538021430, (packedPaletteRows 11 0x56102a8807408790854502a091304288185340298412c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03759814662542896794b0a87b69605ab33abab151232021570, exclude, color 0xa9b923a8653704670948a2746960a8913735676115245012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59021a393bb6a065808574a7429782493b6846724932151761350, (packedPaletteRows 14 0x720178405c04350802421714078425c142e091104278120405198800c04)) [(0x7356a820b41064583085744a9b89b018376243798612152792350, (packedPaletteRows 17 0x7c007c044e012aa00748069803480aa2815120a88854412a204304898124c05158116c04)), (0xa3571620b9907a5830856468a718b091367273b84912152682350, (packedPaletteRows 11 0x1f002b00958023a404c1426091304246802310118108c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5608670a9023428949586456b9134a50371b99a131252421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52663047748998b52087648b9651934b075a3982b712132451360, (packedPaletteRows 15 0x2f0017004d220090854808e241510218423c121e0853030a6203308298114c04)) [(0xa87629ba4b68763a5086741957a38417095547a39532152042360, (packedPaletteRows 11 0xe022b00855008a40450822810111028811c21060916c40)), (0x563912492a8481a2708674b758978496035396a5a402131756320, (packedPaletteRows 14 0x1b800b820bc04350226441321018a05c420e204f08428245b102d8416c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x52370b58a946ba52087541685747108647a82a8312132461350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa360246874654937984a232895985b63b691378151524031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015aa549453460897b298b7523879786530b67186821321031a40, (packedPaletteRows 10 0x2f0055500590154502a2415104a8813c212e0853014)) [(0x98b41a9275284067b8307564457695467983b975a632131081320, (packedPaletteRows 10 0x720054406a1045022e600d220b9081412160481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8256378956730419350941746579386535729a9102842162340, color 0x265651738907389a3286b7a98ba468791746ab80312210a1350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x693845a35705a967a5294b8a940658377981627421321031640, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8156274a463580735489b6426b904715698ab157b921323031720, (packedPaletteRows 8 0x8d00060123004f22059084c442a0841014)) [(0x08b8952454465371a963a70b61717609a38247a8a932112082450, (packedPaletteRows 11 0x5e8026a00f420b9801c842e405314098884c42262049044)), (0x85961082463947b3754085616a524b6508775498a712313032410, (packedPaletteRows 7 0x5e080a809322099083c80ae2417030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x83140799547916247308561785684057a564359213223068410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74a36922504a48b1570838760875b2966b5a7b2131231085430, color 0x0281379846079b42976286a9479b8360a5387563214b1041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b386597942650a5419a468371a57ab6390746294912312037510, (packedPaletteRows 8 0x6a805d200a881140839103442161091048)) [(0x09b835a24b5786a9b671051279a2650ab78845737913213082b10, (packedPaletteRows 12 0xbd001d401290134409a0254881a42172023890142116090d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa43083428b2079828704557ba90ba57849465791132125ba130, color 0x0967572a5462b29858017738a98a70691456889312331015620, exclude, color 0x1894043a9067556aa9347693293678403872463725121081250, exclude, color 0x2a8719356abb9712b867b1a23025478996b8564053716023510, exclude, exclude, exclude, color 0x0387a6756b9b927a804a24b125904a6b9476349113223057610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21573986a9058473248ab9b8a4796408a57754186a31221071530, (packedPaletteRows 7 0x16020b009740838881c42020a13044)) [(0x075715469a6ab2837a830434298289054a6864214931521085730, (packedPaletteRows 12 0xbc100d401e90174207a025c882a420312068245c0c2e0485014)), (0x085714b6794792738683053852929308547a549bb361221051460, (packedPaletteRows 8 0xac010d4026441520218811c122a084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x045691736701a738983b2258b92b985087421a8631521056730, exclude, exclude, exclude, color 0x586714a1973692906a424756063947a84a389a8302181571320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2168a57605969a8b784376b6a23375ba82053a144b01221381560, (packedPaletteRows 11 0x4e081e90174089910545026241511038425c12260607024)) [(0x015697684570a7b38284b9b4653384b7650734188921521031720, (packedPaletteRows 14 0x2b0417808aa101d0126601522098a054482621131049881140c2a0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b9984613967826aa72038b71a06375819ab757301424134620, color 0x328478b5709a2435267b571814a073857a18460061326531420, exclude, exclude, exclude, exclude, exclude, color 0x0573693402673aa87694589a79a58340834176a121521045320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x506302372887904158a954a7a97837816a4904656a13212452130,
    color 0x61845a93a45370325860756497a480634788461a7921221081350,
    color 0x05946a3584971632718a7086465738460596587a2811232094310,
    color 0x925831341a507642879a95a6453749238a6379846a08121071250,
    color 0x0213a64756a4955a894087795a38379406a685274712312032610,
    color 0x68945018a324975a6075842869a73a49026143795a31261021380,
    color 0x973082472546a037951085745a691150349a64a5a861232162370,
    color 0x487a12685203a996457068385a27094683aa96576521341031420,
    color 0x025631656754877a9970a4a9481489a1036834297a12132042350,
    color 0x3269036518a475812087544a7698149703694682a752132016350,
    color 0x0447826125a91563a5758064159a769a0179a6347831232042350,
    color 0x490582512760a73a86978054648a7034956937a45811232462310,
    color 0x850662919643a0a8753874a9841273a4860347567011225435610,
    color 0x98732416470a869575807467594054398261a459a231221081370,
    color 0x438910a3a28938942725069a765075864a965a735621471041320,
    color 0x9615272a409a538610867484791a84096757a9856731232052310,
    color 0x86302a0974047357a81678a4a93564517a8606459813212562130,
    color 0x65461832a8297a739565806487245a548273a7949402131071360,
    color 0x39468067512a457289301a76546a371605867a989814232021340,
    color 0x75a820463a0731249935864367256934a80845a66912191085a20,
    color 0x7467921583844a537580363598a26a39784134a6a801221061750,
    color 0x368576452341a29786a384148a55a0469179745a7901202126083,
    color 0x2a1467748092a6823085746879447305a96594a39532161081320,
    color 0x348126135680a547948396987a362549730295747307121951280]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2192 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2192] treecertify1042_2192 (by decide +kernel)

private def treecertify1042_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x354208595778b6b9673a7148823911792805b4656b01234142530, (packedPaletteRows 16 0xa805c882e2415110984854141e090f042a8180c092a0294c80a6202308298114c04)) [(0xb3882a972514609375b67b98a9b38069587a14655701232162430, (packedPaletteRows 10 0x2f0815808bc0205012260092021824340c159008c40)), (0x957208462b74a6b56733781a163988b42a016465a801235152430, (packedPaletteRows 17 0x13c009c404e102704138040a805c882e240f04878223c10ae0611024764053100d810ec04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x368754a2914095738698571b973664189a46585001232172430, color 0x3485587960476a726427498a988610a39569595112324031670, exclude, exclude, color 0x2395579486485a43681a9a36411a09586446578001232162530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa970137b98740856a2350a6436b4960a5417b4658b12132462730, (packedPaletteRows 10 0x2b08158089a802d0826808310828483c1095900ac08)) [(0x06a32875b1a74985b18507ba96758b29480764657541221061430, (packedPaletteRows 17 0x138086a2035082e8087300390854500a2405108584254122a089504236401b100d8112c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb2513494636a7a4650783926a91b1ba49646589032125051430, exclude, color 0x2573b7b3470939a8a578b893a41584ab79465a8041212052130, exclude, exclude, color 0x21557a4696b40a860a741838762970385a265b8341221031540, exclude, exclude, exclude, color 0x08b943836a72b61745687094691690543229639721318028170, exclude, exclude, color 0x5402036a397485687451989762976a283036570121241586340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b5724819373a0a583984037b1385a196a8254650201224154630, (packedPaletteRows 18 0x1b100d8406c105d402e900f440ba105d022a440f1402884442406108f04878223c10aa0613014)) [(0x36a4b96254903a47135089274679a4b1067838b65621515032140, (packedPaletteRows 13 0x15a003c045d401a8115220a9084480ae241711078845c41260891042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1379a6524ab85743735680969b575a49624659b002131271430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23685a746705b4b7458a0315769ba145039a87a889132120234b0, (packedPaletteRows 10 0xb0805820ac0834c02e440d202588454242e0603024)) [(0x2090a67b6717806b98335b9841789894b16704655831232142630, (packedPaletteRows 11 0x16202aa017480a9802480aa2815120a88854422a2083048)), (0x0958a37b5737ab72134236045a8941456a0b76424961b12026130, (packedPaletteRows 10 0x2f10134809a204d0826808b30059102c80a22107048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x569375a39048286b7a04b717b91850769a4659a221313063520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6518274a4b3a60953057968b8ba6970981b6a465b921323057120, (packedPaletteRows 9 0x78407c022d02168083220288814421e1089042)) [(0x6a342499510785b5a1a8036482563480369255b470912216819a0, (packedPaletteRows 10 0xf4015480aa2055020e4407202b89024212e0617024)), (0x3565a03467076824610745987845a892734a6ba19a12321813250, (packedPaletteRows 9 0x98803c04554016880d202a8884421020897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42b5099a506785a3306425b6185336b94a734ab192112462950, exclude, exclude, exclude, color 0x6804077527458320186599356839758064456a8112332642710, exclude, exclude, exclude, color 0x2975863048654a3058b1775629a94057864656b113223073410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a7786467803845210845699a654049a3567b4a6513221017380, (packedPaletteRows 10 0xb01058043a101c882a4217202788444122e0843030)) [(0x6307254928187a483b360a715869ba47619b84568501232172430, (packedPaletteRows 13 0xd8806c105e04269007408aa025c842e221510498480c122a0889042)), (0x7a0839559b269a5728340671b6781158b7a694656b012321a8530, (packedPaletteRows 9 0x7500aa044c880e240710888480c212e0909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5a3b79794912760a4567364539276054a9456861321210a5230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2905573839a0a4b89b0785436a5b71704b85a4657b312124a2130, (packedPaletteRows 9 0xd8086a040d012a441721068845c140e0903024)) [(0x253a76049804b715384756baa54b3169857406450b31212826130, (packedPaletteRows 16 0x2c2016081ea017420aa045c880e420d20298a03c4222121305098244c10a20617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32575147609697ab10965b4a4671586427b6a9a012323435210, exclude, color 0x62b4589057678b59a6b8449673804b59275a4a7112921041260, color 0x05b9877342069325068949874b630541874868a112352637190, exclude, exclude, exclude, exclude, color 0xa873905797625810a2863b2a7353b0a8473b46b441521051420, exclude, exclude, exclude, color 0x09563ab972b76513709643789574625a9ba4256421531041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x21465844923a768753990a268478954368917a955601312032140,
    color 0x1875397285364094a810945687a697018953aa976542312032140,
    color 0x385287a79a10689a17665193a234754092a874656701231952830,
    color 0x98546782a637103a970a58945824601964a52614a412353032180,
    color 0x830672051a34928a5294a8077a69805783946487a416121976520,
    color 0x25a4647468079878365a059731951a41370569858931212032640,
    color 0x396725982a1087543a683961a97846540198a4657a01232142530,
    color 0x234795aa590618a7670834a98364959a017464656811232072130,
    color 0x13a8476820976459a937658285736a96524704655702131291430,
    color 0x84955801a3367967a32a384701726389781564652001224164530,
    color 0xa7820899617946246a3137580957a6092a8744655831231041630,
    color 0x2485794a8307869a8403a6959a63456a093783656311212052140,
    color 0x6970234128a68465a3589617a358797a548104655801232172430,
    color 0x800459772a7362138738a90596a481580a974465a931212524130,
    color 0x3a20797464785984a1583607a836172648a194658601235152430,
    color 0x58271347923a4794a868530a97639a8784612465a102115052430,
    color 0xa6488562497540531749031a683a9078953643586912712072510,
    color 0x5637784954237aa23568369714a986815a0944658901212024530,
    color 0x980a50937a46376432038615637458526407a789a412421518930,
    color 0x3527104916288976353968747649568972450456a402131851230,
    color 0x704909545316372a1981a6756a54826875094a798512323634210,
    color 0x5423762a17988374639805619865476891054465a501232142730,
    color 0x56038932659487a362071a89a9873486a705334a7a12512052610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2306 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2306] treecertify1042_2306 (by decide +kernel)

private def treecertify1042_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x032a876136795398b326590b84b78944980672565641125041230, (packedPaletteRows 14 0x2f01074084a0244c02a4415210b8844440ae090f042a6405310298414c08)) [(0xa4361bab1680793729505379647893b95746b2655642121041230, (packedPaletteRows 17 0x15c00ac4056102b0415810ac04451012811114008884414220891042080a1b200d8810c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x581b757493756938a3682052864a9284676a846120413032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73260b828a4059a3675ba5281972b847ab695a785641135041320, (packedPaletteRows 13 0xf840ac101d400e808d300690104442e120904848214320098412c08)) [(0x7238ba93879052a2635085791987464938a4573856411a5041320, (packedPaletteRows 19 0x3e082ea0054809a2015022e6017140b89004442e211710268423411260841014b6405b102d8412c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x72305919640932ba6ba59a84279a3b60b568a56341125041320, exclude, exclude, exclude, color 0x9a523a7b4035163b49687b276969372535746a7110224054310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x894623a37ba0677a909b4836b378118692742765561b124014230, (packedPaletteRows 13 0x118408c011540269013408088854142a0915044a821040511900ac08)) [(0x163837592a0b8275bba96348a5b83248a67472a55640161041230, (packedPaletteRows 16 0x1c404d201a810540439805c84224047120b8484c21020a05024b80a1320218812c08)), (0x165932b72304758b9b948635a8476485b272756a5630181041230, (packedPaletteRows 14 0x71017810ac0435082a810d40429011c422e12010502821240929900ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x13a869a924879303486a59b4a54576a968a5956220131041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x167b23994850473a76b874069245605b29aa3248b6281310a1370, (packedPaletteRows 11 0xe2017080d5009a40350122421520258282c10a20607024)) [(0x65b9a473480138136898762a944569724b5254b77820151012360, (packedPaletteRows 15 0x5e801b10155005a104d012a6017210290154502a2415108a8811c21020a11014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09276b42538706b34a38765a758b64707468b56115213032410, exclude, exclude, exclude, exclude, color 0x47985618b039258b2057649a9893567b6b835563211a4041320, exclude, exclude, exclude, color 0x1297949785884673580647945634695263824a6020131512370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137538a38960b76428905734576385649ab45726921612425130, (packedPaletteRows 11 0x6802b1017802aa404d102e40531409824441126084f024)) [(0x26a4835b9705874799301865164b37b398437ba45810212942710, (packedPaletteRows 13 0x15a002c4035401a90014406a0244c02a441521039014442222057090)), (0x1656b79a430798783250a8399852b387a56437658920121b16720, (packedPaletteRows 11 0x562007080d4800a203502166009202b8905c44122049042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x168237997a027a846b3a8649a84b7498ab724ba856b0131041230, (packedPaletteRows 9 0x38803a8035021a808f22038901c422e1201050)) [(0x19a386968a0b37582754a936ba8494b2a9824b565620151014230, (packedPaletteRows 15 0xe082f01074204a0254881e420520288a01c481e221110278482421020a0f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a58895632869507693a4913a87269a84276556140124041230, exclude, exclude, exclude, color 0x71207aa9b46a9865098425983a8347ba34756ab201156461720, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b380599a09329a585b24a871a827875b30437656521114074320, (packedPaletteRows 9 0x9802ba805d082e8115140984844212a0895042)) [(0x75349b6a2980184578093652653240697a443756b621118043720, (packedPaletteRows 7 0x4d4016809312088884c42262051090)), (0x75ba163a037448365867239b314a868b514248769b20112082530, (packedPaletteRows 8 0x7c103e022e6009220b90154241a1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x52498b43706634728564916b48a659b17291589010323531240, exclude, exclude, exclude, exclude, exclude, color 0x158680852b4a617a29638267a896a45043756a0027113437520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4377125965026789423a3987468952819755a6986510134041230,
    color 0x7a436824265079139459a768283649258638a9736501517032140,
    color 0x13279939750a4787aa48635983a5648a957564a86520121041230,
    color 0x1397865a25a887429034a79596a374295a8549866520131041230,
    color 0x653812981a0297a56433908647478657428954569a20131741230,
    color 0x1268789a2309a23476a359789a43885762a57a646540151041230,
    color 0x13788262a992479a504a3857635a8785a29a52965640131041230,
    color 0x358679a2749829a8607a36548139aa61259427566510134041230,
    color 0x13857a2a272896372690a736459465a57a9694855640131041230,
    color 0x935a1677180758a27934862a954563492676529486201310413a0,
    color 0x250a548968673a9577149a0843a188759a634765a810212624510,
    color 0x18273958a726a956804a7953536a7925a48764286540131041230,
    color 0x034a29157180627989863a418946aa68940347565617223043710,
    color 0x624799a65078895a3283a467154637a8940a35243401112872960,
    color 0xa34867a2510682376948403795794155967816549210232581630,
    color 0x4a652517930423826a9a82659498a381657973a55610184041320,
    color 0x691a32698a43857249a873a6a7386276085845975601124041230,
    color 0x62547a2a75364836503768944981a894572258479810113032560,
    color 0x799538aa86298a5670476953634584a27982784a5610131014230,
    color 0x377525690a8982a43a39764594687427698698a55610131041230,
    color 0x683279750a75793a8a58639483416291467426985610125041230,
    color 0x8917291502683827973658a4a58376a2459274655640131041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2308 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2308] treecertify1042_2308 (by decide +kernel)

private def treecertify1042_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5a8b357679702424389039846787a1960a8524659621134021530, (packedPaletteRows 14 0x2b800b880aa8055082e6017220b9080c211e088f04286405b10118416c04)) [(0xb96127868a8940543b930a6258a8701245a794567a23136012430, (packedPaletteRows 13 0x17c00bc405e10170417810bc024d201684134081910441122084cc20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x31455747280767684286521a95296a845794b6502131303a410, color 0x6399587b82310a6201b7a83ba480762ab9a4948172263037610, color 0x6341785abb5872b62063845b82756218a945698021174041730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb631329257079884ab7a06497b2408a1b37987b65621136041320, (packedPaletteRows 13 0x178809c0135401a840940489101c40aa121505088182b20258808c20)) [(0x34a908287578256237a2b605b7a10639487a587b5641135041320, (packedPaletteRows 13 0x78024a10250226600d220990134480a1203084a6404b10258414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x31a6958564958a4876a7192b20479a56789a656021313032410, exclude, color 0x1248367695893754a524645630695a876847957092131081320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b82369249b63954186a7465375a16b0a6b7170041232152340, color 0x89a6347340b9543a194ab46553a019687a82106201562152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298732ba951730675406a8528a6014869a7b54785634125014320, (packedPaletteRows 14 0x2b10178029a80350826810d12038821c40921203048b8215b202d8816c04)) [(0x1788a59b93304b927276089b4650b93786454b876532121041320, (packedPaletteRows 15 0xe202aa0174807a0454c0164055140a89054442a209510238215320298814c04)), (0x74ab389a5b083b82a6250849256106539ba948655631124041320, (packedPaletteRows 16 0x7e003e201f080f8107c023e0092840d210b9011c409a120308468184409259014c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39870b27252a386b73a40a5378b84178026a546b5641165041230, (packedPaletteRows 10 0x2340135009a4015101a841340889010c210a0849030)) [(0x08a7749b97456b28b43942850762910689b32b675631135021340, (packedPaletteRows 12 0xad005e20229011408a98054882a421520278820c21120905024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x216597495806ba7348326519b776b95838b5456041713032410, color 0x34946857a7a9092701259866818712a428a45a5102363134760, color 0x1a46835a68995286205b84a6ba8ab54634756b9032121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a68584136469a9b627109848b775418ba6b4a913912529075a20, (packedPaletteRows 11 0x610030097802aa403d0116600d202b88124120a060f024)) [(0x7813b5095a569a4760854623a43603718592a8373921142681740, (packedPaletteRows 12 0x7c405d40228117300b8a05c482e22171042881041416090b042)), (0x91b64905a7a30787a70ab421654078639452483b3b21612426910, (packedPaletteRows 10 0x27400b8809c0155102e4411120a82454112a0851030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1583795a83b469278249076546596735a48356a70702121461320, (packedPaletteRows 10 0x7101548089015c502a1213084b8285c12260887042)) [(0x6b8313991837279b5a450768465785b3469596480502121461320, (packedPaletteRows 13 0x15810ba4015082e810f404898054842a2215090a8281c108a0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x359a7675608b97604519a4b329a0b763b7346a6112225035710, exclude, exclude, exclude, color 0x057416683709839458736849217945b035478a3162223054160, exclude, exclude, exclude, exclude, exclude, color 0x1349687978526a29a85674655746389076854a0032121541320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0418563a26307452b9742ba63ab65ba1430b36478921157071520, (packedPaletteRows 13 0x178027a10250226421720298882c40a6120d08498281412260613014)) [(0x851336b69a70263a44062b37745048716baab782b7211820a1830, (packedPaletteRows 13 0x138408c102d4026880b4205a02248426280909048284c12260893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3684872a54092570158244a90896417ab6a4797112363038620, exclude, exclude, exclude, color 0x7a501768092a79596a87296a3186a5b026481b8123332056170, color 0x0b834a57b7495837405825821645803993ba489221137071a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x13587437a92978a3256628a946550a9438798a746402161051320,
    color 0x549716894a0615a2323907463786037195887643a812524037120,
    color 0x1297589a830a84537068a7924656a70489593a545732121061320,
    color 0x268473996709a883965508614745635108749a45a711232021360,
    color 0x63a929a925748083475841964651503869aa76815001232162340,
    color 0x2780936a9607185a756901a8456340a8967837456a11232452310,
    color 0x372a3a6540878769a08692a459219a08657947656521134041320,
    color 0x235637867298401984580a4976465a94671a472175015321a2380,
    color 0x540a37893582066785470658a15186079a246291a921343123450,
    color 0x690558373a2704287406a58986aa8506347347659a11212426310,
    color 0x276a564968978397a15904a645630a9541774531a801232125360,
    color 0x058a5897a347147539672508465793068a4324a96821112042350,
    color 0x538a4298172aa17699827a0546570485936367546402131518320,
    color 0x9537210a265a0874a8940568736890874561a6548613212472130,
    color 0x231a375829a546695324769308983681275742a95601174041230,
    color 0x837641a9a7204752a3840657a63075638496853a3915212026810,
    color 0x249743678a038165a5a30978356a0782546658798612141052430,
    color 0x3a87153a527974896295084a465684a93579348a5602161041320,
    color 0x976a738a2089a8246842067945a0361847a397a65612139041320,
    color 0x450a31393728a86797062a4568a8a756039948765621154041320,
    color 0x59678264782093872874a916465143986503a649a201532154370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2312 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2312] treecertify1042_2312 (by decide +kernel)

private def treecertify1042_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a47182495803967194947b8387b4019726a3b655635215032140, (packedPaletteRows 17 0x15c002c0455402a90154406a1055021a44011041881441122084d030080a5b202d8416c04)) [(0x163b374a9b0791562782a4837849284067ab54569b20131824630, (packedPaletteRows 14 0x710038206a402d082e600b220b9081c4222108501456402b10298406c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x597aa2698843585435b977264a0126473a27646130418032150, color 0x13857b2566474a628a72b67ba8b024a786465a9023131081430, exclude, exclude, exclude, color 0x17924a798809ba425908a4348a73205a89b8556335121031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6b3157b120342783265ba487b6943865b785b675620181041320, (packedPaletteRows 17 0x15c00ac4056102b0113804ac01350826808720298824c21020893024980a4b2025880ec08)) [(0x17b4298836083638a9a42ba42b5ba4359686934a56201b1014320, (packedPaletteRows 14 0x1f80038407a803d201e880f4207a043d0126420d20298480411260614c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb75624732b843567539984714a61b085a4615436a310212062570, (packedPaletteRows 15 0x5e80230817820bc013d2022880f40899081c240e109305088240411220853014)) [(0x734a84b2ba06859158a509761567361897ab8694a402112762850, (packedPaletteRows 11 0x3e2027040f8023a8015200e840922049080450161217042)), (0x719329b4270ab631a5487659ab613ba576365a745640212032410, (packedPaletteRows 13 0x13a007c103e020e8411210690144242e10910500822440c2e0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37982944260548673511a79ba67b9a75346843565610212032410, (packedPaletteRows 9 0x17804ba023488264055108b8825c212a0901044)) [(0x869b19242704367584bb3651a5923b45897395ab5610216032410, (packedPaletteRows 12 0x8d0046201f04118024a4035081e441321078905c242a0901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x76a398a130881b97587964650b9a375236b9aa9220161712380, exclude, exclude, exclude, exclude, color 0x256798747a68b93a78456ab90ab968133148b69130212032170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189b236b466541a59345ab485a90675384953a4b7a20121083620, (packedPaletteRows 10 0x274003880ba401c84264045108b84204111a0855024)) [(0x273689bb86058694a4937b57b131437a96869a34a3102120426b0, (packedPaletteRows 10 0xb100f4805a0444c00e441112058844440820883014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a73549b4408a2b5a83593a7058639474ab3631170121675420, exclude, exclude, exclude, exclude, color 0x269a3838a059673194578417934768a383a545a160212042690, exclude, color 0x7692b74576458394631836950295386731b89a8140521017240, exclude, color 0x6a79845480575814293b9416059637485284a9a210712672510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64579868a70379a3238961a2349289a374515478b310221015760, (packedPaletteRows 8 0x6c4036081b010948059804c40aa0901044)) [(0x6ba49434565732586857397832929083674179a80310221714650, (packedPaletteRows 12 0x6d003600a6a017480ba105d022e8095220a9082c5022120b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2764935948a725a972831a890385a7949876446150312023510, exclude, color 0x3651869174779345875a6a75460643a529a9854220131021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b856395069592738148752b4733702984679a14a810221641950, (packedPaletteRows 11 0x1e012ea017440ba105d011e404d120688434408e1087014)) [(0x4757136b83646a238a875b92b7a0652ab73254973b80121051680, (packedPaletteRows 8 0x4c10260213009340859105484220901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x178986a4b3b6494285a67ab803456a8b98b3656220131041320, exclude, exclude, exclude, color 0x15a8a0b657435a3b57665478837462ba4976397220141031250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2517a64958a8979353876a64a930378a569876a44610212032510,
    color 0x1388467a2995732584276a657940a4367959765a5620131041320,
    color 0xa2753465360815629478796a91a847682a9144974910323013250,
    color 0x162a389875034575382a96249a7a97638459837a5640121041320,
    color 0x7685476a41035923a3781421a845a4278969645a8910223036510,
    color 0x1379598206437a8464872952687a4973856837a96520151041320,
    color 0x86472456280576743a1537869a583375984318a4a910212032160,
    color 0x167883597524096283754671a130576384939a46a340212925810,
    color 0x675009429a7243a624a309835a995064a3734756a811212375610,
    color 0x9453a076a505872a1401a926a9405763948714833812621946520,
    color 0x72a59684034a417322761859876689457a33a9188610521035420,
    color 0x269737390587647583469a4a5635849a617a16548910212042130,
    color 0x04a86132a395a23754885639736984687901a6545210212946130,
    color 0x155628762a43797843538706843a663859497468a901212042510,
    color 0x725628a6390563a439797a8656437a489154a3978910112052360,
    color 0x793826462aa58746345867875a30619745a547199a10212052180,
    color 0x83a845379a07671522754994286057639483a4955610621918a20,
    color 0xa66952453701831a971694954a6029648752457a4a10323735210,
    color 0x381a8617059389236a75642749a90673458736585642121041320,
    color 0x3725982405864935194678687437408596356834a310212672510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2320 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2320] treecertify1042_2320 (by decide +kernel)

private def treecertify1042_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09646a9b3728308b7a78365414589354297a057a7921116056280, (packedPaletteRows 11 0x5e202b02054408a1024c02a420d102a8485c210e0490c40)) [(0x273a89597b0564ba7509b6a8485673a108b671736461212032150, (packedPaletteRows 14 0xb10115004a0444c02e441114088812c2426108b03038121c052d9006c08))] [color 0x07a49734628509846738945824b7157920b3656351216023140, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0752a38344597758964053aa4286847062698193211190627a0, exclude, exclude, exclude, color 0x08b42341546a7676a023b53ba727a8b03485a39621181072860, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x328b86aa9505794a99086b164727095682a574ba6421313023510 (packedPaletteRows 14 0xf100340889802c80a221111027842240c12048f014b6405b10218116c04) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, color 0x47299685478a6b17698381526038b592298b456031517023410, exclude, color 0x0384795768540515876961b27298364064839a9231215023410, exclude, color 0x8393584980b4659ba0394167420ab568b549864221613023510, exclude, color 0x645087a537205636b95b359a97631b4a1a3468b201742123450, color 0x0386749788a26a10679a91323a2940787498656421a16023410, color 0x47a0b4583a535b176047a18b509247a8b85a49b221313032510, color 0x037294a67903851975aa217829586470859a356481213032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0823957649394047b7894265b7625165730a56b85621318032140, (packedPaletteRows 14 0x2f01158028a80452022841740849101480a6211310498813c240e0915042)) [(0x2794ba5a84096848b30847b58b56a60b59a156735631212032140, (packedPaletteRows 13 0x5880ba803d101e840f40899801c8426405710268421c0c1a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x483249296577b6b046793682b417a69297b2356031515032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0578b36a4b27606a985a27b349a168a34b093b753921115058620, (packedPaletteRows 7 0x562016840f22088882442221213042)) [(0x053874293825796344690a32a84179340a8847a6b921116068720, (packedPaletteRows 6 0x16a00b4805a102d010e4055048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0798b6b397668285472034391630489a54b9339221115085620, exclude, color 0x0487b593726505a47a24883a1584a3b0b4a98a9321117087520, exclude, color 0x0587a368739794359420663416407a389475649221115085720, exclude, exclude, color 0x0b74a81358387a2657a0b35b75b08a63546b7a9621121065820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71290354578b96bab683026289ab02465a9384a95641513023410, (packedPaletteRows 15 0x3e801f020f8087c021e00a68403408ba0254840a404d108a8485c211a0911044)) [(0xa4b30587588697550946723869527139068162746421314023150, (packedPaletteRows 13 0x15a00ac4056042b0115804ac012520128417300b9105c842e4051042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a642694359075ab7546a35ab78167852908b2579821113036240, (packedPaletteRows 13 0x7840aa801d102a808f220b9083480ae2217090b8281c10ae0617014)) [(0x982564b438905340ba95467452b10786592b395aa621113032840, (packedPaletteRows 10 0x1f010d5008a1034c00a404d140688434408e0a0f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07b49626387958a7985038b5357089468935456141212032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x41295676873934a203a98779a458a351796a76215601542032140,
    color 0x01987a59a3642847635a48028746aa28069573975621613023140,
    color 0x01a3759954489658a906a4a62373268a097875426421314023510,
    color 0x16247458790a5983098476a536849a06275987265623131014230,
    color 0x12465a3809a756997405834a9838076954a785946532121041230,
    color 0x7a82265564053a48a30678459854690286aa34896411213032150,
    color 0x05877625974398345a294608896268045979a4576411313032510,
    color 0x485236463407a5680729651a5729670584175894a921313083420,
    color 0x0238975645902671563729a3187873496507a9655641812023410,
    color 0x0a96495538467531287604641895380476989425a721312032510,
    color 0x093a728695744a5834056976328128a4067a78936451219032150,
    color 0x49857595a817a03670862795962a86078254aa46a321141062490,
    color 0x187a39543757a6942258094a896a228a967a29786401313023150,
    color 0x23045414a78706357a538926a7969801347768a49012152631450,
    color 0x184a8577392549a6536a749734856a34078398a66401212023510,
    color 0x84a7492287209563097a587538902a59874695a75613131014230,
    color 0x879569a40614768401758353a19385067a9a97832412224035610,
    color 0x138453570726986a970682629a52a674953782945641518023410,
    color 0x280a3378697496a75964088295a1038652aa36785641217023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2336 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2336] treecertify1042_2336 (by decide +kernel)

private def treecertify1042_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x723837496554149680976b8365897a8624b75456ba20131012430, (packedPaletteRows 13 0xf8801c1015200a811540438845441261095044a81204052d8406c08)) [(0x9ab5364b52172136804b7a297349a6a0249754568720131914630, (packedPaletteRows 12 0x9c4036012aa015420591004840e220d08456405b08218110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x14986ba93786a2a39685b8a59b02b15a9425656340126041230, exclude, exclude, exclude, color 0x8b5b4729a6524904658913698aa38642b77a64a120331017250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x195b678792288362aa257b42a5b08436579379b45640131041320, (packedPaletteRows 17 0x38809a804d10268413408698034441a210d102a8485414220601014b6401b08298116c04)) [(0x1b36345a7592296a7729a542a6708794536857a65640131014320, (packedPaletteRows 19 0x5f002b1003820ba805d20268817420ba045d010a441120238815421260911042080a4b08298110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1679037384ba7268069b35a4b86425b6087295475635121014230, (packedPaletteRows 9 0x15808890854420a2051050b82124051d900ec08)) [(0x142a0b83866378980b3a9594a6bb7529a64295475635121014230, (packedPaletteRows 16 0xbc0225201e8413408a98054809e2401104b84234141a084f030b812440529810ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1382a935279a6b09b34a894b63a8b2966ba4856420161014230, exclude, exclude, color 0x12827a7a59a667b4982a948704b3697a487ba56330121014320, exclude, color 0x179378b86a9804a65926247549a563783a69456250121041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x134368287ab629765087945375938975286a25475640191014230, (packedPaletteRows 13 0x3820ac011d200e8805420a90134421a2057050b8245c112a0841014)) [(0x136345b87aab298a70879453b578372b85a924a75640121014230, (packedPaletteRows 13 0x3820bc041d400e9005420698034881a420d20248845412260841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x07867289bb916493926074b4564920783a487a7231131042360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039b67a2795814583a840579456734980a28a724b921131042350, (packedPaletteRows 10 0x1aa00d300990134481a220d104688154242a0a0f024)) [(0x0367874a8b5815a8b2b504764569346702874b32b921131024350, (packedPaletteRows 15 0x36802b100b4403a104d010a420d20288844c4122205509098424c11260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x966825249585490273648b6141578a69a74b678130132012530, exclude, exclude, exclude, exclude, color 0x87215a1a767482365748a546046382594a68595230131061270, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b659847b51a5860895473a743924078396497268620121314250, (packedPaletteRows 10 0xf10158083c014d401e9017440ba045d01024215108)) [(0xa4967b585a2664a0986473b78941408937558b4a3b10212728160, (packedPaletteRows 11 0x56802b0215808ac024c8802421320218823c40ae090b042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4858a466b6957320371456763ba325874a91a4532710221031860, (packedPaletteRows 15 0x26081301155008a2045082a6013220989054441e211705078245c112e0841014)) [(0x1856738ba94873b037284967a4824b9375a9245339501210a1580, (packedPaletteRows 11 0x25081a8105404990134421e2057090682454108a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x594246a3778a31675a96a391076a98234375689110225035410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x103537a4967298a6256497838756aa24859704566a20131815230,
    color 0x135902574a96a2768876052a8958046573a673485643121014320,
    share 0x17a442a894a328b28b6a579b5860365b8a46583b5630121014320 (packedPaletteRows 7 0x3f002f010f5007a403d101e810f404),
    color 0x169a3a287485267089672447596347a68959358a5620131041320,
    color 0x123807976a95a786589764035a648089725245a66543121014230,
    color 0x3a75031a67582894740a9875456874a9031918646912232041350,
    color 0xa008783537846524510697673a5925680a3347562911224643810,
    color 0x187339a9a487a266485793a97850264579a4597a5620161014230,
    color 0x8503298670623475a107989746840738a9634756a911225645310,
    color 0x12279a954886a5208a76935346774682a959a6526530131041230,
    color 0x76543179852962815039861447396a54618976458910232027530,
    color 0x23a785648917316599483507654788a75267a2465602131014230,
    color 0x745312781598a5369094876264567039485368574820121961320,
    color 0x3856457a76971a23682934234a864905a87854967901121085620,
    color 0x9a35258523676730761894a419379846a53439658610212072510,
    color 0x74a92368869257a3a4957663a5405276a48475825610131041230,
    color 0x9234567a16813a2086a5292589779583a64a39655640181014320,
    color 0x58267a68976743803691453954642a37598754188410221051760]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2368 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2368] treecertify1042_2368 (by decide +kernel)

private def treecertify1042_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2b7156a6953084a43b74860b958b496028b639855613215032140, (packedPaletteRows 12 0x2c4056080b0117500aa10248406240310248481c122a0615024)) [(0x1ab4097245986579863075694a854a162a01b3ba5632139012340, (packedPaletteRows 10 0xa900f42049805c881224111082848342126084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8025ba5276140735b84716b8a645b34715379ab104232812360, exclude, color 0x7a03674930415a82346a8176879a85296098756212553013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b0150481430a748672296a583795a43b69505649a23121531420, (packedPaletteRows 7 0x3610229017440ba1044210e0915024)) [(0x768284343704a9a1895ba605129b7309a6b47175562b321013420, (packedPaletteRows 8 0x7c1035401a880d420a91044842e1217030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x05b737a75802a469a69351bb69923ab47045669113225043710, color 0x8923b839407a4a42b5406a81979b20a98bb6556151323013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95a274b748053962a1096b873671282605793456b813214034510, (packedPaletteRows 6 0x27101380869105484222091024)) [(0x0b514973a82853a96978ab057548986a097344566913212024310, (packedPaletteRows 10 0xb08175003a405d101e8117404a9100c44062111024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06a95477680a723504918273898205b36746598113224a34610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a940828596b183650783459b96717149a0262695624135014230 (packedPaletteRows 10 0xf0115500aa1055021e808322048843c211e088f024) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x09472985618648759026b7213b2846b091ba956331545012430, exclude, color 0x047538798653b9739054889637a182904626556124165041230, exclude, exclude, exclude, color 0x3676a59488574304728619a845583047a919aa7212531012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x195ba867407332b4706759816ba2927308ba484aa853221015360 (packedPaletteRows 10 0x708135004a204d081a8113404b9805c442e2049048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, color 0x2903674507468325986a474598378152908a6a6115236021340, color 0x94378567b0453a03b2a9658b91a150b694265ba124132912730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a097563784283ba638b904194568076b591b895621523031240, (packedPaletteRows 9 0x98801a04348406210f09088421c109a0605024)) [(0x06b9a84a3794a83454360189794151586902a2865621523031240, (packedPaletteRows 11 0x56081a900d4206a040d01266017220b9083c42262047042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x951621a0a679423470968a627b086975a2759ba432131041530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32a517918690548436a60589a746209837a527866542131021340,
    color 0x0533798a9482a086296a47537a861412a69702566514135014230,
    color 0x32643a58817919a32978a305784535a0792644656002161514230,
    color 0x187a79596704363a54840925a753a4890a7138156522616032140,
    color 0x809267a62a43907a36857014895460153874a395a914212852360,
    color 0x4938167568273026970954636a73903549a789a4a518212028160,
    color 0xa869130196478625a30728547358245a628795462702131451630,
    color 0x6a4037849284254a98051a76a7965583a60793567911232021340,
    color 0x29886175703a9a24535a094764a180172a936a755643125031240,
    color 0x3584296674712a187239370a85a96838725a42565604191014230,
    color 0x5763215459a0482634a0a79861a757860a3948499413212067310,
    color 0x3541865a19842073a69978a426439690a47825469a02131821530,
    color 0x3895078832259465a6749503a456706a2734873a4912161018250,
    color 0x2551a98a148784a7338467927364a6970825a4569702131021530,
    color 0x2758947665a0a318606a549798532308157924a17a12334024160,
    color 0x496a3a37305682397785069a976540a29576428a5614121041230,
    color 0x60497956a8454973887a240523a69308127a97a65612315032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2562 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2562] treecertify1042_2562 (by decide +kernel)

private def treecertify1042_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01b298a42667a43a79b86701a14797051699863b5634232012340, (packedPaletteRows 5 0x1109088283412220611014)) [(0x03b1826a292973458279078a615947a10958795a5643158041230, (packedPaletteRows 11 0x56200e90074203a040cc0124417202682414110a0849030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3a0279683ba271847391581a591870ab9a7b556494823013240, exclude, color 0x1a797566075389610289729863809b46947a856423515032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a7154934728b069257b89a19b5873a594042a375613512023410 (packedPaletteRows 13 0x154806a1045011a440920268905c242210850504821340c1a0497014) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x85379a34780a96311986564a3406297a7b98306210218452310, exclude, exclude, color 0x39098b6890a24a5772a89a671a75468087a4156421323013420, exclude, color 0x087a72638761a345a150692a2580a4b76478556413216032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x276168b3490549934a37b5b837a576083b9437568910212527610, (packedPaletteRows 12 0x2c205e0202881740869102480862203108a8482c212a0615014)) [(0x58b1796a4b023829b9a71368734765039ab437563910252427510, (packedPaletteRows 10 0x2b10114800a203502228083300b9010c42122053090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x61737532489948b581659b173864b059437658a010262523410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x173806763a9a29865b2807a54980854b73647a365624151014320, (packedPaletteRows 12 0x1c1056021e900f408898014882e221110298284c11260857030)) [(0x168403bb373929a7502a78a547878ba40359738b5624151014320, (packedPaletteRows 13 0x178801c1056021aa00d4806a1035021a808522099012440ae1215048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a1b034068529687b239452a439458a736635a47570121461820, (packedPaletteRows 13 0x39008c01150826809522069014c412e1213084b82804112e0617014)) [(0x57912a66b480a761887a3b28341360b8a24437560910225435610, (packedPaletteRows 12 0xbc2056081e880f4087a024cc026441320218885c122e0847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a87897a37543961a0242756398065a71356456214921041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4539468906752b47316498876a3a30b589779b84b210221871560, (packedPaletteRows 14 0x1301098045a10550126600720208a01448262103090a84254110a0495014)) [(0x08ba465b4935349a7107a893ab77849a0b32798b5612515032410, (packedPaletteRows 10 0x1a90114408a043d010e440510268483421120843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8624098a781a353572650a71a2809436718356a95694125014320,
    color 0x1728a2a5904543976097a289627673098a5a59735634161041320,
    color 0x738108295a02796827a256a9a1568a37650396755644139041320,
    color 0x932309687a0a58528714a57684674659238a6879651123a024310,
    color 0x03828646579a5169770938429a8a7498025347565911223034610,
    color 0x8913045756a9617829a475478650457a136a34865622139014320,
    color 0xa747206998412369865804549a306594a73357468011228a35710,
    color 0x34a0161808a7479537954a89752153a79809a7855622134041320,
    color 0x0648375a49294032a71697a5573a19a5617486457510232126430,
    color 0x2390786a8640523297569578897164a9860758395614135041320,
    color 0x37482077829486594812947a645a5931078639a10610532152340,
    color 0x0346275258a9605733894684a91569a78419a6157810232142530,
    color 0x73390686242328965a28974987607549836859a756141a1014320,
    color 0x0785469539a0a325148657954717a824691264a76810323134250,
    color 0x378862959240782a50a876a592640637895637955614131041320,
    color 0x901657944058347a9a756215a2387341a50684a75623126031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2576 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2576]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2576] treecertify1042_2576 (by decide +kernel)

private def treecertify1042_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x7b8029a93538a523740b8a95a98311b8097659475641125014230 (packedPaletteRows 13 0xf8807c045d202e8805420ba0424841a404d10248481c141a0845024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x722a6393869a8590734564937116a098b594756841125014230, exclude, exclude, exclude, exclude, color 0x3784a7b047624b608349545a711058678a625b6521123013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x368983b2971580a57509467845607a684327b629b624131012350, (packedPaletteRows 11 0xe100f00535006a102c841e405312098844c41161215030)) [(0x34b04a89857082a392a954681658963a15065a795621134014320, (packedPaletteRows 12 0x7c201e00a6900f440b98014841a404509078283c121e0885030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x861378579a05696b0495321ba76048573579b79212813b23610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7394b95a9b0387620ba45915627ba807136643785621164014320, (packedPaletteRows 10 0x1f02095003a40148426405112028485c110a0617024)) [(0x08b6498a86729a737a5908157362950716b427b85631154014230, (packedPaletteRows 11 0x562022810540469801c841a220d102384814210e0605024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x45028a6859737629b85197658395716035746a7201134614320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b4572a2760986683954774b3116489320534a98921185015270, (packedPaletteRows 8 0x3a105cc01a4217202489034242a1085042)) [(0x0a87564b264095a487395b549b1173289406329a3921136017250, (packedPaletteRows 9 0xf500aa04550122601120278843c40921217084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0a458b880ba3273a4b81492a7649a1509357439521198017520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1879a6970298b2727b086448a2b3046ba89a49575635131041320, (packedPaletteRows 10 0x710158026a405d080a421312098841424120907024)) [(0x1b70b65439a8a564093b688495b2869a0b5976455623121014230, (packedPaletteRows 10 0x708074408a043cc01242151203824540c0a0489014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x25073b7a048425746395815b497b41909642768891123013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x16a0929497388750487529a8521758a3016437655632164014320,
    color 0x0559286a3476a0895647358a286a4a48920374154911223073160,
    color 0x7553096637964a832027843984114a79065a94574a21123015620,
    color 0x685137087540a590962384926a7a4089157357467a21123463520,
    color 0x0a68375a569193a38749027459816908a75524674721132025630,
    color 0x055123684a697956978a0496a48834091a5374a5a421132072360,
    color 0x055278a649806a99864357769511728964023467a431123013250,
    color 0xa74296576580376180473915358a9529046a86459813221014630,
    share 0x64827a673b1a98a833974806983b6596b7a429575601154014230 (packedPaletteRows 0 0x0),
    color 0x8942379a84702635894502a6a58053a71986a8495612136014320,
    color 0x8276a9424a1832a57856724978a3560798497a365603151014320,
    color 0x84628737935939aa39467517a689520a178427565601124014230,
    color 0x25a6073a81391850864973749a6496280759748a5632151014230,
    color 0xa5927568126863974259a828469839470a6378a44901135015320,
    color 0xa802495a7193165086935a3786a295a6084625785643121014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2592 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2592] treecertify1042_2592 (by decide +kernel)

private def treecertify1042_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x09873a762856657923950874b3a941820a6426a95641137041230 (packedPaletteRows 13 0x15880bc044d200a881740889102480ae210f102a8480c212e0907030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x245bba86b3935a09641a89648182406b34765a8151223034510, exclude, exclude, color 0x8a42a093713498307a8469586a7098a56731556214912032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a2ab560798983566049852756145093a74963a5621128041320, (packedPaletteRows 9 0x7880ba404c882a420f108b8480c2112084d014)) [(0x8b3649a5158371a5806278a4456ab726035238975720141612340, (packedPaletteRows 12 0x9c4046012ea013480ba205d081e440d120a8823440a61213084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6b1351724673742aa57260b46539a8547a4598b020131541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29b8767b06a45ab159a48778519a4893760437653910212452610, (packedPaletteRows 11 0x16202b008d4800a202c882e421720288904440aa108b024)) [(0x2a693b87078432716a85945461a759b4260437568910218425710, (packedPaletteRows 14 0x2f1005808aa80552002880b408aa021c8826241310898815c240e0607024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6713a1290378a60ab974583ba640a752b6246575652131041230, (packedPaletteRows 11 0x5e202301178026a40250122211104898224c108e0609024)) [(0x3a91871609682b32087549b4952473098568976b5652131041320, (packedPaletteRows 11 0x5e020f00555007a4055082a810940469105c420a1209024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x359871a480463822043a697a459086941a565ba2b921132065830 (packedPaletteRows 6 0xf01154406901244822204f048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, color 0x1879a2ba0346a8084a93b9a36702b596695b456423161041230, color 0x4635a279098247109b286596036894577981356812451041320, color 0x4975b31607490a385466943b20764a59ab64956132271012730, exclude, color 0x07a2469694874760b839378b18ab60298b96756321134041230, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x18879a9204a563598307a68495317a01279274695642136041230,
    color 0x6384737402832159a5a718964569806a574a53877910212624310,
    color 0x035a59a84870648790361a6742982097654347652511223943810,
    color 0x7a812a1880294a550463974657a0279648a947866533121041230,
    color 0x2994660853a37587a6081957829803a9725347566511224074310,
    color 0x743a2903a84839a89603479a8361079826a658795621174041230,
    color 0x34526925a579498730348761769186807a1596548710232142530,
    color 0x69815a122837748523a49706974657a8495427895603161041230,
    color 0x27303a369086845797965842a82689173a04587a5612154041320,
    color 0xa77138152a80432574526a984673469a58765a845602131041320,
    color 0x04576627468157339a8574a532928951a60876a59a10234142630,
    color 0x2393889a70a29677086453486a90749268a6a7285614131014230,
    color 0x26307440515289aa4796838392769385a4097a637a15121036520,
    color 0x912a1589602734808576393576470a98564628575643121041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2816 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 2816] treecertify1042_2816 (by decide +kernel)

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
    color 0x08a1386347569a97a24724960595820576aa85726541313023140,
    color 0x8347a0897650423a106742984576369a87512657a921312536140,
    color 0xa764865657078943a318049624596028475574139213221035760,
    color 0x8621a306057857846938274a41a92a78915347567920113543620,
    color 0x365089482a96825390875a36a63785a6019714354917212027180,
    color 0x54879606a43678a793203718959483a2a71846458210225154630,
    color 0x3a62370425084194856894576a645596a71658a97a10232182340,
    color 0xa38219742669341584aa57899716a805763739855604212032410,
    color 0x43862759387430573059a2845a29128596187215a910664142730,
    color 0x3977258638a0289538034a97a97650978a5456a75614121014230,
    color 0x35605246947842896730a46168971295a7889713a710523135240,
    color 0x9472928a026a73856806354939578a09527652875614131041230,
    color 0x32059a7808a37594a49a735893764819720627895614125041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3076 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3076] treecertify1042_3076 (by decide +kernel)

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
    color 0x054a843437825072621695a8719392764509a7566516318023410,
    color 0x317742029681569439a86152456603954a7a568982014325a7310,
    color 0x709510a43649638422867509865905468714a587a512323731420,
    color 0x0492a2475780319569a3856787a785963a0a36596516212032410,
    color 0xa03296835964807619a80a54125794a0367596459812321513620,
    color 0x2853a164379057628a408496a5782605892a92565614313023140,
    color 0x6981a4343724a0a7256675817563958674a824955601312023410,
    color 0x938605a534a6326432594a0887907816493746984912115085620,
    color 0x57493868647038954092754645660329578279a8a512131012340,
    color 0x846509a63a48245767832509a7607a14536935476912129031420,
    color 0x85897296743a41736136480561937a54689a64859a05212032710,
    color 0x36a097481852217535724908456934857a686a79a902131614320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3080 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3080] treecertify1042_3080 (by decide +kernel)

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
    color 0x3692a8045776843017564a5649390543a78a45797812321a15260,
    color 0x0246a5151370a9378a91469248647629580567498931283072510,
    color 0x2a67458a703985a64019531958a9543687a437563a01212824710,
    color 0x0456390376794858a80729162a5769481a075645a612323153420,
    color 0x82572345871740689963a18534a1558327443756a901296063710,
    color 0x70560a193589053742a3984668a4897135054832a712162421560,
    color 0x79582a028947895638156a1465aa6573089637453901212462710,
    color 0x8437a3596a592a657904833594aa4017396196876801212724150,
    share 0x5b528906a0463748b47356938ab67a3b950746b30612121351280 (packedPaletteRows 0 0x0),
    color 0x28597a73536a74312a840946a17348569a7983426901512028310,
    color 0x989a6638263047557029837453a0871a9643a847a012152471650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3104 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3104] treecertify1042_3104 (by decide +kernel)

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
    color 0x28710a5179938a64598a02a892609638a476a4735634121041320,
    color 0x8656873505a973230791864287627609354514379a14221041580,
    color 0x76836805a9a9243750347851495a1856147a95469710232128630,
    color 0x475235494610a17293796a856a3879a756489a765602131014230,
    color 0x59a85304782762751047956864578469a31364a1a910232124350,
    color 0x35724961946098a3583751457a88367a42976413a201221087650,
    color 0x2894265654a77633a4021573a950651984754a8697109321a2630,
    color 0x9453976628a239583704a16a84507415986748a15810232127930,
    color 0x637427831391a8589a746343568a4786025254a75602151014230,
    color 0x7906365912812952958407a2476085437a6376a956431a1014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3136 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3136] treecertify1042_3136 (by decide +kernel)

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
    color 0x134a95059769a589074a6242653a6709845876347328121061820,
    color 0x6a570198489236478278510a537a60483a7566459a12331061420,
    color 0x6a1345918a70293469672548584138749a3473a27302162081a60,
    color 0x898706150592637282739a4554346351a90345a7a912167031620,
    color 0x86714354789a2a73889a35a956452a03697934253506121071280,
    color 0x9386042a265135805a73825379a478360a9746a38912191057620,
    color 0xa24815a77347632956038a689721639a487537463902115065420,
    color 0x54a89623677536a8673a423946814753089a73299802152041560,
    color 0x50765480747639a94823a568413a983154035a922312162081760]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3200 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3200] treecertify1042_3200 (by decide +kernel)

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
    color 0x304255a6487995473738a9016957187914a65645a610232182430,
    color 0x94119687256a875a3738054639867471829a46595602135041230,
    color 0x958744680729a3476690871265435a19684249388a10532125370,
    color 0xa38148160586674920a493542834639a785736549a20121731620,
    color 0xa39456a28631763730285454897076839512586a9810942172640,
    color 0xa8564987482637a52374093952707853946749364310121615820,
    color 0x56827635894395a86a15079a784072641897294aa910323136250,
    color 0x419a15307a849a20a869276587979a03564975845623161041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3328 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 3328] treecertify1042_3328 (by decide +kernel)

private def treecertify1042_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x49952a38a25836056137340579a6879470814a96645071212a62130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6146 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6146] treecertify1042_6146 (by decide +kernel)

private def treecertify1042_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x58792a7486312a3a123843807953749665289a94a67650151014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6148 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6148] treecertify1042_6148 (by decide +kernel)

private def treecertify1042_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64062839729470a53871908541a5463a70189685a79a91232162340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6152 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6152] treecertify1042_6152 (by decide +kernel)

private def treecertify1042_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1675839641398406783281965a2745245a8397394575a0221071360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6160 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6160] treecertify1042_6160 (by decide +kernel)

private def treecertify1042_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0745829028564a54737381906391a7a0867354563789a1212642510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6176 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6176] treecertify1042_6176 (by decide +kernel)

private def treecertify1042_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x937802a4892672a593a725408654924086a57934589561131014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6208 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6208] treecertify1042_6208 (by decide +kernel)

private def treecertify1042_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62599417483503576a70426984a9860786542128a57a61323031590 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6272 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6272] treecertify1042_6272 (by decide +kernel)

private def treecertify1042_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3748892a602a579523a370964564789026748584527651131041230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6400 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6400] treecertify1042_6400 (by decide +kernel)

private def treecertify1042_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94387a47a6250a537203859768964170296a142a468561135014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6656 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 6656] treecertify1042_6656 (by decide +kernel)

private def treecertify1042_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x38a2952a6058687a434068375964736430791a59a14731212042180 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_7168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1042, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1042, 7168] treecertify1042_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042 : Classical.choose (branch_form_goal 0 4 [524, 704, 1042]) := by
  apply from_cover_form_goal 0 3 [524, 704, 1042] [1312, 1344, 2068, 2084, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [10, 26, 26, 14, 30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1042] [1312, 1344, 2068, 2084, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 1312])).mp certify1042_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 1344])).mp certify1042_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2068])).mp certify1042_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2084])).mp certify1042_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2096])).mp certify1042_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2114])).mp certify1042_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2116])).mp certify1042_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2120])).mp certify1042_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2128])).mp certify1042_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2180])).mp certify1042_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2192])).mp certify1042_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2306])).mp certify1042_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2308])).mp certify1042_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2312])).mp certify1042_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2320])).mp certify1042_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2336])).mp certify1042_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2368])).mp certify1042_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2562])).mp certify1042_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2576])).mp certify1042_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2592])).mp certify1042_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 2816])).mp certify1042_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3076])).mp certify1042_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3080])).mp certify1042_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3104])).mp certify1042_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3136])).mp certify1042_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3200])).mp certify1042_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 3328])).mp certify1042_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6146])).mp certify1042_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6148])).mp certify1042_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6152])).mp certify1042_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6160])).mp certify1042_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6176])).mp certify1042_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6208])).mp certify1042_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6272])).mp certify1042_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6400])).mp certify1042_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 6656])).mp certify1042_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1042, 7168])).mp certify1042_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1042])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 1042])).mp certify1042 ht
