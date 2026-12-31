import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2562_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x037a7439a6889160443915465a76829525983760723561251012340, (packedPaletteRows 10 0x230809820aa8054c01e500f208a89054422a2085084)) [(0x04683729a28a734657489a396053975815a04968641562152012430, (packedPaletteRows 7 0x464027101544069040c812a0903024)), (0xa47312a853959708a6395749738283619580261a654071024142530, (packedPaletteRows 6 0x23100d8204a1034881e410f204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4793a18154a639208273566735a5a397645718824a9a60812024130, (packedPaletteRows 7 0x2d021e8053280991034301a090d042)) [(0x4391a87671576a203234896349a57a48645817a9647890512025130, (packedPaletteRows 5 0x54203a044ca0264103120)), (0x4961a37534926a807381293869a8754364581778642a90512025130, (packedPaletteRows 6 0x1304054409a044d009a440d208))] [exclude, exclude, exclude, reject 3, reject 3, exclude, exclude, exclude, exclude, color 0x3970688539874a47a53a9731a835957246921a585610241012430, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7845679a935081a32396893264a3a74968045724a65641012217830, (packedPaletteRows 7 0x2e401f100b5008a40450082480b108)) [(0x5a32630987a6a9742349745831a8149386540776a52041012218630, (packedPaletteRows 5 0xb880aa0444821a1813090)), (0x068297a94274a89535a4372061831567964805a5869561312012430, (packedPaletteRows 4 0x4a201c820a2049042))] [exclude, reject 8, exclude, exclude, exclude, exclude, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0243297a589683a5737845a20916848a20315975698561417012340, (packedPaletteRows 9 0x158806a2015020a804730049401c409a180d044)) [(0x02487369867715a43385995a0a18263910287667a98561425012340, (packedPaletteRows 6 0x271015408494024820e408f048)), (0x8942058a36507163953a4798a6a974783a259037685561421012340, (packedPaletteRows 6 0x2b10055009a0124a00a210f084))] [reject 32, exclude, exclude, exclude, exclude, exclude, reject 48, exclude, exclude, exclude, exclude, color 0x93047648590156784a8937695288673a4507a8955621231013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0624875a538783949317a3106a57a63584a27069567561241012430, (packedPaletteRows 7 0x562027041342029404c880a4109120)) [(0x04729a5983a396476a138317609a793586204a7556a561241012430, (packedPaletteRows 5 0x94208a0244810a2113084)), (0x0824375953885694a79363786017a92364a027896a5561241012430, (packedPaletteRows 4 0x9c405608228109120))] [exclude, exclude, reject 32, exclude, exclude, exclude, exclude, exclude, color 0x96037928370964547518568a782a384529760a695631241012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348209397824615318764746a89659a7a78635a3791560251012340, (packedPaletteRows 7 0x4e201290034204a0444820a2105102)) [(0x02a476393148390585721368729785a69758606597a561412024130, (packedPaletteRows 6 0x271005402a9404488122109102)), (0x7931074a386825a7651232a5938837695984a64a967560412024130, (packedPaletteRows 4 0xac403e081a8411208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8276a72943806345438950487a65693a106875a9372561152012340, (packedPaletteRows 6 0x2710054804a103440a61213084)) [(0x729693086a489a5351728a57129564368170a448a760a1032126390, (packedPaletteRows 4 0x5c101500a65011090)), (0x986706224387534943a980497a547a3915a678a7382561152012340, (packedPaletteRows 4 0x2a4034a01a440d210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0417325289375604a56748a796398a97a658108a912563142012430, (packedPaletteRows 7 0x560812809140229400c821e210f102)) [(0x768204394a283165438699735357a919456a78a2846560152012430, (packedPaletteRows 4 0x7c403502225011208)), (0x04173a2285958704673a956a8a63899784615089562563142012430, (packedPaletteRows 6 0xa900942019100c821e210f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareMany (0x364208972a8964a5176725908953a7078165938a736561412032140, (packedPaletteRows 5 0x78206a042488124105102)) [(0x09245738494256876a1a405827589a3178a05668a97561312023140, (packedPaletteRows 4 0x9a104d01122409108)), (0x36820464a979584817a02974373456a731506892736561512032140, (packedPaletteRows 2 0x224115204))] [exclude, reject 3, exclude, exclude, exclude, exclude, exclude, color 0x036a71896924847a9503688679a7483a0699847a5621132023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x03a8548396762595273230786478937156408968795561412024130, (packedPaletteRows 6 0x270415280991054842a4115204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x043758683724650aa5294826497984a77953607a185561132021340 (packedPaletteRows 2 0x2b0413408),
    share 0x5329404a589023177485a0976836546048952a896a5a81123736210 (packedPaletteRows 2 0x1f0407402),
    share 0x893017658a07362923796a385a635475492a804a859561421041230 (packedPaletteRows 2 0xa8413408),
    share 0x457a80983509631a3268947252a698a983654037546601127427310 (packedPaletteRows 3 0x262002880b408),
    share 0x06245937a85309184a34185a7985a4a927685087619567231012340 (packedPaletteRows 2 0x6840d408),
    reject 3,
    reject 3,
    share 0x0818a9a4714753092346594758a78a4669238a70621563251021340 (packedPaletteRows 1 0x15880),
    share 0x076392852437684a48a37250791976a1a53068a3856561412012340 (packedPaletteRows 0 0x0),
    share 0x0167a29a27784a934958323850795687604519a9416563152012430 (packedPaletteRows 1 0x9820),
    share 0x974682589634790a7432a7356a68516a09485184a69031012512470 (packedPaletteRows 1 0xb880),
    share 0x73207a6395879295386a638018a94308457629468a7561421014230 (packedPaletteRows 1 0xf820),
    reject 3,
    reject 3,
    share 0x2380a6654a0715435799872a1a7936194578a078295564312012430 (packedPaletteRows 0 0x0),
    share 0x372496a54884a6176a34582799a1756790318a82596560132012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_3088 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 3088]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 3088] treecertify2562_3088 (by decide +kernel)

private def treecertify2562_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4570684a7953016a2817573289692a38248967a0654681321015430, (packedPaletteRows 7 0x26202a900b4085a023c820e1805024)) [(0x4596078279a06a12374a58734963459882645790654a81321015230, (packedPaletteRows 4 0x39043442221091024)), (0x67430285793935768a94485a6032319a04a721896548a1125012730, (packedPaletteRows 3 0x4e10125009208))] [exclude, reject 24, reject 24, exclude, exclude, reject 24, exclude, reject 24, exclude, color 0x780465283930182aa1334a9578973869a7520a795641521014230, exclude, color 0x659436a78530a814789406254798506a519372a77521132026340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69305472459501a26a687856394468a7a297858734a781213013260, (packedPaletteRows 5 0x134089a01248216090b042)) [(0x03a861554971572064897893a457564a64a1979a786682213023150, (packedPaletteRows 4 0x3a401d00aa4411108)), (0x683053894272051a679676a934857648a52874a4795481123013260, (packedPaletteRows 3 0x4e20269011402))] [exclude, exclude, exclude, reject 36, exclude, reject 68, exclude, exclude, exclude, exclude, color 0x567938682a470983539a1782426a1596a37374569710128026510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03495267849879542a81487a306a58767105a96a315562123013240, (packedPaletteRows 6 0x27200d40249044c42262051042)) [(0x07985343826429167a7a71504866a79558a903182a9562431013240, (packedPaletteRows 6 0x2b020d4087a0144422a1209048)), (0x08726589415376a02971534a796a7615924a806a948485213031270, (packedPaletteRows 6 0x2710114808a041c900a2047042))] [exclude, exclude, reject 8, exclude, reject 8, exclude, exclude, reject 8, reject 8, exclude, color 0x078924253747963a96a65904645a85806179a7525613132012340, exclude, color 0x3646187580a4537a9576042852a7935967a79361a812421021340, color 0x786294a6059471a5a06842394358a4908656798158131320327a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0623a717489471826646350299a785a9463058549a7891231053420, (packedPaletteRows 6 0x1a810b402290454810e210f084)) [(0x9a48a722543508196543670923986705937468715a4641261013520, (packedPaletteRows 6 0x2320154803a045501124111102)), (0x708257a3865a61902649328455a798680394574567a9a1231413620, (packedPaletteRows 4 0x7c4014422a1815044))] [reject 32, exclude, reject 48, exclude, exclude, exclude, reject 48, exclude, exclude, exclude, exclude, exclude, color 0x54769475903a848a4690358a7560853629767218a821231017240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x047a92663a5759325383894076a8317a27a58091645961124014230, (packedPaletteRows 6 0x2b20094808a043c8822410d084)) [(0x826097175930395a48a34a06827a473850a817296459a1126526130, (packedPaletteRows 5 0xf8803c0815021a5009220)), (0x74a042325789567a6183a176985895a358496270654961321014230, (packedPaletteRows 6 0x320094804a0454882a4087090))] [exclude, exclude, exclude, reject 32, exclude, reject 32, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x541306724a57892674506734958958a42687918391a68a123013250, (packedPaletteRows 3 0x4d02128043208)) [(0x07824a6386a752944976514390aa4758950268938a7561213013240, (packedPaletteRows 4 0x7a401ca0224405102)), (0x675308914a776a1594a05426387a564918795a83549482213023160, (packedPaletteRows 4 0x6c403d021e8047300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x542963a3a8147806a477029145865405789a368952a681132029310, (packedPaletteRows 7 0x4e4017100f8104a0225008a440f090)) [(0x9543728a89308a5467a0a4295716548190735627698751312012340, (packedPaletteRows 5 0x154805a0124880e2055084)), (0x5423a27689578904a49046a87515648135a67997632791312012340, (packedPaletteRows 4 0x6c4006040a5011204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0264398a87973a54317583026857697642508991a67561421012430, (packedPaletteRows 6 0x2b10154802a0434a0122055084)) [(0x51830a794716894376875a1646945724368a59a6958480321021370, (packedPaletteRows 5 0xb8802a020d00a24107102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0923857384a736157a942a36908678a929086586427561154024130, (packedPaletteRows 7 0x5610128213402291014820e2407108)) [(0x092485776a3a249575664a31802a163878064558a79851312021730, (packedPaletteRows 5 0xd8104a804d02122109102)), (0x032a1843787861959a3879354066a97356028a416a2561254024130, (packedPaletteRows 4 0xac8025009e4805208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074691a5462469389848570a2a95878235706938756561321021340, (packedPaletteRows 3 0x550212410d108)) [(0x07465a174829563a9a4469082a85748239506a31875561321021340, (packedPaletteRows 3 0x3d011a210d102)), (0x0746a1548625a73998485a042a49868239a06739786561321021340, (packedPaletteRows 2 0x1aa00f408))] [exclude, reject 52, exclude, reject 52, reject 52, color 0x72041a97840693584984762a9a678986a70685795631321021340, exclude, color 0x083648a935826177975a064519a73a06984965326521142024310, color 0x04698736952172a5758096895a67364509a973a25631142024310, color 0x930987202a96525776a843658a7827563a0712895641431031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0693195486824681445a3097225a79a178509673a58561723023140, (packedPaletteRows 4 0x4a0835021a8051220)) [(0x72903658a30784841a43275964869a3178659069a28561512023140, (packedPaletteRows 3 0x5604128115210)), (0x239856a7a5024762949530867a7645087169527938a561413023140, (packedPaletteRows 5 0x1190089804c82222411108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x957693347aa748018152085793a62489019a8246654481325026130, (packedPaletteRows 6 0x2b080b480aa203c881a410f204)) [(0x0975733851273a9668a83a54902a49654860a157286561142024130, (packedPaletteRows 5 0x13404794014901e440f208)), (0x8a346879410a875394a60193a282957642a08957745561321021430, (packedPaletteRows 4 0x7c4055021a4207208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0637a5945a56419789625768304a974224687a783a9481123023150, (packedPaletteRows 4 0x9c4035021a8051220)) [(0x03475354789645a26a415968307a1968a761848697a782213013250, (packedPaletteRows 3 0x4e100e8049208)), (0x6937a42478705a2685605678134a16988254794359a581213031260, (packedPaletteRows 3 0x4d20128047220))] [exclude, exclude, exclude, exclude, color 0x567a59423879a4827a96130585a41295478376549410126086210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a956651394683a7248a790425a453857906129876561312021340, (packedPaletteRows 4 0x8c0815009e4415204)) [(0x4785876a94301265a94284a079565405398761923a6571312028340, (packedPaletteRows 3 0x36201e804d280)), (0xa49587569a80129378428740165564063a87193265a69131202a340, (packedPaletteRows 3 0x2520165013220))] [exclude, color 0x6472624a830619589a59014375803a49768985a25871132032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x54773694a8a0698115a673524682542941758a85439380213027160 (packedPaletteRows 4 0x9c4056102a480f208),
    shareMany (0x039845541a47502966a0837148649a7820365929a85a91231763240, (packedPaletteRows 3 0x2e201b0207408)) [(0x43997865a386420152067a9545162909458761756a3a71213043820, (packedPaletteRows 2 0x230811440))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x091685641a7425547a578190685746236089a476a82483231021350, (packedPaletteRows 4 0xac085504268113402)) [(0x52169aa456784148560a7123983579349876a576458980132032410, (packedPaletteRows 3 0x56200a8043208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x8726831a9243019556462a504739685a2a3678a3189300174472150 (packedPaletteRows 2 0x23100f408),
    share 0x0873429826351a0463521a76389597498a7610a6895561742012430 (packedPaletteRows 2 0x271007440),
    share 0x076a2834a618954794596083aa593684a95061487a5562312012430 (packedPaletteRows 3 0xd101e810f404),
    share 0x763026849506897a52548971a957a44a382560a1436581321012370 (packedPaletteRows 2 0x1a900d408),
    share 0x64058734a17395941709648a587564a593608256a81182231026370 (packedPaletteRows 2 0x128089402),
    share 0x549037758a7254a68081a6395695a3783460922a167391241021450 (packedPaletteRows 1 0xd408),
    share 0x61798435a5410656890a46287367a90584729348571782231013560 (packedPaletteRows 2 0x2b0813810),
    share 0x0745269853378a04a1824657a198749669832570a98561321012340 (packedPaletteRows 1 0x13880),
    share 0x03a658946247853a56725940718879467930466429a781312012350 (packedPaletteRows 2 0x2b2013880),
    share 0x3805394875976483a17608a421976a7a32908519a57562421012340 (packedPaletteRows 1 0x13840),
    share 0x04258638799357047a37392a88a576a984516062a85561412012430 (packedPaletteRows 1 0x13840),
    share 0x03a548283472367694395078a85a69679250819a756561214014230 (packedPaletteRows 1 0x15900),
    share 0x42358075509374a460648a3298691a70a9685192467681312721530 (packedPaletteRows 0 0x0),
    share 0x5473948570519a8a626985341a49266a7823901748a380321612750 (packedPaletteRows 1 0x13880),
    share 0x638429a7481574034768a7295915a679635a812a586560312012340 (packedPaletteRows 0 0x0),
    share 0x6a85a49736739a7831357048931965295781a64826a560214014230 (packedPaletteRows 0 0x0),
    share 0x82391a76902543417675304a256987048651a9a9568751342028130 (packedPaletteRows 0 0x0),
    share 0x893764a5251497a855641830975a463726984a162a7470231013250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_3104 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 3104]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 3104] treecertify2562_3104 (by decide +kernel)

private def treecertify2562_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa965368794a23158635a42093873847947906a25546051021124630, (packedPaletteRows 8 0x7c40460826840f28058843c300a0911024)) [(0x9436530589778a1a6251a8496278a67327a84590546071021124530, (packedPaletteRows 5 0xd5004a041ca00e440d104)), (0x98473683a9625175679a8a70493a235864098a25546071021124630, (packedPaletteRows 7 0x2e080e901142049043c421e20870c0))] [exclude, exclude, exclude, reject 12, exclude, exclude, exclude, reject 24, exclude, exclude, exclude, exclude, color 0x920396723889681570a94563487a584a2609765a5631741014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384205a683217359568772649817a9861597a3a7695560412012340, (packedPaletteRows 8 0x9c104d08228049280491024820a2043048)) [(0x38270a89534136848673729465165a971657a9a7298560412012340, (packedPaletteRows 5 0x138809a4045020a5003048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a347805367792aa369651a3842894a178546024659041012218730, (packedPaletteRows 8 0x9c40360416901540259401c900e410f042)) [(0x6597a85251334183a7949302768a46396804758742a041012265130, (packedPaletteRows 7 0x3e4016810b402994054821e2115048)), (0x8952a53658a34676a7907394218a18797604854682a791012215630, (packedPaletteRows 6 0x26900940209082c820e1807048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x978035947236128286a86745039465a328675921793561451013240, (packedPaletteRows 10 0x320138807a045501224115204088254212a088d042)) [(0x2874092a374613873688295609a8750536279a36a97561451012340, (packedPaletteRows 7 0x5620228091402a94024422a180d048)), (0xa730398423661287a2485469096a758295a76321a97561451013240, (packedPaletteRows 6 0x3200f4808a021c8202208d042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a754997627846854a347805a14963523568079a26561231013240, (packedPaletteRows 7 0x4e20228115280a90454811e2107090)) [(0x096854228a3536a7396438705a137a98758a4026679561241014230, (packedPaletteRows 6 0x2b04134809a02348222240f084)), (0x0a794568735a844892a35840961648752793605a627561231013240, (packedPaletteRows 6 0x272015480aa043c88262105084))] [exclude, exclude, reject 32, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0734278930538915451893a793786865749205265661241014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063473895a2a0428456a49756818149656287078a93561213013240, (packedPaletteRows 4 0x9c4056041a8047280)) [(0x0a495368793784784a2341805a667549827a5926a57561213013240, (packedPaletteRows 5 0x13900aa044cc0262413102)), (0x084385794132976528127450863769a896457aa7659561312024130, (packedPaletteRows 4 0x9c404500924107108))] [reject 52, exclude, exclude, color 0x78204a1498765651398a46924568a791a85925875630312024130, exclude, exclude, color 0x734098a324758951a28735a48a67985697065a195612421013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084724897327a638615a57904825a6695380711a956562134014320, (packedPaletteRows 6 0x2710158108a0134811e2055090)) [(0x4926a30a8764535129889a71426654358719a074985051032127360, (packedPaletteRows 5 0xd9004c104d20228215280)), (0x7126897a93851445a939a6305825648705196458a27063012427130, (packedPaletteRows 6 0x1f10098201a1054a01a2055084))] [exclude, exclude, exclude, exclude, reject 56, reject 56, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06347589426a0875192894a53a85392476a5808a967561321014230, (packedPaletteRows 7 0x4e201a840d40839402442122053084)) [(0x71380a6a4251982587386943164a5747826a959576a560321014230, (packedPaletteRows 6 0x1f100340239042481222111102)), (0x7123047a4865199523889463a659a84a897615875a2560312024130, (packedPaletteRows 6 0x2b100f8201a4035022a5007108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x876023a4958a258971648336a75247869a54a5795610321014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x547a9347836a248a95736a019829168368074527594041012261730, (packedPaletteRows 6 0x2304078104a044c822a2115102)) [(0x67a8763a3435972958a43a016279164a87064554289041012251830, (packedPaletteRows 5 0x119006c103d021e8053208)), (0x07681933543168281a547a206539387a87a069a6478561254024130, (packedPaletteRows 3 0x3d0812820d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024651a78675049458384792aa794889375a203a895561321021340, (packedPaletteRows 8 0x9c1035400a810d140689034421a208d102)) [(0x074681a78926749a4834a7906a25488630a972395a8561321021340, (packedPaletteRows 5 0x138207a043d009a210d102)), (0x074691854a23099486372954aa5746835a672039756561a21021340, (packedPaletteRows 2 0x1aa00f420))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x437690564874997a839468257a568957320521670821031521340, color 0x87043a653569a9a179028646987608593743461a9021251174520, color 0x025a17658978465374980a97a427830a5923a6856541321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28640595378aa81479762340579a85075169283267a561413023140, (packedPaletteRows 7 0x56082702154208a0134881a4109108)) [(0x03a47953a42078291257368a4867a59183765065879561412023140, (packedPaletteRows 5 0x74083a0154882a4089108)), (0x89430765387a718250729865465a49a65170932198a561432023140, (packedPaletteRows 2 0x2a8087108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74387595316804a359620179a3886a3709248a76a95561241021430, (packedPaletteRows 5 0xf880ac10250822810d240)) [(0x089346a75437a8653a74a680392723852a156087765561124024130, (packedPaletteRows 4 0x99404c88264113204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x796825a51317384369a308a926583475a86974256a7560412042130, (packedPaletteRows 5 0xf8809a404d0226804d208)) [(0x03286a852375094318797862a356793a547860a9564561412042130, (packedPaletteRows 3 0x4e042a804f240)), (0x027869953236014318767932a858a539748560a8574561412042130, (packedPaletteRows 4 0x9c4015009e500f208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02475669439205a4973856a417279a315978607a869561312021340, (packedPaletteRows 6 0x2b04118108a081500924811210)) [(0x078583a39129a798346416a7502a653150867965938561472021340, (packedPaletteRows 3 0x5620270405240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08474a74a8269195731895602a59671670958462587563312024130, (packedPaletteRows 5 0x138208a040d010a4809208)) [(0x01a765748321066598284759195487476928a08a456563321014230, (packedPaletteRows 4 0x1a0154a02a4813208)), (0x09a8136572380a13a5675439883756786a914042956562412042130, (packedPaletteRows 4 0x6a404d08268115208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x736874435aa209428208957468a395091a87539638a561152023140, (packedPaletteRows 5 0x9480694034901a410d204)) [(0x7898734356049a427204a5876398a56a109853a3629561152023140, (packedPaletteRows 4 0x7c403501228045210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a287a74135695873374698a2469588946a71062495561312024130, (packedPaletteRows 5 0x13820aa1055022a8051204)) [(0x74685934a72125731802439a6a657919a4678598a57560312024130, (packedPaletteRows 4 0x4a040d01128051210)), (0x7648453478212516a802a3957a53971a765984987a6560312024130, (packedPaletteRows 4 0x6a403502268049208))] [exclude, exclude, exclude, color 0x7a5974a63879522645a81362485976452a0516498410321016730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x013547973481954876264a50871768a486a053a5869562231013240 (packedPaletteRows 3 0x4e20269003402),
    share 0x74582784692a059573aa03517965460946a7283a984691123034210 (packedPaletteRows 2 0x2b0211480),
    share 0x0767283a8913a7983543a9501a173585a0497649587562412012430 (packedPaletteRows 2 0x27040d500),
    share 0x640987a5362a648749350178a823a95a83906236574701124923610 (packedPaletteRows 2 0x2b1001500),
    share 0x03834228a7a3978564573096169a787689402aa1578561241014230 (packedPaletteRows 3 0x4e080e8407408),
    share 0x285314763a7546a296890a34772968a580493294821041051321570 (packedPaletteRows 2 0x22840f408),
    share 0x7489248a160795a12801569a365978028a5974a6457563321014230 (packedPaletteRows 2 0x270409408),
    share 0x86a7954931738a91a7323890746378255201894a465051026462130 (packedPaletteRows 3 0x5640131011820),
    share 0x7820839862396a63a4509254718497a867509aa3976561412012340 (packedPaletteRows 1 0xf820),
    share 0x082a7995a2458638974796308a5639684570a1a5672561312012430 (packedPaletteRows 1 0xf810),
    share 0x79302aa4730185259768549a36a457486729a084967561321014230 (packedPaletteRows 1 0x15880),
    share 0x672590a96251787649a286543384a684937a504a891041031512760 (packedPaletteRows 1 0x5900),
    share 0x46563075971628934a258734676a92879a4310328a9031015425160 (packedPaletteRows 1 0x15810),
    share 0x788534890a62159634073a6189a74565407829a4975562321014230 (packedPaletteRows 1 0xf820),
    share 0x89256839544607a415973a2167a2356274a985147895603a1012430 (packedPaletteRows 0 0x0),
    share 0x31905a43760762a58a78345967683a6492a81082751562145014230 (packedPaletteRows 0 0x0),
    share 0x427619a5385954873657408a295a46830a4761a2849071032621350 (packedPaletteRows 0 0x0),
    share 0xa6818594472a2749514587603963483759268a71659560321031240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_3136 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 3136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 3136] treecertify2562_3136 (by decide +kernel)

private def treecertify2562_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 24,
    reject 24,
    reject 3,
    reject 24,
    reject 3,
    reject 3,
    reject 3,
    reject 24,
    share 0x8a32603352679851a5798aa67980447983579462456600121142530 (packedPaletteRows 3 0x4e10268415408),
    share 0x49720a5a587761a8959217a594306465036942a7634683121013250 (packedPaletteRows 2 0x130411480),
    share 0xa963809475a80741332a53078295a34928569a74456096121125630 (packedPaletteRows 2 0x13100f440),
    share 0x8a34679359aa51827638408369a627a398604257456700121124530 (packedPaletteRows 2 0x171015404),
    reject 3,
    reject 3,
    share 0x5aa7389249537501a6934a64803979764872865a654400121162530 (packedPaletteRows 1 0x11820),
    share 0x048a579635a39164897a13a97025658a76329058367562121012340 (packedPaletteRows 0 0x0),
    share 0x6870456326859728474a04a3718429738a32905639a931251016570 (packedPaletteRows 1 0x15880),
    share 0x3a45638a9435a172765a4709623986736270598a546700121124530 (packedPaletteRows 1 0x11880),
    reject 3,
    reject 3,
    share 0x655964a3496401782a177340569a78590293754882a782131013260 (packedPaletteRows 0 0x0),
    share 0xa637938938694176827a4750a2385a4320965a484564a0121125630 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x4043975968725633962a0471a9567a849a15807657a561232021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4114 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4114]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4114] treecertify2562_4114 (by decide +kernel)

private def treecertify2562_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 56,
    reject 64,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x45723a995460273369a5a35476276389146857687a9a91012024130, (packedPaletteRows 4 0x8c102d02168051220)) [(0x35a802a256987639647343278a579584146758a8596671012042130, (packedPaletteRows 2 0x270409420))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6451a87791623780a58329729385a6549a64178a496943012026130 (packedPaletteRows 3 0x5640128415402),
    share 0x794587323818a27095346a91437358a4642758a1965496021061230 (packedPaletteRows 2 0x268103402),
    share 0x564a8271a9297084615338694a7738645417689a452873012052130 (packedPaletteRows 3 0x15401a900d402),
    reject 3,
    reject 3,
    share 0x76589a615439a370848523384192731976984a56546642012021530 (packedPaletteRows 2 0x1f1015840),
    share 0x4a3239a762517380a651989527364759641857a7648988012042130 (packedPaletteRows 1 0xb820),
    share 0x69724795823473a015633625984354a9851467948578a1012062130 (packedPaletteRows 0 0x0),
    share 0x37950a88923a69115376682753479538641758a5279684012042130 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x30526938457a540762a87184395479a8a109249851a081623613270 (packedPaletteRows 0 0x0),
    share 0x2a61673543789018562a79a46539458714586745928a83012024130 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x6239aa6253718091a39697283647835a6418578a745584012042130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4116 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4116]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4116] treecertify2562_4116 (by decide +kernel)

private def treecertify2562_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    share 0x87607165a874098514a39953a24765462586a064a38a92113032170 (packedPaletteRows 1 0x7410),
    share 0x075498537269a1438649a836a058a37668045759274a42112012930 (packedPaletteRows 1 0x7880),
    share 0x59a1473396563917468632408a9459a208647578541a00221125730 (packedPaletteRows 1 0x11402),
    share 0x863512074750498a53604a875193854a7a896349a32902162132650 (packedPaletteRows 1 0x15410),
    share 0x34806762a94a75879640914a53863981587406a79625a2112012730 (packedPaletteRows 4 0x8e001e20128109402),
    share 0x76595324276a89403a89603a87914613a7578a62456842119012530 (packedPaletteRows 1 0x1810),
    share 0x0598725586274930a34792614398a6a1786450a84656a3112012730 (packedPaletteRows 1 0x9840),
    share 0x0556847731a473216463a9438073869a7804568a295a62112058130 (packedPaletteRows 0 0x0),
    share 0x05683923865940743979743a216a17437854604a658762112018530 (packedPaletteRows 0 0x0),
    share 0x84707a25356241aa3596258390748a5776483a36894931219068150 (packedPaletteRows 1 0x1900),
    share 0x037759a86364a95859384a20316513a878640546879a52112012730 (packedPaletteRows 2 0x27100d840),
    branch [
    ],
    share 0x7a65397a789340294523410a69895a41086475468a2058112216730 (packedPaletteRows 0 0x0),
    share 0x57805321a74631598476849a703425989684a23a4959a2113062170 (packedPaletteRows 0 0x0),
    share 0x473399812a69517386572a8630425a7327a68556249650114042130 (packedPaletteRows 0 0x0),
    share 0x90462862550a387754a459a731661739785460a89427a3112012830 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4132 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4132]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4132] treecertify2562_4132 (by decide +kernel)

private def treecertify2562_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 48,
    reject 48,
    reject 3,
    reject 48,
    reject 36,
    reject 48,
    reject 48,
    reject 48,
    share 0x92704a8468a8017393549a4627579564652a7053769653121012340 (packedPaletteRows 3 0x46102aa005408),
    share 0x02374589a83386104675974925aa69896a253051378654121012340 (packedPaletteRows 1 0x13880),
    share 0x824405393a493785862795a60a786506a85294719a8561321014230 (packedPaletteRows 2 0xa900d404),
    share 0x743208556a4283995478176a0693a707a925648a165561321041230 (packedPaletteRows 3 0x5610128109402),
    share 0x7349a95162094383298867035683570782a659856a1561421041230 (packedPaletteRows 1 0xf880),
    share 0x905a3698427687a2359187540914a3792465a078456061321814230 (packedPaletteRows 1 0x15900),
    share 0x9858a67435a041639738407492574928307a563957a652121012340 (packedPaletteRows 1 0x15900),
    share 0xa536897594a7319087843075a266540a823594964a8842121012370 (packedPaletteRows 1 0xd900),
    share 0x833049629540127a678789a655a87997538a2071583654121013240 (packedPaletteRows 0 0x0),
    share 0xa6430a23a04895673645408735987a603187598762a781212591640 (packedPaletteRows 0 0x0),
    share 0x734853967802a6158634530a9a79430a87451664a78561212024130 (packedPaletteRows 1 0x13880),
    share 0x734278a94a641628975569438658378230796a319a7560121013240 (packedPaletteRows 0 0x0),
    share 0x54806277a67139438540698354a6387321809a39a2798211505a260 (packedPaletteRows 0 0x0),
    share 0x2a73559744681a3369879648594827853960723179a650121012340 (packedPaletteRows 0 0x0),
    share 0x308a56938831a74a549067429289659762a0387936a564121012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4144 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4144]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4144] treecertify2562_4144 (by decide +kernel)

private def treecertify2562_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    share 0x07238428437914066758aa193658498657672590a97561253013240 (packedPaletteRows 3 0x26202b0209500),
    share 0x6573a2949868350775a18801745a645606872439962a42131012350 (packedPaletteRows 1 0x13880),
    share 0x09623a57548829766931841095748763574920a8546873121014230 (packedPaletteRows 3 0x56202aa013408),
    reject 32,
    share 0x896273a920796aa3518341807595a6930854627a456654121014230 (packedPaletteRows 3 0x3e402b0413404),
    share 0x983a247522760a78a15601a4839a976804586927675563141014230 (packedPaletteRows 1 0x13880),
    share 0x694a8573a46320658135994a301872893aa18962645500125124630 (packedPaletteRows 1 0xf880),
    share 0x3474a89593606837981450691284aa6585302967a75652121012340 (packedPaletteRows 2 0x2b2007820),
    share 0x3a52789a493956028534a6718396783492057864645480121167230 (packedPaletteRows 1 0xf900),
    reject 34,
    share 0x856a639980938743752978403a13a75404a75286645542121016230 (packedPaletteRows 2 0x2b200f810),
    share 0x7399a589607384841733561079a6845a04572698564462121015230 (packedPaletteRows 1 0x15880),
    share 0x3a95826a397783a42614778359a84a9676108294546490125015230 (packedPaletteRows 0 0x0),
    share 0x95586011482724a5a8440197635a37583402796879a082631631250 (packedPaletteRows 0 0x0),
    share 0x65530984973456841a606a12795726a89827a034748482131012350 (packedPaletteRows 0 0x0),
    share 0x24876735489326956133719580aa37456a589724896560121014230 (packedPaletteRows 0 0x0),
    share 0x327859a34026976518308716539769a88970652454a564121014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4162 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4162]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4162] treecertify2562_4162 (by decide +kernel)

private def treecertify2562_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 60,
    share 0x724681235a8085a9436979372458936754978697568560112042130 (packedPaletteRows 6 0x2b04154802a0134a02a4415208),
    reject 68,
    share 0x039651847832450a5467a9a7635825462a76908a974a62113023150 (packedPaletteRows 3 0x3e201e8207402),
    share 0x734902723a681a65a5683954837875a989542a49876561021014230 (packedPaletteRows 4 0x7c4056081a8407408),
    share 0x84530a8a42570348395261073947649a3a29789861a091521712540 (packedPaletteRows 3 0x56201b020d408),
    share 0x85345166a427937a83239450786a947668359a67a51971021081240 (packedPaletteRows 2 0x16840b408),
    share 0x9648923a671325853a6a07539613597827a498185a4564021014230 (packedPaletteRows 4 0xac083d041a810d402),
    share 0xa53842046a7809736391a0765391898a6476954a564701221415230 (packedPaletteRows 0 0x0),
    share 0x659a8957413708395a821832a064764560754947625093112426130 (packedPaletteRows 0 0x0),
    share 0x94630191364792a8a583685473973a855879164756a562012024130 (packedPaletteRows 1 0x15820),
    share 0x96a38714327495a6564574901837a8235368726891a8a1021052640 (packedPaletteRows 1 0x13880),
    share 0x84203599808673a56313724a6984378a9a64706a425567112024130 (packedPaletteRows 1 0x15820),
    share 0x7890a85134583a394610367529aa3496a5897449678562112042130 (packedPaletteRows 1 0xf880),
    share 0x7443785631782a052539193647a968a35649788a965560112024130 (packedPaletteRows 0 0x0),
    share 0x86a30a5741974268571052473a9698457695a853896982113023140 (packedPaletteRows 0 0x0),
    share 0x20376a175714095438995408a37a872559481249586081623632170 (packedPaletteRows 0 0x0),
    share 0x9561983a274835387562463870a7345987a64542769560112042130 (packedPaletteRows 0 0x0),
    share 0x36597891403a87985210a2836977a64589056427a65564112024130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4164 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4164]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4164] treecertify2562_4164 (by decide +kernel)

private def treecertify2562_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 56,
    reject 56,
    share 0x943089a7426758635684380752941a94158a762679a653112012340 (packedPaletteRows 2 0x2b1013820),
    share 0x83704234356047a9718595967836a79185a6406a851562192012430 (packedPaletteRows 3 0x46202b0415402),
    share 0xa7986134367025914a7573408a95640485971698a42652312028130 (packedPaletteRows 4 0x8c80562006a00f402),
    share 0x9a6307654437a987532731592848456284a5905916a4a1221081670 (packedPaletteRows 3 0x640230415420),
    share 0x62a87139890417a485375396a8146545726a9086954500321146230 (packedPaletteRows 3 0x3e040a9005420),
    share 0x897043245a3a4597936873286190a7a8519a2847564a72116062530 (packedPaletteRows 2 0x32011880),
    share 0x892a0135479627516a387058493a25645680177a896974312024130 (packedPaletteRows 0 0x0),
    share 0x0567413893572801a39288a5796a4918764a5097a52564312024130 (packedPaletteRows 1 0x15820),
    share 0x482836a79340761aa7907234695a959450186a69728561312024130 (packedPaletteRows 0 0x0),
    share 0x8a7096263086573724a520a49364816307a481473a8941215581720 (packedPaletteRows 1 0x7820),
    share 0x98237a748075917a39604a3892556489405a1742586651312024130 (packedPaletteRows 0 0x0),
    share 0x7564328279a4170518345819367a96a457689286a95560321012430 (packedPaletteRows 0 0x0),
    share 0x36a958754a1718065468023194775a7064859a64395481223923610 (packedPaletteRows 0 0x0),
    share 0x566059a45734698413730782a59298982460a17a384482113012650 (packedPaletteRows 0 0x0),
    share 0x25439a978a62151387678a34692465615748a089a75570312024130 (packedPaletteRows 0 0x0),
    share 0x496302a878937634a98597a240156484153a7676a28670152215390 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4168 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4168] treecertify2562_4168 (by decide +kernel)

private def treecertify2562_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 68,
    share 0x93a7604175339a2624685087143a763819847a648728505122a1930 (packedPaletteRows 3 0x4e20130409402),
    share 0x4596820973a0a7982318a675349456a04752687845a8a3121614230 (packedPaletteRows 3 0x2f00168401404),
    share 0x79430258356913825a7879643638952874a69546a71561021014230 (packedPaletteRows 3 0x3e20269013402),
    share 0x7843019528532a937a89a8675a3674295a876446591561021041230 (packedPaletteRows 2 0x22810d402),
    share 0x08489357a75302936529a6318739a6624589a0a1685561421041230 (packedPaletteRows 2 0x228105404),
    share 0x87479202a633a681a6813537189345a990867254456601021957230 (packedPaletteRows 0 0x0),
    share 0x479034a398603581752818975a38a379465a90a5964561212024130 (packedPaletteRows 1 0x9880),
    share 0x58290a7761334819a725896a3546456945a718456278a3012026130 (packedPaletteRows 0 0x0),
    share 0x4870345397a03925516798a438a397a5472890918a5562121014230 (packedPaletteRows 0 0x0),
    share 0x438a0635a756293927889173468953275984a69a185561021041230 (packedPaletteRows 1 0x15900),
    share 0x941068374713966537a8593a13954a48a7529676854562021014230 (packedPaletteRows 1 0x13880),
    share 0x85a90a624957348667362178467951318479a5742a9481032012360 (packedPaletteRows 0 0x0),
    share 0x4091597717502a54326618a977a58462a05984a8465082331631270 (packedPaletteRows 0 0x0),
    share 0x841937315524a62839776819447a586a7289509587a560321041230 (packedPaletteRows 0 0x0),
    share 0x237289a5754a96893148a4627475a1689037a176589561032012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4176 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4176] treecertify2562_4176 (by decide +kernel)

private def treecertify2562_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 64,
    share 0x932401a498864776a5807432a598576a756018a8936652113032140 (packedPaletteRows 2 0xe840b408),
    share 0x023a192785857449617961802a57897495a0838a637653142032410 (packedPaletteRows 2 0x2b2005402),
    share 0x93440a9367785385162876903794860285a9746571a561221014230 (packedPaletteRows 3 0x4e082aa007408),
    share 0x8344026374965759a071935866a853957860247891a561221014230 (packedPaletteRows 1 0x15408),
    share 0x8327197a05695649804a725832986498502a1676539654113032140 (packedPaletteRows 2 0x2b0415410),
    share 0x75850196a7a36439427047a832648369694a8015359932112028170 (packedPaletteRows 0 0x0),
    share 0x0654983847492087261237956a47a46887569095a78653112023140 (packedPaletteRows 1 0x15820),
    share 0x70265103a99473542890863a427645a8476019978a54a3112526130 (packedPaletteRows 2 0x1b2011810),
    share 0x38490215377a83a97584a7603853a60465a92879645561221041230 (packedPaletteRows 1 0x15820),
    share 0x843a026358975357907914a836347a4a98702578516561221014230 (packedPaletteRows 1 0x15900),
    share 0x9320aa567845586710478923a7a38681967035327a6654112032140 (packedPaletteRows 1 0x13820),
    share 0x71826a948aa5405947196523836178435896a79247a650132032410 (packedPaletteRows 0 0x0),
    share 0x3487053569876417a97248a0548269095172866a953562113023140 (packedPaletteRows 0 0x0),
    share 0x588a2a264397469312765498a74a5631798a5097653650112032140 (packedPaletteRows 0 0x0),
    share 0x308569a40954261878239a574762989271865057326654113023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4288 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4288]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4288] treecertify2562_4288 (by decide +kernel)

private def treecertify2562_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5639a8371a893646597140735a8984177584a974652800212241630 (packedPaletteRows 0 0x0),
    share 0x09a927568270434538a235087694656190a8748759aa83112642130 (packedPaletteRows 3 0x260826900f402),
    share 0x0a489743787319658a3950681764a58296507491567563221014230 (packedPaletteRows 4 0xae0055202a8083402),
    share 0x924796a37883a25a330548617865497892456a41579561021014230 (packedPaletteRows 2 0x27100d408),
    reject 3,
    share 0x4a339769388704a721596850a1376943506a2947654801221416230 (packedPaletteRows 0 0x0),
    share 0x946832a523754143a718069a73537a96579a8478592561012042130 (packedPaletteRows 2 0x2b1013820),
    share 0x854673638772892a1595092a4376457a98504696548a93112026130 (packedPaletteRows 2 0x230401810),
    share 0x793a644315082aa539748397665a83847965109756a562112024130 (packedPaletteRows 1 0xf880),
    share 0x84a72873549832513301758a643597279a65841a469569021014230 (packedPaletteRows 0 0x0),
    reject 3,
    share 0xa4372a257885438365932897a4963a9175a04678695560112042130 (packedPaletteRows 0 0x0),
    share 0x255739a482694376580a1265474a68368491a7618a9481032012350 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x356993a207688714308952736738a5687019542574a564112042130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4416 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4416]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4416] treecertify2562_4416 (by decide +kernel)

private def treecertify2562_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x492a8693a836097258743873a0159a4398217a64546601025541230 (packedPaletteRows 1 0xf810),
    share 0x0974198a31328754572a6167805945a653709a968a2654231021340 (packedPaletteRows 1 0x11880),
    share 0x589453193a3609844765a370819a9867725a8474156802021172530 (packedPaletteRows 1 0xd840),
    share 0x28692373a93a08765745742081393a847a25698659a401041512630 (packedPaletteRows 2 0x1b2015840),
    share 0x561304879398719826a2a5784034756289547674561603021125930 (packedPaletteRows 1 0x15810),
    reject 3,
    reject 3,
    share 0xa76418854a3257094869396514a725a8397658187a2560231021340 (packedPaletteRows 0 0x0),
    share 0x36601484717542968a50726a5899583a98a0432a714481532023160 (packedPaletteRows 0 0x0),
    share 0x63452898a4519787493248705a1795a4762859a1736560321012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x198a83a9043765479657051468a64879607289913a2562351021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4612 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4612]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4612] treecertify2562_4612 (by decide +kernel)

private def treecertify2562_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x57a056729808412a39a786a25349139698475360478841231015720 (packedPaletteRows 1 0xd810),
    share 0x03359768791968458743674852a015a7603a5991836562421012340 (packedPaletteRows 1 0x15820),
    share 0x602789732848701a159a342a936645a16049789a567095312462130 (packedPaletteRows 1 0x11840),
    share 0x7aa08353640936576744825791352a2986a4506498a841921012670 (packedPaletteRows 1 0x7880),
    share 0x065348285a79041986784a729159a6925678a0a1956653421012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0xa329477a26476503841a5923817869179a4865958a6560312012430 (packedPaletteRows 0 0x0),
    share 0x50854aa2934721088960638279567a7109564a6a351981243713420 (packedPaletteRows 0 0x0),
    share 0xa74326984739756581a7215038958a8925a4762691a560341012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x14a98546085237378a670615a4998a6780395291768562431021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4616 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4616]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4616] treecertify2562_4616 (by decide +kernel)

private def treecertify2562_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x543081937869237a2a56973a1088974506524879546781421061230 (packedPaletteRows 3 0x2e201b0815820),
    share 0x8403784935308692651a27546a3a93674a75907a519562121014230 (packedPaletteRows 2 0x231011820),
    share 0x78409683a73a148694683935207375045297a667a98562121012430 (packedPaletteRows 1 0x15840),
    share 0x83047a49a7301526598783596a946794652a707598a562121014230 (packedPaletteRows 1 0x11880),
    share 0x94a07643288936853a27549016859a0945a2687a856561321014230 (packedPaletteRows 2 0x2b2013820),
    reject 3,
    reject 3,
    share 0xa5807454263687a94a6715309731940693a1546925a981232012670 (packedPaletteRows 0 0x0),
    share 0x1445386824a973a3512760918897a527a658947896a560321014230 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x8537789a0962453459a0216876459a976013852867a561432021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4624 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4624]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4624] treecertify2562_4624 (by decide +kernel)

private def treecertify2562_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x0963458267387a09a389783a4154a9767589a260256561241014230 (packedPaletteRows 0 0x0),
    share 0x7803672934901358592347985a6a58965a72808a471564121014230 (packedPaletteRows 0 0x0),
    share 0x7561093968041a7537a509381245388304792a4a5369a2126426710 (packedPaletteRows 0 0x0),
    share 0x482365794330917a5287a0863634a80a89627487459561921014230 (packedPaletteRows 0 0x0),
    share 0x84207693a597a25980751483a76938a285406948956561321014230 (packedPaletteRows 0 0x0),
    share 0x453a7427092a86735a0681374793658450a36998245681261091270 (packedPaletteRows 1 0x7900),
    share 0x7808a539234a7896204a6319537596957620a889a57561421041230 (packedPaletteRows 1 0xf880),
    share 0x46a89675239a852695717084663457278390a55a419873121013260 (packedPaletteRows 0 0x0),
    share 0x32457a975285238a3831704967689aa49687252981a560141014230 (packedPaletteRows 0 0x0),
    share 0x3590827a5718644a7a64738057645902643a8989a21482131013270 (packedPaletteRows 0 0x0),
    share 0x7548673212953a82a83175406a63984862975a2a769560941014230 (packedPaletteRows 0 0x0),
    share 0x20589863798a425170796a41864935827650a31a965563421013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4640 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4640]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4640] treecertify2562_4640 (by decide +kernel)

private def treecertify2562_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9270a6654387398361907384a1535986487520a9256561241014230 (packedPaletteRows 0 0x0),
    share 0x876493293a0a283587a031584799645380562aa5796564121014230 (packedPaletteRows 0 0x0),
    share 0x6518032947396a9718a4a7526836458a49175058729703012254130 (packedPaletteRows 2 0x1b0409810),
    share 0x780497893605a2256133467896a8594792568094815561321014230 (packedPaletteRows 2 0x2b100f820),
    share 0xa8572a93684a656736973021473698209473584587a301021412560 (packedPaletteRows 2 0x172015880),
    share 0x87209a59486779263034718a563859954720a646859561321041230 (packedPaletteRows 1 0x11820),
    share 0x947943978302758a330a68571a736906548a2981a64562121014230 (packedPaletteRows 1 0x13820),
    share 0x342783a378820995a766a5431894a575642a8961978560121014230 (packedPaletteRows 0 0x0),
    share 0x29057473a5082639a8a46391565a9791762a8046897561324014230 (packedPaletteRows 0 0x0),
    share 0x963587a5710474526a0462391524a603a47598179a5482831013720 (packedPaletteRows 0 0x0),
    share 0x146565917582a8392938a17047a83942798a6587a46560321041230 (packedPaletteRows 0 0x0),
    share 0x293a98570862831950576831a6a4797980652416479564321014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_4672 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 4672]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 4672] treecertify2562_4672 (by decide +kernel)

private def treecertify2562_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa76843a48139250643695581947294a7936758a29a6560121021340 (packedPaletteRows 0 0x0),
    share 0x753527a4929086a74164639051a6589406a83257458782131013290 (packedPaletteRows 0 0x0),
    share 0x5123964785648368a748419027594a757285693aa16560321012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5122 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5122]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5122] treecertify2562_5122 (by decide +kernel)

private def treecertify2562_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7a20a98532936471389512386576873a8570497568a564112042130 (packedPaletteRows 0 0x0),
    share 0x7650a1a4983689716390537264a84a65487059714a8481223032160 (packedPaletteRows 0 0x0),
    share 0x5493257a49a375317688961024a69a488a365723695560172012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5124 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5124]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5124] treecertify2562_5124 (by decide +kernel)

private def treecertify2562_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x809a187452150738a39542a739865486901a7447265596312462130 (packedPaletteRows 0 0x0),
    share 0x78a04934620624759a895863a1756945728a1073584582113013260 (packedPaletteRows 0 0x0),
    share 0x829658876a1439a32716a7304286454a07189554a79740312926130 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5128 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5128]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5128] treecertify2562_5128 (by decide +kernel)

private def treecertify2562_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x790594842a70862551765a3495376a6423798046817a82131013250 (packedPaletteRows 0 0x0),
    share 0x59a41378463781839257403563689a4756a91868729560212024130 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5136 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5136] treecertify2562_5136 (by decide +kernel)

private def treecertify2562_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x85465225a79a460374329867567a95798a41633678a890112012450 (packedPaletteRows 0 0x0),
    share 0x9783a928644a7176464520983435699781365aa82573a0112052140 (packedPaletteRows 0 0x0),
    share 0x970381686024a16975743698a436598529a3403a271982151045260 (packedPaletteRows 0 0x0),
    share 0x672a2384483619754647295038495a9538176a39758590112062140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5152 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5152]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5152] treecertify2562_5152 (by decide +kernel)

private def treecertify2562_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7703843859037165a213a57688469a1956a87096a52564212024130 (packedPaletteRows 0 0x0),
    share 0x334087852685a97860751943a96a37a492705879526562141014230 (packedPaletteRows 0 0x0),
    share 0x665019917583745a315704892a48268376429a98a46482031271350 (packedPaletteRows 0 0x0),
    share 0x4a89631487358573a37564902935764685719a7a698560212024130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_5184 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 5184]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 5184] treecertify2562_5184 (by decide +kernel)

private def treecertify2562_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_6160 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 6160]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 6160] treecertify2562_6160 (by decide +kernel)

private def treecertify2562_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_6176 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 6176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 6176] treecertify2562_6176 (by decide +kernel)

private def treecertify2562_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_6208 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 6208]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 6208] treecertify2562_6208 (by decide +kernel)

private def treecertify2562_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562_7168 : Classical.choose (branch_form_goal 0 4 [2060, 2562, 7168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2562, 7168] treecertify2562_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562 : Classical.choose (branch_form_goal 0 5 [2060, 2562]) := by
  apply from_cover_form_goal 0 4 [2060, 2562] [3088, 3104, 3136, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4416, 4612, 4616, 4624, 4640, 4672, 5122, 5124, 5128, 5136, 5152, 5184, 6160, 6176, 6208, 7168] [0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 4, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [2060, 2562] [3088, 3104, 3136, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4416, 4612, 4616, 4624, 4640, 4672, 5122, 5124, 5128, 5136, 5152, 5184, 6160, 6176, 6208, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 3088])).mp certify2562_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 3104])).mp certify2562_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 3136])).mp certify2562_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4114])).mp certify2562_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4116])).mp certify2562_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4132])).mp certify2562_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4144])).mp certify2562_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4162])).mp certify2562_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4164])).mp certify2562_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4168])).mp certify2562_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4176])).mp certify2562_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4288])).mp certify2562_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4416])).mp certify2562_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4612])).mp certify2562_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4616])).mp certify2562_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4624])).mp certify2562_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4640])).mp certify2562_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 4672])).mp certify2562_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5122])).mp certify2562_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5124])).mp certify2562_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5128])).mp certify2562_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5136])).mp certify2562_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5152])).mp certify2562_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 5184])).mp certify2562_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 6160])).mp certify2562_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 6176])).mp certify2562_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 6208])).mp certify2562_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2562, 7168])).mp certify2562_7168 ht

private def treecertify2576_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8470785936220713536aa6798a982665348a7053a98561241014320, (packedPaletteRows 6 0x2710094804a044ca01e4113084)) [(0x83a9053437207162961a86a572958a7a94583054873561241014320, (packedPaletteRows 5 0x139008c403c8126240d024)), (0x8470759639a20613738aa28569728aa836497053648561241014320, (packedPaletteRows 2 0x1281050c0))] [exclude, reject 24, reject 24, exclude, exclude, reject 24, reject 24, exclude, reject 24, exclude, exclude, color 0x7415748391360a97813587952a456804239489650862201321670, exclude, exclude, color 0x7365a369950132859847a34a678673054a9497a60821201417520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x593a732648946750a8792538a751490a673423a6814081102412650, (packedPaletteRows 7 0x564017100d4809a011c880e4115108)) [(0x5946a37234686a90535458976a2851612837187394a790124012350, (packedPaletteRows 5 0x114409a0454821a210d102)), (0x4517a8983242946019a3a67326374573198537682a9a80152057140, (packedPaletteRows 3 0x2d008a4803202))] [reject 32, reject 56, reject 64, exclude, exclude, reject 68, color 0x57240387a1a975965864276357459860443289650913102423170, exclude, exclude, exclude, exclude, color 0x4895a064207413673567895697a264598379586a7810123325410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3828076572576391a69418257594a8654074695a83091203134620, (packedPaletteRows 6 0x2b1009802890424808a2113090)) [(0x759642321958907a345341a2946a81860457a5729460a1302176530, (packedPaletteRows 8 0x6c8046102a805124099044430220a11042)), (0x569a1088973482731573495a275a468654072794651041302129830, (packedPaletteRows 7 0x56402aa00d4806a084c820a4055102))] [exclude, reject 8, exclude, exclude, exclude, exclude, exclude, reject 8, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0679234a89317850268a7568526941856a903579a48562413013420, (packedPaletteRows 9 0x13900ac4035009e500f20879022421060903042)) [(0x56236a597438a74016489a54387909786253a359162791201123640, (packedPaletteRows 7 0x2e2023080140429045480a21811042)), (0x452180689a303849797634163745975a623836982a57aa201156240, (packedPaletteRows 3 0x14a0062041044))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 48, reject 48, reject 48, exclude, exclude, exclude, color 0x68253a437879057419a8a658470369a5494a67350813201416720, exclude, color 0x9864485605193287789a63754a65978305391a763a21241016240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0937346472a834566188103a7a8597278a504646725561521012430, (packedPaletteRows 7 0x4d202682154089a021c880e4111090)) [(0x7480894a28902a546272167893a529937a568047635561531013420, (packedPaletteRows 4 0xac402501224115090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a467993517820427a8237a979586035a6464a8195081102425170, (packedPaletteRows 8 0x9c401d020e805520869012448122111090)) [(0x7840651286950387957a495235374698a46734762986a1102234150, (packedPaletteRows 4 0x3c015504228115090)), (0x2467023985a517a382617826aa8592a856793761485560341014320, (packedPaletteRows 6 0x2710094804a044ca01a410f108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69253a6498782403798871a52654a039571631587a9071402126340, (packedPaletteRows 8 0x5c8036201b0047402a9021480962409090)) [(0x8725903a1867a46998a6584276543971506a4529731041302125380, (packedPaletteRows 6 0x2b100f4804a0154a00a4407084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8326903a791425a3794478a95817087546395a74892451102628310, (packedPaletteRows 9 0xd900aa401d00aa5005220689034421a2055084)) [(0x65a758693677034834a93a7475911a9056848431295082102215670, (packedPaletteRows 5 0x138806c0125022a4111202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x659470a5963a2894851243716a7486675048718265a041302127530, (packedPaletteRows 6 0x2a810724099104c82264049102)) [(0xa6434198a57058a482509632794a738706452576894591312021830, (packedPaletteRows 5 0xf840ac0135020a8047300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07838495972a6103a2687594a517653a49709736582561142024310, (packedPaletteRows 7 0x1e4027004544089104482224087120)) [(0x089473836535460aa79762829a58752a896068a3175561241021340, (packedPaletteRows 3 0x4c80922409108)), (0x8634091547078539a6758a9972a47396a25023a8567561241021340, (packedPaletteRows 3 0x35020e4409120))] [reject 36, reject 52, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x657847a95a80213a1649836474059638773695180823201416520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0284571a698a79a28650729385a679635048973465a561132023410, (packedPaletteRows 6 0x1320138024a801500aa4411202)) [(0x0674a139358297a85398a062569a8a207695928a657561713023410, (packedPaletteRows 7 0x264012a00930079042448122089102)), (0x02745698a695a8a2187032931876694370859735a46561412023410, (packedPaletteRows 4 0x8a0815009e4407208))] [exclude, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8909335614856a774601793827859627480959a526561321021430, (packedPaletteRows 3 0x5620130809440)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a84982a4140735365256384425a9629a71597126a650103312740, (packedPaletteRows 5 0xf8808a404d04225015220)) [(0x56a74634a886290142925367a9758307543873815a9081102325160, (packedPaletteRows 3 0x3502124415208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78285943a7a0634865702a659947318059a79576328561412021340, (packedPaletteRows 5 0x158409c011d012a4805220)) [(0x74883495a32075613a7a60489579096a835263825a7561214024310, (packedPaletteRows 4 0x7c402500a65011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6377a82365158304569296a85a6990137a45a492573084102412760, (packedPaletteRows 4 0xac011d021e4413204)) [(0x57a769839236054a98a5794481571a6048736427318082102312650, (packedPaletteRows 4 0x5c402502124115202)), (0x6a1769538445720997a1a833468a70856349845a316082201316520, (packedPaletteRows 3 0x5501165003220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4385a3681727840550943a697a61750896425642798a01213623510, (packedPaletteRows 4 0x4c4005040e8051208)) [(0x0745378765a12964a289106918a53560a8976892475561432023410, (packedPaletteRows 4 0xac2055101e8109204)), (0x96a83484762a076955823144a9783980a5677653a49071201153620, (packedPaletteRows 2 0x128105240))] [exclude, exclude, exclude, exclude, reject 68, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5866057352793418441a963a69383a78609594317a8082201415720, (packedPaletteRows 5 0xb8027a4034882a410d202)) [(0x5216837394745aa9765289493a583079618a8472a61480102612750, (packedPaletteRows 4 0x5c401520064111202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x876508298a02a673479324698a9521539a786176345931104415720 (packedPaletteRows 2 0x1b200b404),
    share 0x47023a389480164a697a85271928636975a017a5896562531012430 (packedPaletteRows 2 0x13004f408),
    share 0x627504a49647a51358934a58268998a370468357629081102326710 (packedPaletteRows 2 0x2b100f500),
    share 0x07674a438928160759582a6a97258653a91015a8934563214014320 (packedPaletteRows 3 0x3d041e808f402),
    share 0x6275083489791595a8641231a69354a36089a352687084102326510 (packedPaletteRows 2 0x2b004f500),
    share 0x24347975058613a259684a782a675a7069826895a23761103324510 (packedPaletteRows 4 0xa202502128089402),
    share 0x799a245806738a847a4572953764685091a3356a2984a1102235170 (packedPaletteRows 3 0x1e00828813408),
    share 0x06a639235495480637449287557a8278519360735a68a1214071320 (packedPaletteRows 1 0x13840),
    share 0xa407833479804a6571996481a6a8277a69801896537562321012340 (packedPaletteRows 2 0x2b1015802),
    share 0x892074a43707a65245865389a2a878a694103548917561213013420 (packedPaletteRows 1 0x15880),
    share 0x6a257434598791027536834982a4406875a953489a7081201316520 (packedPaletteRows 2 0x1b100d802),
    share 0x654593938772048a72a8631a36287086a9343461a59081201416520 (packedPaletteRows 1 0x13880),
    share 0xa909375880432a354258796562a768419570479a563781213061420 (packedPaletteRows 1 0x9802),
    share 0x6276a3677598a44389431658a49353a480723471528081201521760 (packedPaletteRows 1 0x15880),
    share 0x648519748526a103a67376948952a85084a7124a395071203325160 (packedPaletteRows 0 0x0),
    share 0x842375a536296817976a91595387698074a3371a458560421013420 (packedPaletteRows 0 0x0),
    share 0x678603592578144a9a347919125a596a807234a5768071203423610 (packedPaletteRows 0 0x0),
    share 0xa162671475489285428196a3965a439a8065945a837560231031420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3104 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 3104]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 3104] treecertify2576_3104 (by decide +kernel)

private def treecertify2576_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x072473595a331966a1726a209a598784607a3539a65561241014320, (packedPaletteRows 8 0x9c4045010a411120448844421220891024)) [(0x428308965930127781565a489a46799674853097456561321014320, (packedPaletteRows 6 0x1f04054802a101502224115048)), (0x06a28543728719a821978a406947624a30965747635561351014320, (packedPaletteRows 6 0x1a9013408298054882a4111024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a890862579173a481375239a73a5665a4896792458560412012430, (packedPaletteRows 9 0x139002a405500a2500922089044c42060903042)) [(0x32860a7483219369576859a737835a654781a714256560412012430, (packedPaletteRows 6 0x2704158029a1044809a2103048)), (0x017352848926173873a96a501a796854079692864a7562431012430, (packedPaletteRows 5 0x13802aa040d008e210d0c0))] [exclude, exclude, exclude, reject 36, exclude, reject 68, exclude, exclude, exclude, exclude, color 0x483097652354781947a86396a87a5298627546a15610321012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0453a2995a3741678a5296803a1789560487687245a891312072530, (packedPaletteRows 7 0x36009282094086a011c420a1215048)) [(0x6a9375159372346895a4892a3748697604858a64257041102287130, (packedPaletteRows 6 0xf200b880aa405502264047108)), (0x74a26398a6103a93a4897438239654850476685712a541102276130, (packedPaletteRows 3 0x2500a25015208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0472a73986a395438542058a98676318207987529a6561145012340, (packedPaletteRows 9 0x59009c4025021e500d20428841c301a0887042)) [(0x8734029936507345a86582a64a79a91576302736a59561142012340, (packedPaletteRows 4 0x8c4046008a4055084)), (0x0789542a8694a73397a26506a5893810765a2756389561142012340, (packedPaletteRows 8 0x9c8056201e810740439024c41121809048))] [exclude, exclude, exclude, exclude, exclude, reject 36, exclude, exclude, reject 48, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064a5239837872879563705612a9857569a04838a49561421013420, (packedPaletteRows 7 0x564027100d4806a0424a02a2415110)) [(0x8627054379689242716a12805927a60358479658937561431013420, (packedPaletteRows 3 0x46082a8215090)), (0x863709427a675343516a1350993a26075a498652987561421012430, (packedPaletteRows 4 0x8c403c481e2105084))] [exclude, exclude, reject 32, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89a40a237485767459326594a674891795681523687560312012340, (packedPaletteRows 6 0x230413402a94034822a4045090)) [(0x48230697856584a5147174a6994a5797a32867a8215560231013240, (packedPaletteRows 7 0x56080ea0114208a0414a00e2107102)), (0x06398242749a05a4713715368856a995786015a8679564321012430, (packedPaletteRows 6 0x2720158206a4045020e4113120))] [exclude, exclude, exclude, color 0x012824645980a97435675878a699578a085a69125634312012430, exclude, exclude, exclude, color 0x84206863723a973531756979a3556942a95a74185610241014230, exclude, color 0x0784273a574a48654a95078946a59a82695172835631213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8243907a45926756981785692654946830716173a84071302124350, (packedPaletteRows 8 0x8c402e082a9005402a9401c482a1215084)) [(0x492380a6a74865a78598619725647a351064514972a061302124380, (packedPaletteRows 6 0x17005340479021c480e2051090)), (0x0813425a8739a5975a67386016894a709685659478a562123013420, (packedPaletteRows 7 0x562027040940419020c808e2049084))] [exclude, exclude, exclude, reject 56, exclude, exclude, exclude, exclude, reject 56, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89a4072345856727a493a28786511478a9656519387560213013420, (packedPaletteRows 7 0x4d2026810d402394054822a4049102)) [(0x0137834a256768678929a358a25996504a17457a916562413013420, (packedPaletteRows 6 0x2b100340889041c809e2113084)), (0x89240a7378612a127595628629587438956aa518367560341014320, (packedPaletteRows 6 0x2b004d4089a015480922109102))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0345289875703871639a256897aa9684072516985621431012430, exclude, color 0x02457667858928926045947858543906a7419a685631321014320, exclude, color 0x870247a515662197968a9528706743a8515469875632341014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08535a67297415685a7a92603413897806452a67984961312042730, (packedPaletteRows 4 0x8a082502164105202)) [(0x60a841972554283a6857439029a3765607484582a96201312761530, (packedPaletteRows 4 0x8c804d022a4811108)), (0x06248179388a35a7956759a02381a6a907469a74521561432021430, (packedPaletteRows 1 0xd402))] [exclude, exclude, reject 12, exclude, reject 12, exclude, exclude, color 0x860954495792154a51768943785706384372614a9a12031836250, exclude, color 0x531884a294386273a097616945a68704579526849a01732125830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0783957769218aa5921807641569643a8075982645a561342024310, (packedPaletteRows 8 0xac1055081e810f402891044820e2407102)) [(0x02839a1359758aa73267029487596934708a984a735561142024310, (packedPaletteRows 4 0xac1035010a804d204)), (0x02837a5a677a63a53918026451986734508a9342857561142024310, (packedPaletteRows 4 0x9c01150826804d204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a47853962a98241230576613953596407885a7369561412023410, (packedPaletteRows 7 0x4e081a8115220a9045481224049102)) [(0x07647583972a28691a39805813653850497695a4367561412023410, (packedPaletteRows 4 0x9c0115081e8109120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x936095a8410387237848173967693a4876925072465561521021430, (packedPaletteRows 4 0xac404e082a900d280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07628aa8938102256933a95619586a2765a01742598564341014230, (packedPaletteRows 7 0x56201e900f4207a083d0206804d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0478369584359123187674a0592685903762a763589561214024310, (packedPaletteRows 5 0x13880ac0125009e5015202)) [(0x8303657a89a37554982240697564417936a8697482a961012241350, (packedPaletteRows 6 0x1f100b8203a101d00aa4801204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013831a75276938347598066a97848a065979578641562241041320, (packedPaletteRows 6 0x2b10138021a4035020e4087202)) [(0x031813739a8695a742578069a56745706a896589741562241041320, (packedPaletteRows 6 0x2b04074203a021d00865011240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08373498a142962476703a826a58726a4059a458672561153023410, (packedPaletteRows 6 0x2710158029a404501265007202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0818526743589368771950229a6743709a56a576418563241014320, (packedPaletteRows 6 0x2704158028a0445012a8043220)) [(0x097875a34918275398a2501682a743a0758915684a7563241014320, (packedPaletteRows 4 0xac404d0206804d208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa265789465364851892410a93794a205a9716874356861023317520 (packedPaletteRows 3 0x4e202b0405480),
    share 0x0373264582a95367a84250789845967890569863a71561142012340 (packedPaletteRows 3 0x4e008e8413402),
    share 0x6429377a839a825378601a579645359041a8a196532851042214370 (packedPaletteRows 2 0x1b1009402),
    share 0x3695a0263a87657535948164857aa2689340741829a081021412350 (packedPaletteRows 4 0x9c801e009a810d402),
    share 0x0348a562970817589a7639278625869751409514378562413013420 (packedPaletteRows 1 0x13802),
    share 0x4a593876746325964081457349a8627059838a13729931021521640 (packedPaletteRows 4 0x8c0155082a8215404),
    share 0x043a783a389587165157602a79866850473a9563418562241014320 (packedPaletteRows 3 0x4e00928113402),
    share 0x428154698a3105a378676928554729906a471375364061208374120 (packedPaletteRows 1 0x15820),
    share 0x01487397a68a936314575046a297655a2079a569271563421012340 (packedPaletteRows 2 0x271015802),
    share 0x06285497834796a47533602a8978798640158542a19561312012430 (packedPaletteRows 2 0x271015820),
    share 0x082875a786710365943a297329654a2956809267485561431012430 (packedPaletteRows 2 0x2b1013802),
    share 0x367a9521480189743421a36a89278720345959a7468941506362510 (packedPaletteRows 2 0xb1007802),
    share 0x348a4173950429876697584a79567089635256a2371081201621340 (packedPaletteRows 2 0xf040b802),
    share 0x088537626905a38672791859a72475a683404591376561241041320 (packedPaletteRows 1 0x15820),
    share 0x26309147a5028185697a768937435698746a1058a72561342024130 (packedPaletteRows 0 0x0),
    share 0x7320348527067a695a96387981a2658941a047a5891561423013420 (packedPaletteRows 0 0x0),
    share 0x8054783627147a43646a539a943632907a8163a5987961025125840 (packedPaletteRows 0 0x0),
    share 0x925a87a346797428337850618965a471685965149a2560312021430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_3136 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 3136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 3136] treecertify2576_3136 (by decide +kernel)

private def treecertify2576_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 24,
    reject 24,
    reject 3,
    reject 24,
    reject 3,
    reject 3,
    reject 3,
    reject 24,
    share 0x0682749942a32916575183507868375a7a60299a687564131014230 (packedPaletteRows 2 0x2b040d408),
    reject 24,
    share 0x942083663783015297a9952768574a763a485058976562141014320 (packedPaletteRows 1 0x15880),
    share 0x823079549a70128527166a2797468995846a3068935653141014320 (packedPaletteRows 3 0x46082a9005408),
    reject 3,
    reject 3,
    share 0x974802573a20467353a469974a565a493a987053961561212012340 (packedPaletteRows 2 0x232015820),
    reject 26,
    share 0x938087342a63091277a95a968a6245749638506875a652141014320 (packedPaletteRows 0 0x0),
    share 0x922608347a881298315775269a9645749a306856a97563141014320 (packedPaletteRows 1 0x1900),
    reject 3,
    reject 3,
    share 0x16a9873573489570a46582167398a4605482395a913032401261570 (packedPaletteRows 0 0x0),
    share 0x937642527438176481635a9373a895a790845656489560121012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x49572a9288439a73a6545061878a36641850978a765561232012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4114 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4114]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4114] treecertify2576_4114 (by decide +kernel)

private def treecertify2576_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 56,
    reject 64,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x6433a68549a0578a8197a4716724568596a31576398872021014320, (packedPaletteRows 5 0x134804a011ca0264403202)) [(0x415a0969385943756a8361a87724563786a43871a54672021041320, (packedPaletteRows 5 0x118021a404ca0224415208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7852903932701a685429a764821618a7756a9863547a81304413520, (packedPaletteRows 1 0xbc00)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    share 0x731984847a40b2a39846367b92ab618697a6758a6523012021430 (packedPaletteRows 1 0xf820),
    color 0x59a78262a8314507463749a55960165878a275919614203312840,
    color 0x7320484826943a968a5a935767857a96454916786513021012430,
    reject 3,
    reject 3,
    share 0x871035461b382a47546299b56758b46789bb4a516527031021430 (packedPaletteRows 0 0x0),
    color 0x160897374670a938385265197a55a294652814676542831012430,
    color 0x148035275aa764486397235a8a994768175284165636012012430,
    reject 3,
    reject 3,
    color 0x36894862145a038794a12576359a6478559417686527031012430],
    share 0x8a3460924933a605754317846956a8258a97697a215501021812340 (packedPaletteRows 2 0x23004f402),
    share 0xa394563567a8209234678a47975426a793486419835971021015320 (packedPaletteRows 2 0x2b0415802),
    reject 3,
    reject 3,
    share 0x82465922a51a386077968a418255a78909765465347971301341620 (packedPaletteRows 0 0x0),
    share 0x399814225787a3109a76492716865403a481468735a081502562390 (packedPaletteRows 3 0x1e200f0409802),
    share 0x63349728257589104543863a77498305a9769428561071201612530 (packedPaletteRows 2 0x1b1015802),
    share 0x34270595874986347a38329a686a35864a759625a48651012012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x90786a2248a571403a5783695846314a4657912976a481032512730 (packedPaletteRows 0 0x0),
    share 0x85697a873913a140645371a8652769632857283a574a61024042310 (packedPaletteRows 0 0x0),
    share 0x749409a28351764678432765aa53896857a115a6289563012012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x138497594a93706841a58a25797568567a4947a8219562031012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4116 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4116]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4116] treecertify2576_4116 (by decide +kernel)

private def treecertify2576_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    share 0x0a23746987514390a687979268168558a270891456a652431012430 (packedPaletteRows 1 0x15c00),
    share 0xa7420a897355672892638940a61748265897825a316564113013240 (packedPaletteRows 3 0x64027100f402),
    share 0x05a69148773298a68a3a30659345766854078597a41971221021830 (packedPaletteRows 1 0x9408),
    share 0x90649a376678a398a36430529347a158740625198477a5112215830 (packedPaletteRows 2 0x38011440),
    reject 10,
    share 0x975401972616532a88a36052974684875406a6947138421a3039120 (packedPaletteRows 0 0x0),
    share 0x68827a5952a0417383549469a5936a7604587a49862a93112012730 (packedPaletteRows 1 0x1840),
    share 0x893152472a532a8a397a6319895687780465568a914044201165230 (packedPaletteRows 2 0x1f100d802),
    share 0x7880921695a02633a68675a894653997a543325a471951201371260 (packedPaletteRows 1 0x15840),
    share 0x54634a68787a129968719523495a647584067219a68480201215730 (packedPaletteRows 2 0x17100b802),
    share 0x824a85176483a160949579745235a2940761586937a051203328140 (packedPaletteRows 0 0x0),
    share 0x2aa798651674209874385431a439a50854766795182943102126730 (packedPaletteRows 0 0x0),
    share 0x64851047a08912398277238564a98656a47936179a4972103364120 (packedPaletteRows 0 0x0),
    share 0x38229956a6948a767434102598a143568407a4976185a7132012630 (packedPaletteRows 0 0x0),
    share 0x3093468298a1567786a97250375a836754982598746564112012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4132 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4132]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4132] treecertify2576_4132 (by decide +kernel)

private def treecertify2576_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 48,
    reject 48,
    reject 3,
    reject 48,
    reject 36,
    reject 48,
    reject 48,
    reject 48,
    share 0x9420876a3872031a975a26928892577a8345905146a563141014320 (packedPaletteRows 2 0x2b1009408),
    share 0x084275968a393150252836a47796483896a039716a8564121014320 (packedPaletteRows 1 0x15480),
    reject 48,
    share 0x94330a662838697758275908297509584a36a517438562141014320 (packedPaletteRows 2 0x270049408),
    share 0x095182991a2387574a37680762a96a5074894387561563241041320 (packedPaletteRows 3 0x46402b0811402),
    share 0x9638972a53021597863706a459a6048637a5a513789562141014320 (packedPaletteRows 2 0x2b004d402),
    share 0x937205932680815677a389a526827a8764a39051396564141014320 (packedPaletteRows 1 0x13880),
    share 0x03474658a47581903953aa96797a84639a703791265652121012340 (packedPaletteRows 1 0x15880),
    reject 50,
    share 0x9234036837285267685a75068a97057a49387541836561241014320 (packedPaletteRows 2 0x271013802),
    share 0x92878393a2013597a26602aa5728095a67383571469564141014320 (packedPaletteRows 0 0x0),
    share 0x827982389301a67763290a29a258036a4597a571398564141014320 (packedPaletteRows 1 0x15802),
    share 0x374049569828a17648a632859759a39682704a41756562131012430 (packedPaletteRows 0 0x0),
    share 0xa9693487a8419254257506727a68867594a34831a69560121013420 (packedPaletteRows 0 0x0),
    share 0x59860376306412842a8749a4a297786543903814a96932151015820 (packedPaletteRows 0 0x0),
    share 0xa2893274648176363a867a575249389a507253712a9650141012340 (packedPaletteRows 0 0x0),
    share 0x4a04767390591628a25725a756989653a470341a879562131013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4144 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4144]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4144] treecertify2576_4144 (by decide +kernel)

private def treecertify2576_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    share 0x7520945458aa098334a168136499a66732958a63872932101612540 (packedPaletteRows 3 0x3e201f040b420),
    reject 32,
    share 0x923801a798736a328950a265765792746350a856871561441041320 (packedPaletteRows 1 0x15410),
    share 0x9848a4356068795a3147108392976a0792a48572456653121012430 (packedPaletteRows 2 0x2b0411408),
    reject 34,
    share 0x866093a35a2078694395758273134575984a602475a9a2141012630 (packedPaletteRows 2 0x231011820),
    share 0x974035978430967a5a184a58626a858a52947042769653121012430 (packedPaletteRows 1 0x13820),
    reject 34,
    share 0x92380a77a83629237190135a8a5967698520a758249564141014230 (packedPaletteRows 0 0x0),
    share 0x8329832a106a5747563a8053979368029a648754721561941041230 (packedPaletteRows 1 0x11880),
    share 0x473043678a20947589a8529675289a9175486096583652113013420 (packedPaletteRows 0 0x0),
    share 0x05759206909a7537824831a454a56864837290874a99a2161186250 (packedPaletteRows 0 0x0),
    share 0x3a94528979637463518813607a789578625a4972465560121012430 (packedPaletteRows 0 0x0),
    share 0x206345a7996a743851a918206786538972654a7a895654131012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4162 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4162]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4162] treecertify2576_4162 (by decide +kernel)

private def treecertify2576_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 60,
    share 0x374603928a758129872561569a98576374a81954837564021014320 (packedPaletteRows 7 0x1e200f04138029a0434a01a410d202),
    reject 68,
    share 0x874309a93249365817a54482576a697453679a618a9652012012340 (packedPaletteRows 1 0x11820),
    share 0x483205479267196418953978a36a956a78456547a81563021012430 (packedPaletteRows 1 0x15820),
    share 0x356820a69a471863534297846a265983927a78493a1941001712360 (packedPaletteRows 3 0x2d20168209402),
    share 0x97230a87683529a3496281a75857949a587645137a9561041041320 (packedPaletteRows 1 0x15820),
    share 0x89203734a9138537a19175628a597687495a4568a79562041014320 (packedPaletteRows 2 0x23100d402),
    share 0x94a26a73289801966a7258245a94968268041374356031705514720 (packedPaletteRows 0 0x0),
    share 0x839407334869186a17a4876a9535974a5768a697241652021012430 (packedPaletteRows 1 0x11802),
    share 0x849309447a2965a8137867635a568187594a561a249652012012430 (packedPaletteRows 2 0x1f1011802),
    share 0x6848a45975843106563392a747a269039278a269781031501712540 (packedPaletteRows 2 0x271005802),
    share 0x4929a61633047558a64325487a493258072a72358a1051601721640 (packedPaletteRows 2 0x23040f802),
    share 0x03a8592719a20847532287a59829a74795807598341561341041320 (packedPaletteRows 0 0x0),
    share 0x97349a2256131769543a762035974538561784845a7a61082082130 (packedPaletteRows 0 0x0),
    share 0xa51307a279421698825928a768372a6843757849651564031013420 (packedPaletteRows 0 0x0),
    share 0x897634936602859a587a25416475a964071824a3179071302124350 (packedPaletteRows 0 0x0),
    share 0x87148793a85264946734196722945a26758062a3198560351021340 (packedPaletteRows 0 0x0),
    share 0x9a8362794387566571416084975829a593878a23715564021012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4164 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4164]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4164] treecertify2576_4164 (by decide +kernel)

private def treecertify2576_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 56,
    reject 56,
    share 0x812705aa4329784656913068957a622496708a78912654331012430 (packedPaletteRows 3 0x4620268403410),
    share 0x03567839428847938976a712603695a0761921954a85641a2012430 (packedPaletteRows 1 0x7c00),
    reject 56,
    share 0x853042997098653265a713248a476475a390458a179971261081520 (packedPaletteRows 0 0x0),
    share 0x58a4396578037413746491a6846576583a203728a15600221125340 (packedPaletteRows 3 0x5700271011480),
    share 0x6a80384379197068425797312a64375692a38086a59901251251870 (packedPaletteRows 2 0x1b1009820),
    share 0x928209454328a167a617307a85959867a082178a546654331012430 (packedPaletteRows 3 0x4e202b040f802),
    share 0x946a09237248593a436a786053850154978a25a7649567112012430 (packedPaletteRows 2 0x2b2013820),
    reject 58,
    share 0x85603a2a306597324767312857a4598764a0468153a971241081620 (packedPaletteRows 1 0x11820),
    share 0x7643169a343078259a8a54721456386915705a17296910182256340 (packedPaletteRows 0 0x0),
    share 0x733a08225678463967594825a039a701564789a8956564112012430 (packedPaletteRows 0 0x0),
    share 0x35a0418978202795a4757a3684654692185068953a4892113063270 (packedPaletteRows 0 0x0),
    share 0xa55740368a972591248836745465682140793679a81072103196250 (packedPaletteRows 0 0x0),
    share 0x7381967a4a8245945a3425897456a63897102597a36590112026340 (packedPaletteRows 0 0x0),
    share 0x3691aa486537025398774298a65445987a602a74395970112254310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4168 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4168] treecertify2576_4168 (by decide +kernel)

private def treecertify2576_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 68,
    share 0x973206587a6829353218a58276924a48a7365954976561041014320 (packedPaletteRows 4 0x9c404e082a900f408),
    share 0x0182743653a97584736952098958a196801784a2965564312012430 (packedPaletteRows 2 0x2b0403402),
    share 0x04339569a63289a568257728aa8789a046357518436562141014320 (packedPaletteRows 2 0x2b100f802),
    share 0x8322048638996572756197279258476a539895a7316561041014320 (packedPaletteRows 3 0x5620230055402),
    share 0x832201779978a2a359885a2742964a568379956a341561041041320 (packedPaletteRows 3 0x560823004d402),
    share 0x842937356068723719590826a785073649859581437562141014320 (packedPaletteRows 4 0xac4056082b0049408),
    share 0x5a64972732889106a26488a918495390764a3565347041201317620 (packedPaletteRows 2 0xf100b820),
    share 0x93740a324858649a375a82536879636795485648217651012012430 (packedPaletteRows 2 0x270413802),
    share 0x3827a95465a7346895738a294645549031a8a428395891012012370 (packedPaletteRows 1 0xd880),
    share 0x8323089a247978567a26a959567a4a5683976593418561041014320 (packedPaletteRows 1 0x15880),
    share 0x8232071769826363a8958927495a49a385769537a41561041041320 (packedPaletteRows 1 0x11802),
    share 0x0379237288a906427a55718986a76458a390859134a561241041320 (packedPaletteRows 0 0x0),
    share 0x359409287a681735132866835743a96857429a71569562041014230 (packedPaletteRows 0 0x0),
    share 0x56375048376742a5879a39449a68639840a29425136082101126570 (packedPaletteRows 0 0x0),
    share 0x63845894580326591769a783a67995403726a471352062101214580 (packedPaletteRows 0 0x0),
    share 0x93a238745859727216965a827846687a305945a1837560141014320 (packedPaletteRows 0 0x0),
    share 0x17089453a89546971836a753a26787659a42a457219562031012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4176 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4176] treecertify2576_4176 (by decide +kernel)

private def treecertify2576_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 64,
    share 0x65709354233a68351a4762859498a780917463a8794982102462150 (packedPaletteRows 1 0xb408),
    share 0x0274316967649aa19579a850258a9750a8677831526653142023140 (packedPaletteRows 3 0x5608230051408),
    share 0x034429a6a776408915775689381552689a409a73582652113032410 (packedPaletteRows 2 0x230415802),
    reject 64,
    share 0x836792a70456598310728367125a928067452456a89654113032410 (packedPaletteRows 2 0x2b0407402),
    share 0x83920a57989217127a8a192057524808364597573a8564341014320 (packedPaletteRows 0 0x0),
    share 0x02736189364857589a4850792279a62950769764523654113023410 (packedPaletteRows 1 0x15802),
    share 0x83604629745938425897856217a65097846337451a9962101137420 (packedPaletteRows 2 0x2b0411802),
    share 0x793085264907648314a68395871a4359a860946875a652112032410 (packedPaletteRows 1 0xf820),
    reject 66,
    share 0x92302689736958a41857a0371a85095a486224685a9654113032410 (packedPaletteRows 1 0x13820),
    share 0x587034a425708539647872a914398a6a29845093164902161162570 (packedPaletteRows 0 0x0),
    share 0x3840913748a957765926508769a88574629a65a2843562113023410 (packedPaletteRows 0 0x0),
    share 0x4562789276549a1852816a73a1687348a069847a935560132032410 (packedPaletteRows 0 0x0),
    share 0x30137954076528a569186a7781a986a972405a29483654123023410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4288 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4288]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4288] treecertify2576_4288 (by decide +kernel)

private def treecertify2576_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x87209a43a296383759801375a93857a8745029547a8561241014230 (packedPaletteRows 0 0x0),
    share 0x08271518393a75495a3a90267746986a70859571648563241041320 (packedPaletteRows 0 0x0),
    share 0x4676938a273549593a11826a7456309a578492a8715752001142360 (packedPaletteRows 5 0x118804c1026009a8415402),
    share 0x832947736201957930a596248567a560438765738a1561241014320 (packedPaletteRows 1 0x11880),
    reject 3,
    share 0x02a96387528913931751a89027864563504a8758a76564241014320 (packedPaletteRows 1 0x7820),
    share 0x021963638281759736a795a028a579a0735635794a8564241014320 (packedPaletteRows 0 0x0),
    share 0x573852193a69749345146958a645a097836262843a1742001162350 (packedPaletteRows 0 0x0),
    share 0x8239a77369085a475860269a4259096357a89531847561241041320 (packedPaletteRows 1 0x11880),
    share 0xa6992724738069356435817892a47a8065426281479071301412630 (packedPaletteRows 2 0x17100b802),
    reject 3,
    share 0x7368171528045a4793205a398a89578a2096576a981562341041230 (packedPaletteRows 0 0x0),
    share 0x85163974687a3294a942a1862a49a06894574315786082501716520 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x1812653a05893785907a1264695a943076a883a7645562741041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4416 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4416]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4416] treecertify2576_4416 (by decide +kernel)

private def treecertify2576_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x78407a9368391467843750a84516952a93a067a5986562121012340 (packedPaletteRows 0 0x0),
    share 0x89564a43790418363a67875089159a6347259a5a274972121012680 (packedPaletteRows 2 0x30815820),
    share 0x93806927810825734257a2a96a42567a836490591a8561341041320 (packedPaletteRows 1 0x13880),
    share 0x920839634830715275a8965a3a837645a2786056491561241014230 (packedPaletteRows 1 0x13880),
    share 0x8340727258956a27963628905947a20695438758971561341014320 (packedPaletteRows 1 0x15820),
    reject 3,
    reject 3,
    share 0x792a64683530895a1739502168a29702a8945754768564131012430 (packedPaletteRows 0 0x0),
    share 0x64782647351739935a4a902461845a379a86155a987560212012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x58a94526269018317a6840379a852476831a45754369a0129375120 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4610 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4610]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4610] treecertify2576_4610 (by decide +kernel)

private def treecertify2576_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9763a22831740a564286982149aa598260985757436061301471320 (packedPaletteRows 0 0x0),
    share 0x09a34795a37859641a38581063968a728065648a917562421012430 (packedPaletteRows 2 0xf200f840),
    share 0x9180a4456a04375978523176a37698968a406a48725562132021430 (packedPaletteRows 2 0x1f0413802),
    share 0x4602946a7337a984563527814847a58650737831569a31201512640 (packedPaletteRows 1 0x13880),
    share 0x087239459795a3172852106899a687748065834a617566341014320 (packedPaletteRows 2 0x2b1015820),
    reject 3,
    reject 3,
    share 0x210862759380453a473a5a8721995746a9678078a95563142012340 (packedPaletteRows 0 0x0),
    share 0x813024953a0879546897a8261a5673968a702745a19564132012430 (packedPaletteRows 0 0x0),
    share 0x1225378742a58363914970568a68948a6752785a691560341012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x65878746492a0373a94069152975a6915867285137a561342021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4612 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4612]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4612] treecertify2576_4612 (by decide +kernel)

private def treecertify2576_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x850789369a5a67484926564173a7697a53408234a28941201321560 (packedPaletteRows 1 0x15840),
    share 0x03278a942646793558a7675038995a8970468965412651312012430 (packedPaletteRows 2 0x2b1015802),
    share 0x0518349a7643a9786782505639a57689104a8417629562312021430 (packedPaletteRows 1 0x13880),
    share 0x83028a3951549732a57721409a4667398a454769518951261068320 (packedPaletteRows 1 0x1900),
    share 0x052a8993a486756731519380a76a768029458927416564321012430 (packedPaletteRows 1 0x15900),
    reject 3,
    reject 3,
    share 0x74306287254a1973983a52a86019a50819a64557489561632012430 (packedPaletteRows 0 0x0),
    share 0xa66509281a03718937a59762854674815a93978524a841302235160 (packedPaletteRows 0 0x0),
    share 0x174a2664399a85925473a57288977650a4198947316560213013420 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x30626548189473943680a576159a485a2079871a452562731012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4616 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4616]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4616] treecertify2576_4616 (by decide +kernel)

private def treecertify2576_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8750a1396a013745a596987234863974368a103976a961252028150 (packedPaletteRows 0 0x0),
    share 0x987024473604783a69585926454a697a95802365817651312012340 (packedPaletteRows 1 0x13802),
    share 0x870a544965514963689731a2438a697380a53426789931202a27610 (packedPaletteRows 2 0x2b200b840),
    share 0x92305aa37608317276829654a7957456893065934a8561241014320 (packedPaletteRows 2 0x2b1011840),
    share 0x839048326997257830257697a568673a40584596731561241014320 (packedPaletteRows 2 0x231011802),
    share 0x923091760835a236787596aa482948a6379065a3841561241041320 (packedPaletteRows 1 0x13802),
    share 0x8298938730752679a0a72854695a73a05489a541396561241041320 (packedPaletteRows 1 0x11802),
    share 0x65502838760649a2a39816a544a573794358208a413932171017260 (packedPaletteRows 0 0x0),
    share 0x843825625774697a493a82519678718045964563917560213013420 (packedPaletteRows 0 0x0),
    share 0x0563a88950241669581039a471937604a83539467a2981272327610 (packedPaletteRows 0 0x0),
    share 0x256936455418a7734498a357a359a8432067837a261980121012650 (packedPaletteRows 0 0x0),
    share 0x205a97360897425873768a9625917698451084a1365561423013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4640 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4640]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4640] treecertify2576_4640 (by decide +kernel)

private def treecertify2576_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x829076239a93a63712876350aa83450a75426959271564141014230 (packedPaletteRows 1 0x11880),
    share 0x02356a69a383279a1277982062869a70893a8379461564141014320 (packedPaletteRows 1 0x15820),
    share 0x479301213489a685472a587466450856973156a8729791302251340 (packedPaletteRows 1 0xd802),
    share 0x9240a763588957376a9890278526079643858546317561241014320 (packedPaletteRows 2 0x2b1013802),
    share 0x497a5235891a04673961234641872064a957827496a071503362510 (packedPaletteRows 2 0x2b2011802),
    share 0x6a7839473265376a1a4061557649204538974583a79901021524360 (packedPaletteRows 1 0x11900),
    share 0x928a23a801761782505672a8672573504a68a576381564341014320 (packedPaletteRows 3 0x4e20270413802),
    share 0x35406867858732732a5017396893a6a4629085a7958562141014230 (packedPaletteRows 0 0x0),
    share 0x170956426a837595262891a948a67894306585a1397563241014320 (packedPaletteRows 0 0x0),
    share 0x76a9038a43279316889631a357465a2798401728594602051415230 (packedPaletteRows 0 0x0),
    share 0x329aa7688732835279125a6289456475309845a3897560141014320 (packedPaletteRows 0 0x0),
    share 0x8026357889326719505967a287a69a574038736a451564121014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_4672 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 4672]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 4672] treecertify2576_4672 (by decide +kernel)

private def treecertify2576_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x770a283954548162a958946314637a632980478639a932151017250 (packedPaletteRows 0 0x0),
    share 0x8304726a38a5974597a926481a59817415908374365892106613720 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5122 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5122]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5122] treecertify2576_5122 (by decide +kernel)

private def treecertify2576_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x58701367a1a892434375a06987292a5678509a89651562341021340 (packedPaletteRows 0 0x0),
    share 0x370826a54280543965a9876a36a957a986702798415564112012430 (packedPaletteRows 0 0x0),
    share 0x837926873249a6439a82759166514750a378916738a560142012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5124 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5124]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5124] treecertify2576_5124 (by decide +kernel)

private def treecertify2576_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x42085965a78074a347863712965165965741a02a498561332012430 (packedPaletteRows 0 0x0),
    share 0x44a79139788a6204a937586346450852a961582761a612103357240 (packedPaletteRows 0 0x0),
    share 0x77238a4a68a91389537529746546a3601548354268a960112052370 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5128 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5128]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5128] treecertify2576_5128 (by decide +kernel)

private def treecertify2576_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x74398285696418037851457969376a0a67459145a78561232012430 (packedPaletteRows 0 0x0),
    share 0x75a63734697504825a95a326814989607a4193a8216081402216750 (packedPaletteRows 0 0x0),
    share 0x5674253784398623689a9754a7628430a57698713a4560121014320 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5136 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5136] treecertify2576_5136 (by decide +kernel)

private def treecertify2576_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7809563a8958013453479a6284678a64a25793a4791932101216580 (packedPaletteRows 0 0x0),
    share 0x64648573425398763a27965938a7379051488597243580112012460 (packedPaletteRows 0 0x0),
    share 0x970a483a5781345278529034695267395a8438a5691932161016720 (packedPaletteRows 0 0x0),
    share 0x669139549a8706754578a36829657025843945a8312a82101372460 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5152 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5152]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5152] treecertify2576_5152 (by decide +kernel)

private def treecertify2576_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x3a30764792852685239085391649a39a84506751876562141014230 (packedPaletteRows 0 0x0),
    share 0x6a954853a67209597682431724a8305684a9849135a082101316520 (packedPaletteRows 0 0x0),
    share 0x77159339648a93482514826426a386a049536481759382001561720 (packedPaletteRows 0 0x0),
    share 0x336767928a259251a825a76786494a538079a549831560141014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_5184 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 5184]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 5184] treecertify2576_5184 (by decide +kernel)

private def treecertify2576_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6146 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 6146]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 6146] treecertify2576_6146 (by decide +kernel)

private def treecertify2576_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6176 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 6176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 6176] treecertify2576_6176 (by decide +kernel)

private def treecertify2576_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_6208 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 6208]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 6208] treecertify2576_6208 (by decide +kernel)

private def treecertify2576_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576_7168 : Classical.choose (branch_form_goal 0 4 [2060, 2576, 7168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2576, 7168] treecertify2576_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 0 5 [2060, 2576]) := by
  apply from_cover_form_goal 0 4 [2060, 2576] [3104, 3136, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4640, 4672, 5122, 5124, 5128, 5136, 5152, 5184, 6146, 6176, 6208, 7168] [2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 4, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [2060, 2576] [3104, 3136, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4416, 4610, 4612, 4616, 4640, 4672, 5122, 5124, 5128, 5136, 5152, 5184, 6146, 6176, 6208, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 3104])).mp certify2576_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 3136])).mp certify2576_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4114])).mp certify2576_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4116])).mp certify2576_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4132])).mp certify2576_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4144])).mp certify2576_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4162])).mp certify2576_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4164])).mp certify2576_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4168])).mp certify2576_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4176])).mp certify2576_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4288])).mp certify2576_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4416])).mp certify2576_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4610])).mp certify2576_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4612])).mp certify2576_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4616])).mp certify2576_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4640])).mp certify2576_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 4672])).mp certify2576_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5122])).mp certify2576_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5124])).mp certify2576_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5128])).mp certify2576_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5136])).mp certify2576_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5152])).mp certify2576_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 5184])).mp certify2576_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 6146])).mp certify2576_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 6176])).mp certify2576_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 6208])).mp certify2576_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2576, 7168])).mp certify2576_7168 ht

private def treecertify2624_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    reject 8,
    reject 24,
    reject 24,
    reject 5,
    reject 24,
    reject 5,
    reject 5,
    reject 5,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 28,
    color 0x076219a80395237746985a35a87495672808a7595621341041230,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x860739427541981564879a47a98509286438a3529421301163270,
    reject 5],
    shareMany (0x2789aa731460538a4559214876298757382619857a6560431021340, (packedPaletteRows 9 0x158802c10160086804d20898a04c481a2109048)) [(0x12638496aa90578a957521846984a6759183853172a560432021340, (packedPaletteRows 4 0x2a1034c01e440d202)), (0x48138283995076972a71a56287956aa69583a567419560231014320, (packedPaletteRows 7 0x26202b00514088a010c881e2107102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9874a2753349a83675a643829a19587584606598271041012215730, (packedPaletteRows 6 0x27100d802aa042442122047048)) [(0x0a29135784201986556947a83765395784608719652681432027130, (packedPaletteRows 6 0xe9015440aa045500920909042)), (0x4520838a5923193a6837946a5763948674506a91572a51102428130, (packedPaletteRows 5 0x98025a043c8226180d042))] [exclude, exclude, exclude, reject 8, exclude, exclude, exclude, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x798036912468585a908473a3a619239a8065a345629561214043210, (packedPaletteRows 4 0x7c403e00a24111202)) [(0x049256a17876276a9594a30358197a309526a926748561314043210, (packedPaletteRows 6 0x22880530088a04430220895042)), (0x39705452a612824879a3470a7965832a67952751398561841013240, (packedPaletteRows 6 0xf10134806a2004412a090d042))] [exclude, exclude, exclude, reject 5, exclude, reject 36, exclude, reject 48, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a7922371306475383028597a6453a09a78514589a6561142042130, (packedPaletteRows 5 0x154806a04348226240d108)) [(0x84702678397a91584207a658331596a695407152689561342012430, (packedPaletteRows 5 0x13820aa023c822a2085090)), (0x8730527a83a9639174052938a98a37a496108752786561142042130, (packedPaletteRows 2 0x1a840d220))] [reject 5, exclude, exclude, exclude, reject 32, exclude, reject 32, exclude, exclude, exclude, exclude, color 0x8734529069517610a679536893a0659a724741585642231014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46a2738947968521610594a87748a5a682939783516560321013240, (packedPaletteRows 7 0x26082700434106a0454882a4045102)) [(0x0396385265942784a487503a179158a78956a168279561423013240, (packedPaletteRows 6 0x2b0047402991054809a240d108)), (0x3762847839a5a5319105a39678a567647a289827514560421014230, (packedPaletteRows 6 0x2b04138021a0834a01a440d202))] [reject 5, exclude, exclude, color 0x87382361568478930975369a65745972865127945610241041230, exclude, exclude, color 0x7636a487582869574a1096724567843152934a189810032214360, color 0x4938a74287528765054629867a9a5693775349185610231014320, exclude, exclude, color 0x067153806371a685279a344a587465890a8917565621342042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42032a698a67587696749158a645835719409157842751032142360, (packedPaletteRows 8 0xac404e008a9011404a9401c480e2055084)) [(0x72a32689454a956784689170a4568a07361551389720a1032152340, (packedPaletteRows 7 0x4e08130205480a98034a02a4047120)), (0xa4532289775a65a98068415975648607341a7138962941032162350, (packedPaletteRows 5 0xf8022a402508128047120))] [exclude, reject 5, exclude, reject 5, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0692747235083591884596278469876453a0a418567561321014320, (packedPaletteRows 8 0xac0135082a805328099024c808a2115102)) [(0x0673a987538623a165280a948629a945308687139a4561421014320, (packedPaletteRows 7 0x4e201a804f30099403c881e410f204)), (0x0183467a960575826875941947a8496587a0a451796562231014320, (packedPaletteRows 6 0x2b005130089011c480e2087102))] [reject 5, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 5,
    reject 5,
    shareMany (0x8790754398426a520a83651a81926524a09737256a9561143023410, (packedPaletteRows 7 0x460823004f4207a041d009a4095108)) [(0x87608295394357a206158799832aa4267083372946a561145032410, (packedPaletteRows 6 0x23004f408aa0234881a4115204)), (0x078962a738a8594452a06936427a285a90173791258561143032140, (packedPaletteRows 6 0x2b040f4206a0444820e4053108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    shareMany (0x812192a6274758aa08795626798536578a94754a691560341041320, (packedPaletteRows 6 0x2710158108c010d200a4107204)) [(0x847165287a94538306a9147a8973294a786517a6298560321041230, (packedPaletteRows 3 0x4e08128103402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x654584293187a3849957a2601267390967345874653791021316420 (packedPaletteRows 5 0x11880ac102d202a840b408),
    share 0xa48a3578960a74a19095674186975483675a1839652562231012340 (packedPaletteRows 4 0x7c1006042b0043402),
    share 0x63289a7481727195a596a180246545096a37a586394081032256310 (packedPaletteRows 3 0x3e080e9015402),
    share 0x0989476a786525163840927a57496a4730853478516561231014320 (packedPaletteRows 3 0x4d08268087402),
    share 0x53244987817a74694285603a963567092451716289a061038512730 (packedPaletteRows 4 0x5c402e008e9015408),
    share 0x4868740596a86535610a3727965332a7549823a7189951021321460 (packedPaletteRows 3 0x260813004f408),
    share 0x02a7654a08984367514896269827876a3950348795a561321041320 (packedPaletteRows 3 0x5620270405480),
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    share 0x783647919208a5321208473a6659a706a85179a7965561432024130 (packedPaletteRows 0 0x0),
    share 0xa274945146083879a36972569a358475a961192567a560132021430 (packedPaletteRows 0 0x0),
    share 0x0429a381918748575a302693576483519a64546a3286a1702243170 (packedPaletteRows 0 0x0),
    reject 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_3328 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 3328]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 3328] treecertify2624_3328 (by decide +kernel)

private def treecertify2624_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 24,
    reject 24,
    reject 12,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 28,
    share 0x049a137a6528982673475920a9845773905a4865a74652131041320 (packedPaletteRows 2 0x230415480),
    reject 26,
    reject 26,
    reject 26,
    share 0x046328979a258a817679405a295a4643576098568a9562131014320 (packedPaletteRows 1 0x11820),
    reject 30,
    share 0x9280654970182768128794653465792a45879074296653131014230 (packedPaletteRows 2 0x2b1015820),
    share 0x0585a37367471858197a569434962364308a5286a42932101216870 (packedPaletteRows 0 0x0),
    share 0x078542637617836a18a59064746593782a594389a35932101412860 (packedPaletteRows 0 0x0),
    share 0x89a543a79613823a197436598435a79682405a42675560121014230 (packedPaletteRows 0 0x0),
    share 0x7a05267a401823268982549a787a69936785a058937564131014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4114 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4114]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4114] treecertify2624_4114 (by decide +kernel)

private def treecertify2624_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 56,
    reject 64,
    reject 36,
    reject 60,
    reject 68,
    shareMany (0x4a38067274915792585912876976488456931853964563021014320, (packedPaletteRows 6 0x2b8015480aa1055022a804d208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x874203437a541599568a92764a16528796728328965561031012340 (packedPaletteRows 3 0x46202a900f420),
    share 0x3819062762957384935a75a8316a5998456128467a9651042012430 (packedPaletteRows 2 0x2b1011420),
    share 0x27168294952a61763479806458a6730a51879387a52051304432160 (packedPaletteRows 1 0xb480),
    share 0x3689507634765a423825814a6296a8a247358a19327571001421360 (packedPaletteRows 2 0x27200f440),
    share 0x47204385a86921936a71569a26a975945678a587314562031014320 (packedPaletteRows 5 0x98809c1056009e900f420),
    share 0x62829543a75a97847a164390218982a303846957346031501615720 (packedPaletteRows 2 0x1b100f820),
    share 0x4790247782a8594a5143096a31785aa569081962875563231012430 (packedPaletteRows 2 0x2b0409802),
    share 0x9a8a472682545695431095a36591878304a7724a918071206612450 (packedPaletteRows 2 0xf1007802),
    share 0x42870a538542a2967378a6251a428676498a6531974561031014320 (packedPaletteRows 1 0x13820),
    share 0x36a97344664834258a8910576523690957a379a5123051201721460 (packedPaletteRows 0 0x0),
    share 0x259061832472639287417a5967649a9a57846741358568031041320 (packedPaletteRows 3 0x56202b0415802),
    share 0x2493051483781a965a87785462376a95946a7172869561032024130 (packedPaletteRows 0 0x0),
    share 0x4672301698491833a55786a4935647a391578795a235a1002276140 (packedPaletteRows 0 0x0),
    share 0x6a5970a3442168653428765317968a42579a247935a351003127460 (packedPaletteRows 0 0x0),
    share 0x7412a67848965a539881753063a8976549a74256719560231012430 (packedPaletteRows 0 0x0),
    share 0xa4028274975366571a8957a148a76962958312835a6563041012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4116 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4116]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4116] treecertify2624_4116 (by decide +kernel)

private def treecertify2624_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    share 0x9370396784a8175a2950a8367681a968290521574a9564124014230 (packedPaletteRows 2 0xe8807408),
    reject 16,
    share 0x0739a3627640881631794853a483295864708569712945221015630 (packedPaletteRows 3 0x56202b004f408),
    reject 10,
    reject 10,
    share 0x87a5912659303623a84093746385795604789647a85742112085130 (packedPaletteRows 0 0x0),
    reject 10,
    reject 18,
    share 0x0485a3789530a35486913427a7963475648048627959a2112012830 (packedPaletteRows 1 0xd810),
    share 0x61a472975843486897a84750a135a169085276563a9062103315240 (packedPaletteRows 0 0x0),
    share 0x2594783a86737693a599a23186315a4605877912a56560142012430 (packedPaletteRows 0 0x0),
    share 0x6a8085441791542a356072a394869279a8643915748952103368120 (packedPaletteRows 0 0x0),
    share 0x21a357581341a874a83a20679453980874655a97824076102625130 (packedPaletteRows 0 0x0),
    share 0xa982383947365768a3a8947056715957068149a5716561224014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4132 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4132]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4132] treecertify2624_4132 (by decide +kernel)

private def treecertify2624_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 48,
    reject 48,
    reject 12,
    reject 48,
    reject 36,
    reject 48,
    reject 48,
    reject 48,
    reject 48,
    share 0x834092742959748658a0648357a95686a0975716329652113013240 (packedPaletteRows 2 0x230055408),
    reject 48,
    reject 72,
    share 0x0358462a77165789a92a04849872a645803784713a5562131014320 (packedPaletteRows 2 0xe9013408),
    reject 50,
    share 0x0845629894a7a034783a62754915486875a02357a68653112012340 (packedPaletteRows 0 0x0),
    reject 50,
    reject 50,
    reject 74,
    share 0x91201568a0a218269a6853947568849a26507293854653143043210 (packedPaletteRows 2 0x27100f802),
    share 0x058583036a761787459a74259429657824906391a46942131612850 (packedPaletteRows 0 0x0),
    share 0x0a65032578719829774a63046892790a653836854a9942131186520 (packedPaletteRows 0 0x0),
    share 0x36792981a2485925a45837a4a917584620798273596650113043210 (packedPaletteRows 0 0x0),
    share 0x732a68974019686a709842a289546320a8979a21876564131012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4144 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4144]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4144] treecertify2624_4144 (by decide +kernel)

private def treecertify2624_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 40,
    share 0x872943486a09951a34031a567a97580687a52975968562131014230 (packedPaletteRows 3 0x46081e900d404),
    reject 34,
    reject 34,
    reject 34,
    reject 34,
    reject 42,
    share 0x2477848297066591280146a93965a80a69528798a45563131014230 (packedPaletteRows 1 0x15820),
    share 0x96a72a63748785281742139a5835924530a96738956650141013420 (packedPaletteRows 0 0x0),
    share 0x597072648a27a98146a1357893689584a3625063584932141016270 (packedPaletteRows 0 0x0),
    share 0x7539608674a383917471a5862a85475a93486043629082101215370 (packedPaletteRows 0 0x0),
    share 0xa2136378279565182906784a385a76749068a589451564231014230 (packedPaletteRows 0 0x0),
    share 0x60a5325987637935883674a913897a9a42786072a95564121014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4162 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4162]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4162] treecertify2624_4162 (by decide +kernel)

private def treecertify2624_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 52,
    reject 36,
    reject 60,
    shareMany (0x983184534a9978a56730765a1428a55367946714938562021014320, (packedPaletteRows 4 0xac103e00a2840f220)) [(0x963884537a9176758a30948514276953a497147693a562021014320, (packedPaletteRows 5 0x154806a105488224103202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 68,
    share 0x29105a88a45642397a2a80291366297886194765374741503361520 (packedPaletteRows 1 0x9480),
    share 0x0468327785310997a84518294a69a57956102935687651342012340 (packedPaletteRows 3 0x56202b0055420),
    share 0x2a48024783a852651799576a2492a77965389768314561031014320 (packedPaletteRows 4 0xae001d202a8415402),
    share 0x1a78049432553896a96387a015876a1a29852891564653724014230 (packedPaletteRows 3 0x5700032015402),
    shareMany (0x602a31454357395768a79036298a749586a454a2981471201621530, (packedPaletteRows 3 0x46041b004f410)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x39493287a189a523680697351756a3a75694178526a564021014230 (packedPaletteRows 4 0xac103504268113402),
    share 0x623a8052498326937148a697512752688793a056374091401415320 (packedPaletteRows 1 0xd820),
    share 0x8a46753236749894382a90184265467609155689a17051302217340 (packedPaletteRows 1 0xf900),
    share 0x2376093476258398a17985a633762925a967a589412561041012430 (packedPaletteRows 2 0x230415802),
    share 0x87a54673286a976532503a964932852905787958231031401412760 (packedPaletteRows 0 0x0),
    share 0x9237891548a7417838652034aa49560546975437619071203625180 (packedPaletteRows 1 0xd810),
    share 0x42178294569a95162a0845713679a55206a9789a426563831014230 (packedPaletteRows 1 0x1810),
    share 0x2978a439836597641a5378104a947561a8257669785561023013240 (packedPaletteRows 0 0x0),
    share 0x489a3257236105179245184768a396786953356a789560241013240 (packedPaletteRows 0 0x0),
    share 0x27560319584981a85760943a2347a55a97688412765481032627130 (packedPaletteRows 0 0x0),
    share 0x5a6498135976967a3371804a2a49512467852463a89751023024610 (packedPaletteRows 0 0x0),
    share 0x7315868a5972a5124804739a6463a58a93753729681562041013240 (packedPaletteRows 0 0x0),
    share 0x76a82859429627593483107a636a78a852199276415561034014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4164 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4164]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4164] treecertify2624_4164 (by decide +kernel)

private def treecertify2624_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 52,
    reject 36,
    reject 56,
    reject 56,
    reject 56,
    reject 56,
    share 0x025843aa8728943749591a6230865790561779186a5564132012430 (packedPaletteRows 2 0x2b1005402),
    reject 56,
    reject 56,
    reject 80,
    share 0x579731865a49a62789208a7614653826a0956a59184800231125370 (packedPaletteRows 2 0x131009820),
    reject 58,
    share 0x06828549245a67712634a7298058977065815791a86653134014320 (packedPaletteRows 2 0x271015810),
    reject 58,
    reject 58,
    reject 82,
    share 0x9a87662944985431276520a18654079835644587369a81231057320 (packedPaletteRows 1 0x13820),
    share 0xa267082374a158953164857960269a098357a17549a561234014320 (packedPaletteRows 0 0x0),
    share 0x3796a237594406148275a9276a584675a8918916453560213013420 (packedPaletteRows 0 0x0),
    share 0x714908aa536628a73879542062870516798a3849571562134014320 (packedPaletteRows 0 0x0),
    share 0x0243591658636a78297a2084356451789a467849a15841203375120 (packedPaletteRows 0 0x0),
    share 0x3542a98a51767286564718209479a6947835179835a560231014320 (packedPaletteRows 0 0x0),
    share 0x108274758159624a9a08236717969a6430757563a89563241013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4168 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4168] treecertify2624_4168 (by decide +kernel)

private def treecertify2624_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 36,
    shareMany (0x923809aa486165157328475297a54954978a47698a1563021014320, (packedPaletteRows 6 0x2b10054086a0134a0064411208)) [(0x9438853376479aa51720a9483785632a96852491a87560121014230, (packedPaletteRows 5 0x138206a4025021a440d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 60,
    reject 68,
    share 0x83570499423968236a89163a7674a34a826795785a4561021014230 (packedPaletteRows 1 0x15404),
    share 0x274309a87531626a8249375414697aa26958912685a561083013240 (packedPaletteRows 3 0x56081e840f402),
    share 0x27190435639528486757a8629289895746a13986a15651043013420 (packedPaletteRows 4 0xac4016081e900f402),
    share 0x983602a27481565938a7452a649845379a863475891561021014320 (packedPaletteRows 2 0x1f100f402),
    share 0x834a0587927812a5391724876a9598643a75457169a562031014320 (packedPaletteRows 4 0xac8046009a8107402),
    share 0x92304a459a787581681726a694a547a836951765934563021014320 (packedPaletteRows 4 0xac4015200a8405408),
    share 0x9376048a7546a38523987139649a752a65897449275561021014230 (packedPaletteRows 1 0x15880),
    share 0x04a6572895428a72a19798025287a994708a9815374563131014320 (packedPaletteRows 0 0x0),
    share 0x4a6850753698379853a14a987546738649103974216071202214350 (packedPaletteRows 0 0x0),
    share 0x89491077356a81753561294a2865589a2760627a598061304342710 (packedPaletteRows 2 0x231005802),
    share 0x73304a697936a58120458a99647565a9403748795a6562121014320 (packedPaletteRows 2 0x1f0411802),
    share 0x744386873905851690a7492985a6069547383951786562121014320 (packedPaletteRows 3 0x56201f0415802),
    share 0x35787239465a686892421a937278514810a75646a58561093013420 (packedPaletteRows 0 0x0),
    share 0x65a4026248713595887196a8a47973859a649743a85563021014320 (packedPaletteRows 0 0x0),
    share 0x674092a8798454a13609457346577386952a85127a3982101516240 (packedPaletteRows 0 0x0),
    share 0x73448a725a398561a8579422867539a56870941367a560121014320 (packedPaletteRows 0 0x0),
    share 0x60a5837a22368517987529a26a4779465a309381756564191014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4176 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4176] treecertify2624_4176 (by decide +kernel)

private def treecertify2624_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 20,
    reject 12,
    reject 14,
    reject 14,
    reject 14,
    reject 22,
    share 0x8646582a589753971042376a894a357608452715a49793112042130 (packedPaletteRows 2 0x30211802),
    reject 14,
    share 0x8aa980197434286759a519372647164a6857203769a062103231840 (packedPaletteRows 0 0x0),
    share 0x2a6319a358736985694837a529178a4508764871529560142021430 (packedPaletteRows 0 0x0),
    share 0x6a8540797571a35690824365a49a284986713281649961203312750 (packedPaletteRows 0 0x0),
    share 0x3a261956a2545879364930a82415a9078645864a971057102821730 (packedPaletteRows 0 0x0),
    share 0x9245a6233964a918343827a065369a6708458a45179657112082130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4228 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4228]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4228] treecertify2624_4228 (by decide +kernel)

private def treecertify2624_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    reject 76,
    reject 52,
    reject 54,
    reject 54,
    reject 54,
    reject 78,
    share 0x84303896376a57921054798416a5978540367965432652112024310 (packedPaletteRows 2 0x2b0411802),
    reject 54,
    share 0x598031a8636429347286849054a5687295436a314579a2171071280 (packedPaletteRows 0 0x0),
    share 0x578096162474239730a2468436a9683590a7341a789932151081520 (packedPaletteRows 0 0x0),
    share 0x3771994649a3a45282654078247658a6723926a1378650181021340 (packedPaletteRows 0 0x0),
    share 0x7089a9832a3793261a79568614783684a9708732654564112024310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4240 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4240]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4240] treecertify2624_4240 (by decide +kernel)

private def treecertify2624_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 64,
    reject 60,
    reject 64,
    reject 64,
    reject 64,
    share 0x06937a245a70821961847596373689896a70952148a564231014230 (packedPaletteRows 3 0x56082aa00d402),
    reject 88,
    share 0x07429a4a29588316776059298a574356709a6597314561321014320 (packedPaletteRows 2 0x230415500),
    reject 64,
    reject 64,
    reject 66,
    share 0x0874a18746768192523590a84563795980769621357653142023140 (packedPaletteRows 2 0x2b2013802),
    reject 90,
    share 0x057a4689a5958231972048698426476380593849715561231014320 (packedPaletteRows 1 0x15900),
    reject 66,
    reject 66,
    share 0x144308972a529537a786543a187659a9265780a8719562631014230 (packedPaletteRows 0 0x0),
    share 0x14725939a86a87316597412624894760589a938a456560321014320 (packedPaletteRows 0 0x0),
    share 0x46073028a92a8419736428557893857649306a93841342151157a20 (packedPaletteRows 0 0x0),
    share 0x17869895483427a69317a587a43948257a90925a174560231041230 (packedPaletteRows 0 0x0),
    share 0x701346a85a278658093756456a98915870a2382169a654123023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4288 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4288]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4288] treecertify2624_4288 (by decide +kernel)

private def treecertify2624_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 36,
    reject 36,
    reject 44,
    reject 36,
    reject 38,
    reject 38,
    reject 38,
    reject 46,
    reject 46,
    reject 38,
    share 0x3a83476593728a2764515683a972a54569708228a47560191021430 (packedPaletteRows 0 0x0),
    share 0x0578633984632149a579806414a69587a429534257a9a2101178260 (packedPaletteRows 0 0x0),
    share 0x467076198527a783903218a963a256938a604789a35652141031420 (packedPaletteRows 0 0x0),
    share 0x29a7361889045a79307318a567856295647a8286479654131021430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4354 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4354]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4354] treecertify2624_4354 (by decide +kernel)

private def treecertify2624_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x86a208a19578123926a965237a824a9313894053764031507765120 (packedPaletteRows 2 0x131009408),
    share 0x0846955736960478a133217a85978a5827601924786652431012430 (packedPaletteRows 3 0x56202b0055420),
    share 0x217392653732a8496850a8173a5379859674784a156569041041230 (packedPaletteRows 3 0x16200b0405802),
    share 0x9613428a24a5875365708a3942a976956172728a146461004752130 (packedPaletteRows 2 0x231013802),
    share 0x27839156658249a571a375908a48632a896487192a6563041041230 (packedPaletteRows 3 0x16081e880f408),
    share 0x3447822a5672a9a9713529804168a95305364a57643061901315720 (packedPaletteRows 0 0x0),
    share 0x437604856a289769a385a792461654489170a195738071302215360 (packedPaletteRows 3 0x4620130409802),
    share 0x4597a139822457a8362078a95794362a587482759a6561031041230 (packedPaletteRows 2 0x130409802),
    share 0x47a9065827967a6458259a643298438245707345281051301312760 (packedPaletteRows 0 0x0),
    share 0x279426795a768537a306894516843945286a48915a7561031014230 (packedPaletteRows 2 0xb0405802),
    share 0x4591436578a43924527a6035856a890871a9a891724031602726150 (packedPaletteRows 1 0x11802),
    share 0x5448269a67a714358196938720a7a93515867492485861032052130 (packedPaletteRows 0 0x0),
    share 0x27998243a58639a837546780961a459867157a53612561042012340 (packedPaletteRows 0 0x0),
    share 0x587319859167a23482903578a346756a317497a82464a1002269150 (packedPaletteRows 0 0x0),
    share 0x67769a89951a5a1822806534934576a35847493182a851002247160 (packedPaletteRows 0 0x0),
    share 0x83a1657a3652489767043918a9358a5987261786295562041041230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4356 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4356]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4356] treecertify2624_4356 (by decide +kernel)

private def treecertify2624_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 60,
    reject 60,
    reject 60,
    reject 84,
    reject 60,
    reject 62,
    reject 62,
    reject 62,
    reject 86,
    share 0x475342698a749568a012987a4546a07915362893615763102152340 (packedPaletteRows 1 0x11802),
    reject 62,
    share 0x564423a59737a868a297108549345698a012763981a072103164250 (packedPaletteRows 0 0x0),
    share 0x26343a58a6875365928579421456a8971036731869a9a0112024350 (packedPaletteRows 0 0x0),
    share 0x766597583aa521a4831890475456802a9416472839a942103163250 (packedPaletteRows 0 0x0),
    share 0x05948274769a48276a19308454658a5792165638a17672103153240 (packedPaletteRows 0 0x0),
    share 0x26793584620978a53a45087164655384a7194197582870132124360 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4360 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4360]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4360] treecertify2624_4360 (by decide +kernel)

private def treecertify2624_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x03296a67a42105759288592a1a85769465873047396561431014320 (packedPaletteRows 2 0xe9011408),
    share 0x81206a47390952a58729745817459aa48690945187a562331014230 (packedPaletteRows 2 0x2b0403440),
    share 0x875a83a4363647639716241a846550a2894712a9785472001152360 (packedPaletteRows 2 0x271013420),
    share 0x0925a47842687595371a6084768286503a74a437615561231014320 (packedPaletteRows 6 0x2b00534809a204d02268087402),
    share 0x0627399a980738745546829a572679a8356084156a7562131041320 (packedPaletteRows 1 0x9802),
    share 0x031916a56894038753289a1546a458485a2690498a6562321041230 (packedPaletteRows 2 0x2b100f820),
    share 0x02679283173802786a3a749622a864386a909431a78564191041320 (packedPaletteRows 0 0x0),
    share 0x4a857316879583a362924a5715463046a27878391a6672001124350 (packedPaletteRows 2 0x131009802),
    share 0x02754898a5a902963759418862a743a67850348195a561231014320 (packedPaletteRows 0 0x0),
    share 0x37943a89570375219046a78a65780a48693548936a1561221014320 (packedPaletteRows 0 0x0),
    share 0x73215843a975382a9509637845a69840715a59a1682061402724130 (packedPaletteRows 1 0xf802),
    share 0x4378133572950187695096873685930a16984528764561242042130 (packedPaletteRows 0 0x0),
    share 0x7514356a82a129a9862a341347a8908645375394768482001617920 (packedPaletteRows 0 0x0),
    share 0x95762315384a537a97024984a982a38095468461573082101471520 (packedPaletteRows 0 0x0),
    share 0x108375699a53372598741066587403a68749a397165564221041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4368 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4368]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4368] treecertify2624_4368 (by decide +kernel)

private def treecertify2624_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 68,
    reject 68,
    reject 92,
    share 0x463986954871037a902578689a75075369843857469561221014320 (packedPaletteRows 3 0x56202b004d408),
    reject 68,
    reject 70,
    reject 70,
    reject 94,
    share 0x0245422869697598a786402857927350a8699476815561331014320 (packedPaletteRows 1 0x15802),
    reject 70,
    reject 70,
    share 0x5864a739687061a23063187294729a89a053741934a932151428560 (packedPaletteRows 0 0x0),
    share 0x24886459137904657a53829376984397a5869382567650112023410 (packedPaletteRows 0 0x0),
    share 0xa63847717509739409a6538928a60152a86751869a2652143032140 (packedPaletteRows 0 0x0),
    share 0x285a36799804a2809157a267936586745a9357a4968654112023410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4384 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4384]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4384] treecertify2624_4384 (by decide +kernel)

private def treecertify2624_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8259a5743a78326984017395a9847aa482597679428561031014230 (packedPaletteRows 2 0xa900d420),
    share 0x074987652917926831835a4073a658908a568752469564231014230 (packedPaletteRows 4 0xac4056082b004f408),
    share 0x49827857691a162a3705162944566a593478853617aa92031048320 (packedPaletteRows 3 0x2600a68407402),
    share 0x08389a645918a5762927a012654a7a8036951743598564321014320 (packedPaletteRows 3 0x5608228411408),
    share 0x8349a6479285265205a8617a28799753a68465174a9561031014320 (packedPaletteRows 5 0xf8808c011d201e8087402),
    share 0x042789957698a23751862a489754364a8970643a189561231041320 (packedPaletteRows 1 0x15420),
    share 0x041758a8796583a5645960371637a87842609a9a418562321014230 (packedPaletteRows 1 0x15880),
    share 0x9538366748857319540a17396874937496851465278562021014230 (packedPaletteRows 3 0x56202b0413802),
    share 0xa6757153499127a3981042a7654665807a49493a825941302265310 (packedPaletteRows 1 0x11810),
    share 0x834059274aa59521797280aa7849065897347483a15561321014320 (packedPaletteRows 1 0x11820),
    share 0x72883139745a574a60972435a297293081659145238031604652170 (packedPaletteRows 1 0x15810),
    share 0x9538497893138674017265a865a77a4396586431589562021014320 (packedPaletteRows 2 0x270415802),
    share 0x749837375418a5281209a56738a5494619a57886a24561032024130 (packedPaletteRows 0 0x0),
    share 0x42a43937981518576a1568297286685740398564a97560231014320 (packedPaletteRows 0 0x0),
    share 0x65970a83154773436a78492794364389a160a486135081202265170 (packedPaletteRows 0 0x0),
    share 0x35879369479475246078a317864a6a408935532a689082101156270 (packedPaletteRows 0 0x0),
    share 0x65373928169861a1a8924572a59779465830835a496564021014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4416 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4416]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4416] treecertify2624_4416 (by decide +kernel)

private def treecertify2624_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa82456593281a667258317a08294a87979451656374760103413520 (packedPaletteRows 3 0x1640271015820),
    share 0x74a683386913976352152980a6764580a7529497581052401124360 (packedPaletteRows 1 0x15900),
    share 0x0564377896a6923215878051a94a278a45309697a54562131014320 (packedPaletteRows 1 0x9900),
    share 0x7408763a946251653596348a2439a885a173401a947931202827160 (packedPaletteRows 2 0x2b100b810),
    share 0x934083274a593527a08597361a64987a5280944967a561821014230 (packedPaletteRows 0 0x0),
    share 0x9308577481633578a406a3571a43957a546028482a9562121014230 (packedPaletteRows 1 0x13820),
    share 0x9383728902a347a853054917684a79a97054284768a561251041230 (packedPaletteRows 1 0x13820),
    share 0x296754987a74063419a863215a37254a2859675698a560131012430 (packedPaletteRows 0 0x0),
    share 0x635492395471024630789a6314a8768276a495678949a2151018230 (packedPaletteRows 0 0x0),
    share 0x5a04761a72a5364896534198748956897234a08639a972131081250 (packedPaletteRows 0 0x0),
    share 0x852a236530477896396175a82a79866a478950746535a0121391420 (packedPaletteRows 0 0x0),
    share 0x0837376284696a14970984a154a927976a8032985a6562131012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4610 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4610]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4610] treecertify2624_4610 (by decide +kernel)

private def treecertify2624_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x277a5964a29638532868941072a38527083a9567453081401314620 (packedPaletteRows 2 0x2b200b820),
    share 0x4593718134642a27a867805a6946458097515a97832091302251340 (packedPaletteRows 1 0x15802),
    share 0x9703623847857a719640a8695618a3a950874a89561562142012430 (packedPaletteRows 2 0x271015802),
    share 0x78029334a664755745a648213428633a786086715a9a31201512740 (packedPaletteRows 1 0x13880),
    share 0x97024a7439753617880653a195869a9580271852694652431014230 (packedPaletteRows 2 0x2b0415802),
    share 0xa5370847974562a3949261387739a6856340539162a081201421570 (packedPaletteRows 1 0xd820),
    share 0x0753384a93057981a831749a6a597898275064a8915562421014230 (packedPaletteRows 0 0x0),
    share 0x150236476897826827470495a61893a5879053a5918563241013240 (packedPaletteRows 0 0x0),
    share 0x299a37a3526759856948a27317186a40687547a5816560142012430 (packedPaletteRows 0 0x0),
    share 0x2546755368893a3a867a40129a46970a91589482153081302126570 (packedPaletteRows 0 0x0),
    share 0x5789a647630526935a8054317984172768197468392301023124650 (packedPaletteRows 0 0x0),
    share 0x697a2487459385a4317254a697485a1658709a36278560312012340 (packedPaletteRows 0 0x0),
    share 0x0a76625a91287568440a98371845968370a518235a6563241013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4612 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4612]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4612] treecertify2624_4612 (by decide +kernel)

private def treecertify2624_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x670869398782344391252364a17a7974356a8048a799a1251016820 (packedPaletteRows 1 0x1900),
    share 0x0734899325537481a65284106975a8368095769821a6514a2012340 (packedPaletteRows 1 0x13880),
    share 0xa96759854378a152a836517296459760a348132a894400241126350 (packedPaletteRows 2 0x231007802),
    share 0x605a204358893724804617a2989474a6905339a6418981251316520 (packedPaletteRows 2 0x2b200d880),
    share 0xa6193a647589328655890617a5468a7035929528714700231124360 (packedPaletteRows 2 0x131015802),
    share 0x258145479a354978a568903712717029685a379a642081603326410 (packedPaletteRows 1 0x5820),
    share 0x948627850276621a510a829577a97590a8368567914563431014320 (packedPaletteRows 2 0x270415802),
    share 0x74293867a90845981371065a29456a89a0365726578563412012340 (packedPaletteRows 0 0x0),
    share 0x123a466839790485a478592136584582769a9471856560231012430 (packedPaletteRows 0 0x0),
    share 0x83046947266758147705a3928a29947830611895a46562315013420 (packedPaletteRows 0 0x0),
    share 0xa967098a85129675a7a6489324565314798043172a5051302234160 (packedPaletteRows 0 0x0),
    share 0x2a979546386a893457169820a527418a7965687a143560123031420 (packedPaletteRows 0 0x0),
    share 0x8093475971289261418256a077a504753a8965a8793563241013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4616 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4616]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4616] treecertify2624_4616 (by decide +kernel)

private def treecertify2624_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8390a867433859751629645034953605462a984971a562121014230 (packedPaletteRows 2 0x231011820),
    share 0x0a3982987461027296552a6782674887a93087396a4564131014320 (packedPaletteRows 0 0x0),
    share 0x78405692372a84842a9162a07876094a81656a41359561393013420 (packedPaletteRows 1 0xf802),
    share 0x849a2157a44389673975364a684539601a58658371a031202562140 (packedPaletteRows 1 0xf880),
    share 0x8320959467a86571392750a7a9650584a7963746891561421014320 (packedPaletteRows 2 0x230415802),
    share 0x0a78169aa7352743952069845726968570a46395a47563121041320 (packedPaletteRows 1 0x11900),
    share 0x045798a435077318a7985a2a694848a936508975314562121014320 (packedPaletteRows 0 0x0),
    share 0xa43092673578a2951a7856403478560294a56764819562131014230 (packedPaletteRows 0 0x0),
    share 0x43a82959631807714513a298957a908546373a57698702041a15420 (packedPaletteRows 0 0x0),
    share 0x566498477a359836a370615a8376405139783729584051202124960 (packedPaletteRows 0 0x0),
    share 0x72343798a15215862846597467a865a8473084a5761560231014320 (packedPaletteRows 0 0x0),
    share 0x0a2975a681523958709486228a67935840676874395564131014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4624 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4624]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4624] treecertify2624_4624 (by decide +kernel)

private def treecertify2624_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x94407637a56358389089a34157638aa542906758a76562121014230 (packedPaletteRows 1 0x11810),
    share 0x2761234a3971a6654986a0753a968429137454a8792830105452160 (packedPaletteRows 2 0xb1013810),
    share 0x09325a9847627358647658209698738069a1837945a561214014320 (packedPaletteRows 1 0x15880),
    share 0x499346657a7803758045816869250387469a3815a97562121014320 (packedPaletteRows 1 0x9802),
    share 0x784a36849a07265301785a994576054928a669a8214562131014230 (packedPaletteRows 2 0x2b200f802),
    share 0x790261498a426585834a67947536627935a03a46591951231071280 (packedPaletteRows 2 0x3200f802),
    share 0x047869a2270829585194367a876942697a80986421a563131014230 (packedPaletteRows 0 0x0),
    share 0x34082647a895725938064a3176759878a5602917465562131014230 (packedPaletteRows 0 0x0),
    share 0x2943a895837306879567a12a6725345679a8671a589560121014320 (packedPaletteRows 0 0x0),
    share 0x496574a53216718a4019783987a4869037457658392081202325610 (packedPaletteRows 0 0x0),
    share 0x32569a6871828726749350aa84952a5479688492a61560131014230 (packedPaletteRows 0 0x0),
    share 0xa26865737394753281a79048975a4290a8639a82415590161412670 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4640 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4640]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4640] treecertify2624_4640 (by decide +kernel)

private def treecertify2624_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x68034a95729a32a985a641807496538032746948763901251761250 (packedPaletteRows 1 0x15810),
    share 0x0784279379053281a65a83719a5498968a70186a524564231014230 (packedPaletteRows 0 0x0),
    share 0x850316737a48367825064923a7a56438a0574a85791942121051820 (packedPaletteRows 1 0x15802),
    share 0x95038179847328a35a492674672537568a407438a95561621041320 (packedPaletteRows 2 0x32013820),
    share 0x780936a9624524a504127a84758986a7405334a8519951231017620 (packedPaletteRows 1 0xf802),
    share 0x276497920885a13903a8756a6857086a52747845291561431014230 (packedPaletteRows 1 0x5820),
    share 0x859279760a4275820a95846a2469046a5837948a751563131041320 (packedPaletteRows 0 0x0),
    share 0x43801a57a93837516982753047a3950657918a89276561242042130 (packedPaletteRows 0 0x0),
    share 0x6583157354064683974a5322a84732a64978a496781780121021650 (packedPaletteRows 0 0x0),
    share 0x6708299481a75835097134a4a15973a480963a84752951262062810 (packedPaletteRows 0 0x0),
    share 0x65937378a534a578307149642863a7946082281654a960121421530 (packedPaletteRows 0 0x0),
    share 0x5410749865735492567830a679a332a764894896371860121321450 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4736 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4736]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4736] treecertify2624_4736 (by decide +kernel)

private def treecertify2624_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x72463895059265318908a3417849a64a706825945a6561231014230 (packedPaletteRows 2 0x1f1015820),
    share 0x093a825162939573618395a0438574809a27741a856564271041230 (packedPaletteRows 1 0x15820),
    share 0x84759a8520676597856a89412645479368103164297701032214350 (packedPaletteRows 2 0x271011802),
    share 0x0584473872a932a179a520887495a97058649486317561231014320 (packedPaletteRows 0 0x0),
    share 0x76406354a75857649268713348965917a340918534a0a1202312560 (packedPaletteRows 1 0xf802),
    share 0x075639a806a893283417596659a828a94750942685a561421014230 (packedPaletteRows 1 0x15820),
    share 0x0573984a93684328396570a374a6a6905874948a651562121041230 (packedPaletteRows 0 0x0),
    share 0x4381a52709a387539906a387437658789061a5a8752561242042130 (packedPaletteRows 0 0x0),
    share 0x98a225736308a71935869128a67534a56987136587a560421014320 (packedPaletteRows 0 0x0),
    share 0x9a84631a2038857a567291473619859647304678953301042256810 (packedPaletteRows 0 0x0),
    share 0x7578a743929315426093418894155430987a3468275081602256710 (packedPaletteRows 0 0x0),
    share 0x85371579089526320897a646742a038694758367951564121041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_4864 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 4864]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 4864] treecertify2624_4864 (by decide +kernel)

private def treecertify2624_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa6247a7329360185319578a929435a495187a374356590126064120 (packedPaletteRows 0 0x0),
    share 0x5656783845763a8a40a319246493a88a40723547298932101215760 (packedPaletteRows 0 0x0),
    share 0x0603694182573752459871a06478a67902538485793952141381260 (packedPaletteRows 0 0x0),
    share 0x936a864743916581221547a099758a7a915648764535a0123037620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5122 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5122]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5122] treecertify2624_5122 (by decide +kernel)

private def treecertify2624_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x39a82435478179469137a56023867a9551867462549541002862130 (packedPaletteRows 0 0x0),
    share 0x4173894a68376989a6492a3156572a405876971a548560251012430 (packedPaletteRows 0 0x0),
    share 0x383024958609677386859743a7659a7a259047a2581562114014230 (packedPaletteRows 0 0x0),
    share 0xa2860754793667834a528134994a525971205279a86031308125740 (packedPaletteRows 0 0x0),
    share 0x1a519746364a74a98489765031749557196a6583271560223031240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5124 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5124]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5124] treecertify2624_5124 (by decide +kernel)

private def treecertify2624_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x46805295630a47478a3289764514a97359a8602976a563112012340 (packedPaletteRows 0 0x0),
    share 0x47475869a4180795612953267395376a59488a39641560221013420 (packedPaletteRows 0 0x0),
    share 0xa4a671345991384685892074354608791a26796852a651203327140 (packedPaletteRows 0 0x0),
    share 0x945861457136345890782a9466456a70291586792a3a51203372140 (packedPaletteRows 0 0x0),
    share 0xa68175982473a637997540a82546403a198684692a1093102261370 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5128 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5128]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5128] treecertify2624_5128 (by decide +kernel)

private def treecertify2624_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x4430a28735a79275298874a0398a65098746a561589562131014230 (packedPaletteRows 0 0x0),
    share 0x541a637489892a4587a9643376455a7026989628715692001157240 (packedPaletteRows 0 0x0),
    share 0x6465a1467529841a3798a129874359308a742375946081302276510 (packedPaletteRows 0 0x0),
    share 0xa668732538299257352986a2497a493567808931a54560141041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5136 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5136] treecertify2624_5136 (by decide +kernel)

private def treecertify2624_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x980325375a73625345809a4174879564278a93a4896942101618250 (packedPaletteRows 0 0x0),
    share 0x3845a2265937847536a73949836a794085615427968680112012530 (packedPaletteRows 0 0x0),
    share 0x365a42978a93437072a341848962768054a93951876982151016520 (packedPaletteRows 0 0x0),
    share 0x68876342456974554a928033954a73a958619526a37a80112012640 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5152 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5152]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5152] treecertify2624_5152 (by decide +kernel)

private def treecertify2624_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x474016a7688935719983254a68a537694751a089a57561232024130 (packedPaletteRows 0 0x0),
    share 0x39a59829540768a1783261572a653654a8978417369560421013420 (packedPaletteRows 0 0x0),
    share 0x5a786287340595a40163a783a19608752a696278415561234014230 (packedPaletteRows 0 0x0),
    share 0x85a970a825172684a52613969a3796753840854916770204114a820 (packedPaletteRows 0 0x0),
    share 0x2754a738a2958272841956a49a286758493084a9357560131014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5184 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5184]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5184] treecertify2624_5184 (by decide +kernel)

private def treecertify2624_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7754838962073a627039164854589383a264974619a9621510a1250 (packedPaletteRows 0 0x0),
    share 0x6574a1739836819763605a467982a02947384328517382105425160 (packedPaletteRows 0 0x0),
    share 0x565a3893824a45706a217394792678a049653861954932171061820 (packedPaletteRows 0 0x0),
    share 0x576a74293664837867543a29a657a38954105342189380112025160 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5248 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5248]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5248] treecertify2624_5248 (by decide +kernel)

private def treecertify2624_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x53867391a30887a514072a69398a350197a64868975561242042130 (packedPaletteRows 0 0x0),
    share 0x2738653a286738a5746a1528729a45308967a791538560141041320 (packedPaletteRows 0 0x0),
    share 0x657894177412a92257396a485a63a86439506391a58081302256170 (packedPaletteRows 0 0x0),
    share 0x78634531a26389154917a6275649967538402a34978491002285310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_5376 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 5376]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 5376] treecertify2624_5376 (by decide +kernel)

private def treecertify2624_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_6146 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 6146]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 6146] treecertify2624_6146 (by decide +kernel)

private def treecertify2624_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_6160 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 6160]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 6160] treecertify2624_6160 (by decide +kernel)

private def treecertify2624_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_6176 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 6176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 6176] treecertify2624_6176 (by decide +kernel)

private def treecertify2624_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_6272 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 6272]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 6272] treecertify2624_6272 (by decide +kernel)

private def treecertify2624_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_6400 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 6400]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 6400] treecertify2624_6400 (by decide +kernel)

private def treecertify2624_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624_7168 : Classical.choose (branch_form_goal 0 4 [2060, 2624, 7168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2624, 7168] treecertify2624_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624 : Classical.choose (branch_form_goal 0 5 [2060, 2624]) := by
  apply from_cover_form_goal 0 4 [2060, 2624] [3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6160, 6176, 6272, 6400, 7168] [2, 2, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [2060, 2624] [3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6160, 6176, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 3328])).mp certify2624_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4114])).mp certify2624_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4116])).mp certify2624_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4132])).mp certify2624_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4144])).mp certify2624_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4162])).mp certify2624_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4164])).mp certify2624_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4168])).mp certify2624_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4176])).mp certify2624_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4228])).mp certify2624_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4240])).mp certify2624_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4288])).mp certify2624_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4354])).mp certify2624_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4356])).mp certify2624_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4360])).mp certify2624_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4368])).mp certify2624_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4384])).mp certify2624_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4416])).mp certify2624_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4610])).mp certify2624_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4612])).mp certify2624_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4616])).mp certify2624_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4624])).mp certify2624_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4640])).mp certify2624_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4736])).mp certify2624_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 4864])).mp certify2624_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5122])).mp certify2624_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5124])).mp certify2624_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5128])).mp certify2624_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5136])).mp certify2624_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5152])).mp certify2624_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5184])).mp certify2624_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5248])).mp certify2624_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 5376])).mp certify2624_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 6146])).mp certify2624_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 6160])).mp certify2624_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 6176])).mp certify2624_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 6272])).mp certify2624_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 6400])).mp certify2624_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2624, 7168])).mp certify2624_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [2060] [2562, 2576, 2624])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2562])).mp certify2562 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2624])).mp certify2624 ht
