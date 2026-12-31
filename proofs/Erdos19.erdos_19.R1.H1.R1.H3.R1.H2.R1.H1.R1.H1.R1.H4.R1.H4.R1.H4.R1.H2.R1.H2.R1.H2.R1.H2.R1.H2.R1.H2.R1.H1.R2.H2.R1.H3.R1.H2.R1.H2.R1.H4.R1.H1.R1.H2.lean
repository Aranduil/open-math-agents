import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x345b4092376a8a5ba8ab6043519a81416b7236b86012025153240, (packedPaletteRows 14 0x1f10078084a402508268103084982454052a024ed0076043ac025220e908)) [(0x0b3a724733846a1956951407b849a5778968269a5612521014230, (packedPaletteRows 19 0x5f002b4017500ba405d082e8111402a9104c8422404709098283412219006c1036045ac02d210a890))] [exclude, reject 63, exclude, color 0x863a4029247073a2b1b3697b71567a8094b6a56521534014230, reject 63, exclude, exclude, reject 63, reject 63, reject 0, reject 0, color 0x86439032b4b87674853746997154a9302987b56112526013240, exclude, exclude, reject 63, exclude, reject 63, reject 63, reject 63, exclude, reject 63, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude, color 0x09942743835564a585a0479a835439a8728a36a112021713250, reject 63, reject 63, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude],
    shareMany (0x295b784a3398a073ab107854b661906a948b126a5631254014230, (packedPaletteRows 15 0x16800b10134206a042500a2280f120888444410e120305046802b009d600ea02)) [(0x0473295b6243a865a718ab370989a7085b9812745631254014230, (packedPaletteRows 16 0xbc0125401a840341099801c88262813104182854109a0616d00a608428425404a902)), (0x537789016b481a29b40345b68a465687286512b9a921093236140, (packedPaletteRows 18 0x1710174803a101d009e600f22009083c80a62113104b8423b4029900ec10760102c0294056910))] [color 0x924a007684564376a8345a2793196756a2189b5128035129630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x746280a33419b8b9502379b8aa78b78598b74651312a4024130, exclude, exclude, color 0x037a841075818594735ba72465ba242a41b388992109323b150, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843710586547671ab295a367ba2452a84376894bab06123013850, (packedPaletteRows 15 0x250826821740899085c4202209309068240c0c0a0286c8026042ac0054052902)) [(0x7b30925478b238473a19803b9813b56476251974a061052612530, (packedPaletteRows 14 0x1f100f808ba8045202e804922028884421260908d00a6404302298054a02)), (0x2896a034847aba3629139b68a8b71768a9b712845601234014230, (packedPaletteRows 14 0xb10034106901044126084f01446802b2015810ac0255802a808d210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4b658057793068a932948b5328979b50a425665131216024130, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, color 0x328654a7693793a1b9834643b757468b5194749021052716530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x076479518b828453963a2078849366a79132a796a912531021580, (packedPaletteRows 18 0x308174807a103d02124409210490134210a0907014b68023022d804ab00a5015a502d210a902)) [(0x016673549522807986a54863943b58a40b3852474912731071260, (packedPaletteRows 17 0x178021a805504068055210b9011c4116109505098245c10aa061501266045300a94056908))] [exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x039824634a7a89b6a2490b8a78936b9a87b9656131214024130, exclude, color 0x8a30976865415b7535840795467ab6362798a90124032142350, color 0x025686177a870a45834a7947323a40138a45249512631021670, reject 64, reject 64, exclude, exclude, exclude, color 0x015869a237593b1783406546318059637482549212467078210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6281543674aa9084753052a849539820756968b7ba12134026130, (packedPaletteRows 13 0xd8806c043d200a804322099012c122a0847030b6405b041d8116a10)) [(0x76a59438ab9b4014b93052a79883b52075627a849812134025130, (packedPaletteRows 18 0x1b800ba007c203e021aa00d4806a1035020a804322059015c502a1097050b8211c0c158214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0985325a54746431767480a8a6433065a268367112127035240, color 0x42563481737939817306b9485a8952878796256012154024130, color 0x49809566a7537a35437a205165692894843a9b0121087132850, exclude, reject 64, reject 64, exclude, exclude, exclude, color 0x417a3a8495a8ab720895173362985476798ba69012031521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0285aa30b747546b873ba468194568ba713762859612023153240, (packedPaletteRows 13 0x18106a102c882a2815120888254408e120f04846404b00914212a02)) [(0x62b07a38b4915478463849067b456871553762819012023153240, (packedPaletteRows 16 0x6e0055402a600b202a8a054482a2215104a8811c24221092c80a6085300a54214a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x59a3081a413289465b59026b8a6473a46b21809132051263450, color 0x7a689290637b338560536819b456578a82b57901120231b7260, exclude, color 0x0877526aa938939483a906545657189628357641120231572a0, exclude, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, color 0x326b6b49537a884958a3416456a985148a259500120231a3260, exclude, exclude, color 0x798402ab684232a98687092a13b896ab56473a011301737b420, color 0x04523907a69826597a58b42615b689463a8b787213034154320, color 0x3609648ba5982a94545023b48b5746253694880112013236910, exclude, color 0xba09a38876267a930864a1b4658b171342789942120431632a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81405a597363a6928327358a6938557464786129b601012a27130, (packedPaletteRows 12 0x8c404d08124055108a8822440920849012b64023022d804aa02)) [(0xa2956178328482ba456379a287169037475439619301512047580, (packedPaletteRows 18 0x2b40158804c2056022b00574206a081500ae4417120684824121a060d014b6405b02118056a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x024a7450368376389139478936564715748969b821052612530, color 0x5260384745a1638a54356896a715a778a6231b7102028134250, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, color 0x426713479b83aa78b8624685745647924687b0b301012926130, exclude, color 0xb32519367966a944972aba473b57b3175384606201016453120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0x0274853b138984ab8736470ba9b4a1276a256a716921063123840, (packedPaletteRows 14 0x2f01054205a01248826281110488813c2126090b04238092b401d900ec08)) [(0x0672164893ba83586745370629741a5b9818257b3912043521840, (packedPaletteRows 10 0x2b08134806a043500ae2095050a821240c1d9014c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0357819a4a483b78474b0a2298b697b8a167956123291021340, exclude, exclude, color 0x24688a2791b7097b630b9468a4830781a3b6765113246031240, color 0x085b74923978646856104299472b186563a9759312053213840, reject 64, reject 64, color 0x49703462951097892517364683abab803687956821247013240, exclude, color 0x0743a4a165095a629368547a764837608951a56121275023140, exclude, exclude, color 0x0a82b37395678ab545607a1147ab756b9265356412123013240, exclude, exclude, color 0x08668a368724295154a0293941b5ba56579b829321043516740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab38584995a17262a7273689721b646753487ab10601043513420, (packedPaletteRows 17 0x17c009c4056102b01134806a105d041a440b14058902c4216204509098421b20258112c02)) [(0x02581a34367a2974ab6805424b9575647b41786a9731012625130, (packedPaletteRows 11 0x1500a24417202789054122e084d030b809534025810ac02)), (0x21b85a43b929573a7ba723896798b467574819ab0601042512430, (packedPaletteRows 14 0xb00474201a080d0222440b12058842c40aa1217084682454050d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x2189035ba9b68493a42688a391564765284a1b4301052612530, exclude, exclude, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa68984b79205358945320a6774a380a4919256785612136024130, (packedPaletteRows 17 0x17880ac2056009a900d4207a0424841e2111104b8485c210a090901276401b042d8116c02)) [(0x2b48167933086725972406a3a584b074848179655631516024130, (packedPaletteRows 19 0x5f000b08058082c015d402e90174209a0855022e805122099085442260a0704898184c05259014c02)), (0x87b01692a36243252749058a6a2b55746b517a43a041013537120, (packedPaletteRows 15 0x47002310078408c0446009e900f408b9014c212e0857012b6405b04258112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b6a359a97a359b43976b0228493704a27b6565141216024130, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a8735904a5146b49a203679815382794757482a0812031215430, (packedPaletteRows 8 0x6c4036022e841540889101c480a1217030)) [(0x086773b039a1b4548a26738b91b852a46759458aa512051216430, (packedPaletteRows 11 0x6040e900d20278a03c481e210f102284824210a0a05012)), (0x6985036b5481b4a5982036798139a2549757452ab712031216430, (packedPaletteRows 9 0x11a006c403602026015220790154480a120f042))] [reject 0, reject 0, exclude, exclude, color 0x890b34b545aa9b4867036298135a67b5548baa9212031215430, exclude, exclude, exclude, exclude, color 0x06ab6a537b8424873234078967539a6556b7aba112014245130, exclude, color 0xa60939754a1543456036871975a2489574569b6212031219430, reject 64, reject 64, exclude, color 0x95b30b64a9148b4a96328712367a846564a29a7012031216430, exclude, exclude, exclude, color 0x867431aa59240784602847a9a45807891896556321513023140, exclude, exclude, color 0x03437b9a956239b579a032646753a96b6ba7478121012524130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b4a51338549824a667b24a089ba806512867535631217023140, (packedPaletteRows 14 0x2f4015900aa803d201e840d410b9105c80a62115104a8811c211a0a09048)) [(0x89421637356078679ba95b0462b457ab12ab59435b14213023760, (packedPaletteRows 16 0x8d001e200308118108c014d202a820d220a9080c48062055090784254142e0915030)), (0x3174405a6a3078568b8249356a215a6709ba2741b681213023780, (packedPaletteRows 9 0x78029a012c8812240910848824c40a21213042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa410359489b642b537098634931ab564726a8b917b2105261a530, (packedPaletteRows 11 0x56802310075008a402502128057220088844211a0917030)) [(0x0b94153b38929a85a46305494a685564776159b8ab21012826130, (packedPaletteRows 12 0xd001e201f0057480ba1025021e804d21079013c409a1205042)), (0x82193a947b6048a86b486a59b1459605795ab2615632123013240, (packedPaletteRows 12 0x7c4006102301118027a405d02064407102484804142e0909030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19698731ab09378543620b7924ab80a48782b4a55652135024130, (packedPaletteRows 12 0xbc200e00a2a0094109a044d009a600d22049083480aa1205048)) [(0x014896423a70b89a2576ba8484a5b58b073b51496921917075120, (packedPaletteRows 8 0xac205c88262107090384214142a0845030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x243848a907687937062953a56978a0689a65465131214024130, color 0x3b1741ba49a75a880762453984575a25a371b56021382032140, exclude, color 0x49181748a06683932569479a3b5837276953836052176025140, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0681467a9382a2793045689437496a721956856351215024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07641aa389a532962743058a8563457464617829b891012527130, (packedPaletteRows 8 0xd0016041e90074207a042440aa1093048)) [(0x07589729a836b54a1436570947135605aa5631423621912042870, (packedPaletteRows 13 0x158027a102502266017220a90144502e241310898813421220857030)), (0x9b60a478932942982743058a867ba57461a876b90b31012527130, (packedPaletteRows 11 0x4e022e9017420ba080d00aa600d22058820c408e0905012))] [reject 0, reject 0, exclude, exclude, exclude, color 0x04b819a9bb832654630599a84356476214a9886231012a24130, exclude, color 0x029bb74573638149380a646791a86b679a2b48a112023439210, exclude, exclude, exclude, color 0x2a64b396879983a849a2b7698b57461b2864740031012726130, reject 64, reject 64, exclude, color 0x4891053b973a46909625828356b89a6512a4b06321014542130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x32478613059697856407593686975a5184589a120a12043123460,
    color 0x019869a34a573732585243069a4786a6547469187821012a24130,
    color 0x02685173a93894a478425306a98a665475a149287431012925130,
    color 0x0378915847368aa27324a05646a97564724167586a91012524130,
    color 0xa3642047859182987a805a9743674195653296717921063135240,
    color 0x528870a1545617391403968796a847964437a295a912023435210,
    color 0x738a905443606787392495673a5a43898a02a7586511216024130,
    color 0x3162703994a08675a48a457396429a760a9761526551213023140,
    color 0x8599178242174aa485306a4589a39067126a39576513265031240,
    color 0x732694619858a5a738318a92459a3574626a59141001072426730,
    reject 64,
    reject 64,
    color 0xa7950236641304254a98275a1347a185870687548311623097620,
    color 0x2757802aa63684396531987a14a39567449817a29a01052412530,
    color 0x026734a5987a3038418963755a4787950895426a6512126014230,
    color 0x2a408163279683755764093a4a8259758157a9820631016542130,
    color 0x9332204a86258179480758642a6a89443a946573a511697073120,
    color 0x23983a4086a758a839107a239695a467554217680761042512430,
    color 0x049615937362a7825424058a6758456474817a56a931012826130,
    color 0x8a4551609356976404273a852648a7a893782946a012013923150,
    color 0x5a088921496539566387054a725a847622736419a011023437150,
    color 0x89a04853a42335462743069a9675a67457529a680a11012627130,
    color 0x570923479a386568393814079a459a3764525846a012021617230,
    color 0x43645029a78357865a08a765135467819297a1849a12023134250,
    color 0x1462706458907847a9573468293a5356083a914296a1218023170,
    color 0x34a228949a768573136504a979a5147586519a875601236014230,
    color 0x765725943083419a60a3751834517a089932a8648912426065210,
    color 0x426991167208a58687a4025398357075651872497534132049130,
    color 0xa847159533906738809436a5734a6094714576825621218024130,
    color 0x0a18a579887492462473069a4653a67455217968a031012925130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 2084] tree2084 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 63,
    reject 63,
    shareMany (0x2845609897ba77813632746b497a8b84913642586a10312032170, (packedPaletteRows 11 0x2e800b100b30059102c8412091504246402b08158116a02)) [(0x19358076346b426139a57384654a7457687245197920a21015230, (packedPaletteRows 17 0x134809a044500aa4217140888154241a0911042a8185404ad9016c2036045b00a14414a02))] [exclude, reject 63, exclude, exclude, reject 63, reject 63, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 63, exclude, reject 63, reject 63, color 0x3755697b439b27b38687489463456b18245796a021821015230, reject 63, reject 63, color 0x6827795ba7385b342056397281659512364b8a5101423016470, exclude, reject 63, reject 63, exclude, exclude, color 0x4357086a84341953a8b9675698968562b457a86210a12072130, reject 63, reject 63, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude],
    shareSome 0x796ab0358925734a982b7456456639758b8762391510142062340 (packedPaletteRows 16 0xad003e08229009408a9801c882a421520208825c40960844c8046104300ad4410a02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 64, color 0x63b5809b78938463aa94b456a38956792a5b815210142062340, exclude, exclude, color 0x327a065891576597a895445694378618a694776012032421350, reject 64, reject 64, exclude, exclude, exclude, exclude, color 0x6238049b1a429a52829a136a8353a9484637589150651061420, exclude, color 0x598a6759487028a739471456309548a32184517012132425360, color 0x38ba6a0ab25446394128543802847325b89a686110635952a10, exclude, color 0x28536ab97834b851692474569745686a2794589010312472310, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0x475683a7982b9a76b21394a839b58026b9724b565610134014230, (packedPaletteRows 17 0x9880ac1045401e900f4087a0144c02a440110488811410860615024a6802b20158412c08)) [(0x4853739aa8298673b2b764311965a02b6a8246ba5610174014230, (packedPaletteRows 14 0x1310154808a105d04228111402788404411e205709028212b20158416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, color 0x82453167a84767945a71b15796b084a99b485ab012532021870, reject 64, reject 64, color 0x12308b7946653b81459867542ba73b928967b56420136012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa92b49732b87a3b616724887a5b038675643ab595610194014320, (packedPaletteRows 15 0x56202301158044a804d082681172106901044122090d04218092b20098108c02)) [(0x943265798b2baa533ba497179b502876574a52915610134014230, (packedPaletteRows 16 0x8c404e011aa00948069803c809a280d110688404411a2051090782154090d8110c02))] [exclude, exclude, exclude, color 0x0471bb7a9a3722890468497b6a8957ab3897556513153034120, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, color 0x379549081b4264a28b137b62730a84595637479120651361520, exclude, color 0x3550216184487a473b58a7b5a975846b8451a94210b320a2130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x247a0894a1731289719a568936ab827a46a574985630621014230, (packedPaletteRows 16 0xbc021600a690094086901044126109104818211c0c2e0497014b6403b081d810ac02)) [(0x13aab4857972385642786a675a2043a7578649a15620138014320, (packedPaletteRows 16 0x1c100e022ea007402b8a05c482e221710808825c4092120d04896404b08258116c02)), (0x463735ab95a19b58ba90638579306754828146959a21281016230, (packedPaletteRows 15 0x27001310098080c0235021e440f21079015c442a1097014b8091b201d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285405a8ba74113b72923718a75b878954a364756b10321035420, (packedPaletteRows 10 0xb01114809a084c84022093090b8425412260613012)) [(0x62089b0345a51b3896a742b172b5884a756364751910321584320, (packedPaletteRows 16 0x6c40360226a0094802a105c882a421314098883c42262093102a8185c09220295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, exclude, reject 64, reject 64, color 0x368120685b53b437878ba16469570796544659b210241571230, exclude, exclude, color 0x9886a25948643925631a71a29373461937564a0012015435820, color 0x54823a184960a97560ba738794908724364757a121523053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x720832899ba541357ab7a149456a908458a93b726510312b72310, (packedPaletteRows 6 0x1f008548058215c0c2e0291012)) [(0x386b02a9b89549578375a12b45617ba682ab3879a910312072350, (packedPaletteRows 8 0x6d001e200a804d30069083480822083024)), (0x62730298a5b54175b386519a4569ba6873a8967bb910312072310, (packedPaletteRows 9 0xda006c1015200a820540208824424160853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, color 0x5486730a81267361908249559b5687349587669121034724310, color 0x38706a1a57572835b58b94561b847697263416a012032421350, reject 64, reject 64, exclude, exclude, color 0x3660145a4798b374572b8b9587a54675846b358120123036120, exclude, exclude, exclude, color 0x480078aa566b364749285b3958627026b395a39121a41512640, exclude, color 0x45708654a32354603641785992a385718324a39168721071260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20791a38a3795364681925869715408734b5327ab710642a62410, (packedPaletteRows 8 0x8c042e0112804f2105842441226084d012)) [(0x26187390a6256374834a954985b07856195a628bb410432512630, (packedPaletteRows 11 0x56201ea00320278a03c441e210f10288485421260851030)), (0x20a385a91b3513747912856953a480563972568aba10762872410, (packedPaletteRows 9 0x58806c0426011a811522088904442121093042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, color 0x6473725897b836418a92598a13457352386a7a5010612032610, exclude, exclude, reject 64, reject 64, exclude, exclude, exclude, color 0x28b839645b37462978574b98a71264157824b40013015652130, exclude, exclude, color 0xb3849b67451089278b6a247690a854638457156215321014320, color 0x402b709ba13646483957685959a1729a312b783210643b62140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9356056a4a81a52427815668a747396848247319b410231029350, (packedPaletteRows 10 0x2740138087c021d08228041104784234122a084f024)) [(0x8ba3326879a19527219568479b605486761ab9745640351014320, (packedPaletteRows 12 0xad0046022300574202a0854882a420d202389004410e2045090)), (0x9757358b4a4845262681576a4750896341234a69b610231021350, (packedPaletteRows 6 0x2740079009c104e021e8041104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, color 0xa264598374836527b4a528a607654898473a646110321079320, reject 64, reject 64, exclude, exclude, exclude, color 0x5863b4672734939185a986457916541429586b0012032521730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x316742ab75a81b392451967495b0675489564317b980381067320, (packedPaletteRows 10 0xf10034802a084c8092280110428485421260845030)) [(0x542768348a58913296b07a789a306754812a6984ba31291016230, (packedPaletteRows 10 0x17400b8205c04060117004940868841c241e0913014)), (0x8b57064a394759422a839132485a49b351953784631072105a720, (packedPaletteRows 10 0x2310118208c025d080a8217408ba0104410e0903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, color 0x862a831449578b35426a4752067548731548bb5120371061320, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 64,
    color 0x283685107454a3972664957a4360586479615482a710231921830,
    reject 64,
    color 0x3796521747a5886543948627186a7469a2a83965a100312052370,
    color 0x98a76234382a7476392415984560387566598a375110152062340,
    color 0x257654a73a8a816249384a89456406587781325693019210172a0,
    reject 64,
    reject 64,
    color 0x729602659846485349a573215187934a768378a44a10132012650,
    color 0x143704258a76a32896695a98572a9365875a18945620134014320,
    shareSome 0x467679258b45b38aba736231b4a058764a2546712a10132014530 (packedPaletteRows 6 0x2720118809a404d040e8113402) [exclude, exclude, exclude, exclude, color 0x365478a79823978632ba1b67b90671681452a47210a32016930, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x128539a74928a175738a963976a04729562a98145640631014230,
    color 0x6aa2013847852352762417a8987a48491a3364757910635051620,
    color 0x9237017878542a386959462145685a64726493786a10312045310,
    color 0x03513869a428797a826591268a579053a1a574686542134014320,
    color 0x59062a7962a3837446a395948568703627124698a810451312750,
    color 0x570a41374a67892a2a89549648583065732895716910231521340,
    color 0x0256387899a6473943701a8a647a7238621847693915421061250,
    color 0x5927058a942426874983167232678a64839463757310135015420,
    color 0xa216038474667495a23795a681965a9722a359419750123013460,
    color 0x963a0716234526927a4759a1546748956a5893728210312054310,
    color 0x0994257aa283457352189448a69870463734896a6a10152312750,
    color 0x354a74064599215a8791562965a078643a6973126310231827450,
    color 0x41236937a1282573a96421982a7067548697a8457450381016320,
    color 0x42073a7968938562a854292596193581664798515610a34014320,
    color 0xa37049486059586a19865761a87893720375126a5624125013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 2128] tree2128 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x73520468694b91384a0a573b86657b51a7997831a812213075260, (packedPaletteRows 10 0x13080748028905c4122108105048242410ae0481014)) [(0x6701047275a82b536993b46a58456548b2138ab78912013a34260, (packedPaletteRows 16 0x6c4056102f04054807a104d042e440121018900c40a61213050a8241c10a60293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x52836b58721a89434786a1b45696a725ab75970012043613240, color 0x7962734860ab89b74148b0376a9430a72986a56231126013240, exclude, exclude, exclude, color 0x46679b687025b490395a74654670ba123a29ba9121523053160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa29043b6288974365ab7940117456702596376525651138012340, (packedPaletteRows 15 0x5620230815808ac021502124411140b8483c21220a11042b8183c092e0297012)) [(0x0b8382a936794a24574907a114896675a98276535651123013240, (packedPaletteRows 14 0x308158200c021d40269015420ba045d00a2440921048483c121a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0593671b4687b735253b470843ba51803466483aa9122a7026150, (packedPaletteRows 8 0xbc402d2026601322099080c21120905030)) [(0x096165b843b73534a5897b0223b843801b447a137912257028150, (packedPaletteRows 15 0x5e102b02135009a405504268109402198034881a4215090a8285c10aa0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4283a41105961ab7795a06b49b652b06592a9b635632143023140, (packedPaletteRows 13 0xf8104c0415081e821130069103c841e1217084782854109e028f012)) [(0x495357670a41834b23170589a768b8094766b27ab921532012430, (packedPaletteRows 7 0x4d0226804b220388444211a0843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3941418b679450257894b89b75a095167869356215362032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b5072864a57934680463ab114a98654b8995862a621132012530 (packedPaletteRows 13 0xf8203c043d082282174089a012c88224201140088224109e060f024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x09718a9048179642a8573327561762a08674956235534042130, exclude, exclude, exclude, exclude, color 0x74b5680754871057628933b96518056a958b469231432042130, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x37a403a982056a789546859112498897a30652375621146012340,
    color 0x04312a5598a604578796314a35168689a10968757a21234049230,
    color 0x82a71645a061567a037a598479425910782389765642316032140,
    color 0x436016976a897a72833087a1255a7832548695649812051421630,
    color 0x38807a64922486197270391a585465a9846a53749612013453210,
    color 0x0467265a3758927843a7860119a4796085482a394531123016270,
    color 0x799032a62848957420a681533a671541a67856a4a611032452930,
    color 0x63702455a4737a46807694511a98649378a58a929821132012360,
    color 0x726878944a0137452015a78954a97054a8698254a631932012370,
    color 0x637347819891aa8416259a048747a951756815735602263023140,
    color 0x8772316a49405582499a35067164805827434a986912a13073210,
    color 0x28a903872607443a67476a586495839a850872695615132012340,
    color 0x25a431894889297a56790a18673947a6243365740812035475210,
    color 0x619497225a68237a374809151a93578541aa58765604236014230,
    color 0x547379562089834a092614a5a5864430528814536a12731021790,
    color 0x7255749868437a4993462a0114387a5368729a588601132012540,
    color 0x506878544a53894219364a07945a87096586a395a321123016240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 2562] tree2562 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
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
    color 0x9a350a7764658129460479231a834479a58364758a21021513620,
    color 0x798547a1a220865872621739325948309a446375a901651461820,
    color 0x9077569a69142a8362a40781487a5538479364758021031516320,
    color 0xa094283456963a71179205388576278a356365749021014574a20,
    color 0xa896254a204632a972901685174a595314a375644801736571320,
    color 0x31426986584307a495820a1953972a8418756374a801623571620,
    color 0x4a82056647973736493519720894506a9148516a5912812082670,
    color 0x9185270a583412964826439a7a46863a418473658601025395120,
    color 0x40368177535a9a83269a0187978a1845a9336475a012042526410,
    color 0x7581a80a74925a76930421686294a36784a463758401521351720,
    color 0x96820155a745369a0547396834a7986934a4a8317912021361250,
    color 0x8753249664a17a8923908a569a568a61847365745801013473120,
    color 0x914865a23728972a724a095625a78a69718475636801014534120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 3074] tree3074 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 6146] tree6146 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4aa90317985706248598762534a6594886703276a59561213023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 6148] tree6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3687082aa485372a95665409713546495178927418a701023134260 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6152 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 6152] tree6152 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa57603453876085a6472394784732524a690928164a891128013670 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 6160] tree6160 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a983747102673925346a0598562a82016a7a975412651534024130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 6656] tree6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1790a4549a682189542753a068a5690876a9794a128653132024130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 7168] tree7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1092] [2084, 2128, 2562, 3074, 6146, 6148, 6152, 6160, 6656, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 2084])).mp certify2084 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 2128])).mp certify2128 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 2562])).mp certify2562 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 6152])).mp certify6152 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 6656])).mp certify6656 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 7168])).mp certify7168 ht

/-! Split the outside-star certificate at the next block. -/
