import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x85996051a4a4b568b2a8423147657b936896b8294712120031850, (packedPaletteRows 19 0x640169007404a9203c822a281712078245410ae060702496401b04194406a10a44822108d0606812)) [(0x296400517884726b68374a318742b3a34857ab355912160a31620, (packedPaletteRows 22 0xb10134809a204d082682134049a0124822a221509088244410aa060cc02b5105a84152816920b4885a30110856830)), (0x0a247958a9b463252835a3159846169786969b8a5634120031240, (packedPaletteRows 22 0x32017840aa203d012e4809220b8a03c412e181704878121c04858204c0275203a881d4216920b4885230051216830))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02598635613724897a67a359b465a9b57b592ba123140026130, color 0x2b30051a85276867b4a7186b29784683645937b312150931520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x613975928309467874234781546550962a689a8012132541370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3509b04679a8279b19738b4572625817a812b4658213240154930, (packedPaletteRows 23 0x1e200f08154405a105d04168095240a8a05c441a1815048a8215c0c1e0194c0465205a8819410c94064824230190912824)) [(0x509a390286371849164988257436b4572b658456b413210752930, (packedPaletteRows 23 0x5680228215240a91054841a410312098821c301e048f00c86405310298412c0465105a82292814920a4823a301d0914824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x7968a05b7392768235643587589ab287934aba4611210031260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x504901367243879836a2657849ab569a86b25b8124310251340, exclude, exclude, exclude, exclude, color 0x867460293a0583752409386a5a96410783a4729152152831760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x276ab0548939547153641a296b79738b48a63ab48411250032570, (packedPaletteRows 19 0x6400b10058087a405d012a481522019085c411a08430129806332019880ea0894a05244211212842)) [(0x084736512ba814963968475923a9ab5b6a229ab85613150042130, (packedPaletteRows 23 0x6402290114042a013c901e440f20868885c412a180903048094c0309900ec1046011a9029410e91084603a24210916842)), (0x012a37a894948b5a395bb7a92386871478a25b715613420012430, (packedPaletteRows 14 0x32017810a910348226280f120b848341226084d00c56011a9021410e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x480b0567a73286535645672aa6399385184a329121240731460, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03723a489945387a89778523891a64972571956112450012430, color 0x07a62b81275a9865658623943982b896639b79a125130073150, color 0x2b6380356693195a4743b2a6b97a5764a72b11a411520072530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0286b739271437ab3a4849ab8a71689b672ba1975614230012340, (packedPaletteRows 17 0x19002a0834881a420909088062b2015880ac0456012a9015410a9405482223015090a842)) [(0x032738a69714985b45a7b849225b7a713b898b655614250012340, (packedPaletteRows 20 0xc801d200e8807420aa021d0086480f21088905c441a120304818211403098096c0235205a822928088c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x034a7825aa249789b9b5a34385b8974a2958456111320043210, color 0x0276959ab14a3b5435a8946272b6b165a359756314270012340, exclude, exclude, color 0x0721738ab489549b765497b581986b57391b856214520013240, color 0x02329ab87849a534a87a59845737129a79b1256114350012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075a12a47882945b247938947b5945b6935871ba5631820031240, (packedPaletteRows 20 0xc805e081e880d4047a0154902a4407210a9045c481a20910483818340906024d00c15085248292096890)) [(0x860730ab7934985a5749942513816822987154565213260146730, (packedPaletteRows 19 0x46202e9015420792054882e1817090a8181409260256c20b6085b010d4416a10b5042a48292214904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x053748b9413a839616584732a49b16794373929122520067180, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x273040a98567941546aa9127963887269a45668311250a72530, exclude, color 0x084a1a975a5442b39389b415b54919356a62a56231820031240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x066a973918b35753a7158ab978b9127b8a456ab213250062130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5583a74b67349b73461247ba946839715296b59612120052340, (packedPaletteRows 21 0x1900bc1055102a84034108a02550096480b2208882343006121102488065b20158410a20850852482d2214904)) [(0x03528b372b9a5788a176679a815461b6a95a98625612130092370, (packedPaletteRows 24 0xc803d200e88074203a014c90124117140b8905c441a121102448062320118408c1046022300914408a1034902244112088890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85b276a599a438238714781946176b453947b6a012532145380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a43058558416917384b9a86a4939b2758368a47911260032510, (packedPaletteRows 16 0xc8016022e820b240b9085c4426208b042b8184c090e025500c761053011d4416904)) [(0x08b13b9463648259257662978586774983b25793a711420031460, (packedPaletteRows 20 0xc8045200e881140259045c502e241711038242c03298814c20a6025300a94814a2035045250292414904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6724305905b71735424068b8a65408623a645ab811273832710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x461970a356a48734629645978135817682591ba182320052340, exclude, exclude, color 0x07135a6b924765346877354b49686853859b6b8211240031270, exclude, color 0x0562589b26a9b1739468723475718ab68b975a91a2150068120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b4605825697185747281643648b2a7869b7489a911250032510, (packedPaletteRows 17 0x7c003d0006400f01078043c014d2026840924078482c10ae024500cb6105b04298094904)) [(0x018596a4637647398526379549748b45713a24988512120032160, (packedPaletteRows 22 0x32017804ba0255008e480b20868905c410e0857024a8094c032d8416c1086025b008d4416a10b5045248292214904)), (0x21396044586376b845a94b8637a8b387b16b59a25712120032140, (packedPaletteRows 17 0x1900aa085d00a64813220a9083c821a2415110a8484410aa060700cb6101b00a94112910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x352a70463b19764b4916538a9668475396b8a7521152003a210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53971a46a2247b6762095a693bb0471a32871ab015423139450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b23982740584b9985a4a47895b43677a256a9215601513031240, (packedPaletteRows 11 0x5f002e90174046a011c882a221509068213c091a0252a08)) [(0x0416472a3a3285997823385791ab934174885974562a150041230, (packedPaletteRows 18 0x2f010d240691034841a4117048a8214c09060196c80b6205b082d8216c02b5205a882d4212a08)), (0x023478a91926a5468b3a34a17b575b3b8761a5b65614250031240, (packedPaletteRows 18 0xa90134402a10150126480922088a0344822220f04898211c04a59016c2036013a90214416a08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0743a798829704286b9487ba6ba39b783a2b956114626031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x568437379b07a658a2b5047831264a450689b1862613212041530, (packedPaletteRows 20 0x5d002e009a9017440aa0224882e280f12078821c302e091304298095403259014c20b6011a90254412a08)) [(0x1293a5784453769a268485967b35a0487369678a6701212031450, (packedPaletteRows 19 0x5e02070045480aa1024900e421720858905c12120855024b8065b202d8812c2096025b00ad4816a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x384b5a732a476971a8489ab2941b06b793285651023210137a0, exclude, color 0x149a567309736832a47795b562a850974695b7b231214041a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29419058a83b7617344a1b569b7893687b4ab6426512320042310, (packedPaletteRows 10 0x16900f4209a024d00864111140586044109e0614a10)) [(0x734ba09371284568a529b86a4a5974b5798681975612310043120, (packedPaletteRows 16 0x7d004d200e82074046a015c902e4405210b90414242a090503048064b04118044a40)), (0x237b80a688314655977ab6514195b9457b64b6a26512320042310, (packedPaletteRows 18 0xe90074203a02250086411114098823c2422091104278093b201d8814c1046023b00a14210a08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49650b37286578b28b759696473b47958a59457112310043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x137455629968a84297094768326a77a5068ab841b831212041530, (packedPaletteRows 13 0x18103a40550092410b12098244c10aa024ec80a6023b0095440ca08)) [(0x4756a528ba68492ab41934678b673038754314ba8b01212031560, (packedPaletteRows 17 0xfc002a403d101e840f40269104c482a181504898125c03159004c2096082b00a5420ea08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x124a49268a7b7b38a78ba435b408b72aa376156601213031240, exclude, color 0x49b352568b3a2840154796b8a5a246b91639889601213031250, exclude, color 0x31a551b69b64b639472406956a354719279a849002123732150, color 0x1635592308b564b9707683286979508b8b961a7431212041530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b4759471296a38637927a5b61673a68b5a91b8b812320015370, (packedPaletteRows 13 0x19003c022d2022840b4024920248812421309028181404919006c20)) [(0x036469a5b73a529b89751786b2a569b2837217b98a21310071360, (packedPaletteRows 13 0x19003a40249012440921068902c03119008c4046102304118088c02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x192805b803a549487a5725ba49a2a725972b165341318021340, color 0x1980aab8346b52473520389b6975468393b855622141a031420, exclude, color 0x45508a9327a52674137269489873965aba8918b114320073540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x280105762317869b75945a841496594b732a83496a31250432710, (packedPaletteRows 13 0x178208a404508228097220b8904c410e0915042b8182c04999016c04)) [(0x140b0586572a4692875498746a798342896693515a31210631270, (packedPaletteRows 14 0x26820940279205c882a411311078601c090e0196c80b6205b082d8092c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x150502ab23648b2746479337484938ab93a51a4781210931270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b4a0546218096535423a071b893250382b9a7386211274837510, (packedPaletteRows 10 0x2f800f808ba405d10268055240a9044c04999008c02)) [(0x089597b611b476a2543476a987a4948a195a368b6513230083170, (packedPaletteRows 13 0x1900ba40150816480b2101821140c0a0484c8026201304098092c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa2978148475809365803a92423baba7965437b9011251732580, color 0x4a5739b2a798033742b975857b208563b854319011241382470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b0905a262374689b489a46b373a847285b3a4515461210831260, (packedPaletteRows 9 0x17c00ba205d009e41150c08848440492018ec04)) [(0x160b05925327823a8449856ab58a474385b8a951ab61210431260, (packedPaletteRows 15 0x3e011a900d4207a024c301212070483821140912024f00c76403b081d820ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x16350ba92b86927843475148677526b967519a4891210035280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49750669382647a58714238957a178930a895a56ba12321013470, (packedPaletteRows 10 0x1310098045a1004500222110c08821140c0a024700c)) [(0x34b8068a962817b2567417b25397b49947813a585912360013620, (packedPaletteRows 8 0xc802520128809410b9104c411a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9ba40a873b487614675725189367955681896562132400124b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3798a0b2a07b6544963b143a675857a67a32a93b5614159031240, (packedPaletteRows 9 0x178807a101500924413208184844120a084d00c)) [(0x6a50058274198653a8141423795b7a32879984767931240632850, (packedPaletteRows 12 0x6c4036081b0115480aa2055042a804b2081848241206024500c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23800561843b769187649b84ab79aa4179859a827a62120432160 (packedPaletteRows 10 0x2f01074203a021d00a622151044824241096025700c) [exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x056a98a27865923746984ab439257068139a578415213031240, color 0x68550a945b68b2834247954b9331b896a842609132120631850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x058567986a2b94134a24839a64365169857b9a657a12120058140 (packedPaletteRows 9 0x1900bc015490224107120a824140c0e0485012) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x2905aa695b91726b45637943561860373b47a69012142ab4150, color 0x657095135b89b94946817a7ba4427568a84633a213230062510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a63265878b36b234a09287363b7a1560787a4259715124045130 (packedPaletteRows 12 0xc0826022a9017420aa0855011a4111140b8903c10ae0603024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x389205b5a3879296a414036756754709831a84694612142731850 (packedPaletteRows 12 0x3c041e00968811420aa01348202280b0c0b8483c092a024d00c) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x25480b3a78297a6a3659543978169a376a4b54569711210054230 (packedPaletteRows 0 0x0),
    color 0x0246507a9296374687a417a9683857a4829a13849431210831260,
    color 0x709a0859363527824675459617a5432a496a61988712310461350,
    color 0x72655049a3a58628397463875a7942487a6983740611210431250,
    share 0x5b4a0836a85437135627865b49376641378a27937912120042150 (packedPaletteRows 0 0x0),
    color 0x088750456537272a6414256a339a8237854a13489a61210431760,
    color 0x9065084a317452753a72345685a86398764467298412120a39150,
    color 0x8264a1998a32623587391568447951a45687564a5603120041230,
    color 0x600559a413a787693413246752a563248a7a78599481210732860,
    color 0x4a8567502679a2985310a378674639820a5a17855631214041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1288 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 1288]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 1288] tree1288 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    shareMany (0x0b36987a5a6a95b748357186b92b41650783572a2812123036540, (packedPaletteRows 13 0x17c004a105d012e805524049103c841a411114098840c09260188c80)) [(0x357a504986b1ab63b8652487a469898327b7b1866021340214350, (packedPaletteRows 18 0x2b40138040a802d2016880b4105a040c902a4415208b89014241e085302428094b401d9014904)), (0x4095785aa687b145b48995672319b1372682b69a6021340213450, (packedPaletteRows 16 0x8c8056201300415003a042c8816411114088883c3026120f042b8125340219006c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 7, exclude, reject 7, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76384097941564487639a87a8293726a594b51845a21230013670, (packedPaletteRows 17 0x1900bc0135201a8043240a8840c122e084502438095b402d8116c0436015a822d2116904)) [(0x2b5574a21a963b61a504875813b6536708a7b926a943121037240, (packedPaletteRows 17 0x11808ba405d082e8211408ba024c901a441314048902442220910d0056022b009d4100904)), (0x04283b69a125a83b929ab456934511560877a8965741123036240, (packedPaletteRows 13 0x11a00bc8025081e805121069045c502e2117104984814109e0244c02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, color 0x0152482588b67a674457473865967b12739266b312130093150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2358895787a37a20297aba1349156087a79856b414123035840, exclude, color 0x03b499a47652b567693b3751a8a527946849556121230043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x042a56bb83347695893426b74978451156b791a55631270012340, (packedPaletteRows 14 0x2b40178808910548426411112068845c300a120704288124c03099004c08)) [(0x03427a7498152896856479465b86134617593a785621530013240, (packedPaletteRows 19 0x5e020e821740829105c822a2811120a88854421e1217048182144092e0196c80b6205300a9480ea08)), (0x014b79249328516a794b3894b65a374a65982b9a5631520013240, (packedPaletteRows 12 0xbd003d080681034041a015c901a410f024380953022d804ea40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02158a3987952b7497934a94687a21aba831b56431270013240, color 0x0759b852893a493853572682ba757ab14a2b8ab141120037450, color 0x039778435984a854946279142a5768792971a56a21350012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb13490875a379a6496b7a584b825b2645396ab215412310021380, (packedPaletteRows 13 0x178047a402488124113120a8881c301e121104868091b201d880ea40)) [(0x913450834a789a65a68785b46b2642645396ab215b12310021380, (packedPaletteRows 18 0x2740138807c204e009e880f240491054480e181109078243c10aa049700c76401b101d808ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, color 0x01994063aa8316445375274874a5a7612789685321520612340, exclude, exclude, color 0x087a904a26a7963875924875142516981348698321530612370, exclude, color 0x7b6a07839a8356b9a7854752872913543589664112260051370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa15280873bb4598674639785b916839a524942654621360013280, (packedPaletteRows 17 0x15a007c4056022b004f4801a200d0106805724078605c108e018ac8076043b011d8056a08)) [(0xb201408a76457b5984836753a456993156b657147621320a13280, (packedPaletteRows 11 0x5f002f4013804bc0115080a80432089882243022120d042)), (0x346ba08679576825848347578b56a94a563152b9a921320013280, (packedPaletteRows 16 0xbd001e201290094404a040d00ae441721079044c411a120304298123c032d810cc02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, color 0x027b38b953457a87979a5b8a93341a5b4956356121120043270, exclude, exclude, exclude, color 0x2635658b4b84a71b439876a23504763848a31a1105212036450, exclude, color 0x3260a557bb84945a36484ba9268507636192b98102321163540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x307b7ab142451837a4782546886499682b1583676b21130a52340, (packedPaletteRows 14 0x380138040a804d012e481721078843c4126048501296804b201d8092c02)) [(0x4a06079b935347168654254687189387295152879621310852340, (packedPaletteRows 17 0x15c004c4055402a9015440aa1055042a8115404aa015c300a1207024b6805b102d8096c02)), (0x34080a994bb9351a6ab425468718457823a15287a821310752340, (packedPaletteRows 15 0x1e202f080d42069105c501e210509078245c1096048b00c6640331019808cc02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x04a846ab8382ab4b95a5469b8556394a2519769112320051380, color 0x931809ab56529a446765434a5727835956719ba132210073140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53790326b4ba5125464658a861b4714897a7ab43a821130073250, (packedPaletteRows 15 0x64017100b8083a044c88264211208b8a0343022090502478094b20258112c02)) [(0x380909774641892546a9b43ba4716563278672a81821310a53240, (packedPaletteRows 18 0xf010b8048a4045082e8113220990454442e210f0c078485c121a024b00cb6805b202d8096c02)), (0x473b0a4a916a9725463657b56ba31152874879549b21130053260, (packedPaletteRows 14 0x320098808c013d02228057220289034302a121104238094320218106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, color 0x49aa02b93574825463b78487415a387b7819565121350073240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0537869947156a38a387286a363b129b8105a7b94921527012530, (packedPaletteRows 9 0x1840bc022d202a8411108b8820c10ae048d00c)) [(0x0a58863246357ba89837759131396b2b720a569b4912216051830, (packedPaletteRows 13 0x1840bc0255202a8215408ba022c881e421312088823c2426048f012)), (0x0a4836874125379a963287543635a7117905854ab921126058230, (packedPaletteRows 8 0xc2055402a841540449102482221211012))] [reject 0, reject 0, reject 0, reject 8, color 0x974230827682a65a564b47a84a8765127987656131b30013240, exclude, color 0x0497a534a85322b8437ab5538b9a8610577b4b9121129087230, exclude, exclude, color 0x0b368754a756243857a3b623486a47206b6baa9112518021530, exclude, color 0x0575826436a484817a43591378a2b760a589b29312621015630, exclude, exclude, exclude, color 0x0982548477a365346385a9436a85765081a8669121724012730, exclude, exclude, exclude, exclude, color 0x0a765484784097958983a623681a46a739574b9121912026780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a65881572a9463162b659a1948a35076a69b89834121035240, (packedPaletteRows 14 0x3080f440ba0815009e4807220b9083c502e220f0c0b8483c121e084b00c)) [(0x2a459647188053a631650672919287450766897aba34121032540, (packedPaletteRows 8 0x7c4016009e9015420aa044450262413104)), (0xa24b65489b0687b43162b69871853795076729359134121035240, (packedPaletteRows 10 0x2b4015900ac4006102b010f8022a203d00924117012))] [reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2998b465652438b354146575ba98b96a4346a87a12130021350, (packedPaletteRows 12 0xc801e00aa90154108a0214822624131101848341222049100c)) [(0x78a4083457b392463a89146589b672967b8562876a12130021340, (packedPaletteRows 13 0xfa000c805e102e880b402a9205484264117140b8600c2416084500c)), (0x92540a347636724585b714658a78b7586a2b39876b12130021340, (packedPaletteRows 11 0x4e800320138809c204e010a805122059040c242a0917012))] [reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, color 0x039586675837ba4ab43146585ab262782b86774412130021350, color 0x95a080261356178ba8348b69646a94758439a0b121230452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38750a7a86496524655348996514764197817986b921320013250, (packedPaletteRows 11 0x6400f10078083c02552022840f210289024302a1203042)) [(0x85b40a7968718524653b547a5376963197817a464b21320013250, (packedPaletteRows 13 0x11a000c804e202300534806a025c902e441520828901c242a091500c)), (0x8674073568418b24653a894b37946159678a917b9a21230013240, (packedPaletteRows 16 0xc805e0223004b4806a085d021a804f210b9045c4216180b090a82114090e024300c))] [reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ab3587870459a359a09a3797b42345607a6928b1614121042530, (packedPaletteRows 9 0x17a003a1055009e4817220884834109a025300c)) [(0x03b7157726a1988b4a69843936a8448237b5487aa912290063710, (packedPaletteRows 13 0x17a000c8025010e805724069080c480622031082860141216084b012)), (0x0317a65b75691497a46a49883167a284069549874921253032510, (packedPaletteRows 12 0xac8006100e84114083a014482222115104786034241a024500c))] [reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0737856539b54b796408831264168439a498349221157036520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x084796a368a5964526a74239871570865792898213124041530, exclude, color 0x038874b94262396627a54356b115608756a8ba2714123035840, color 0x0386145179879682647a83714a67804294a68a9521253032510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017426758371b434964b67aa26b499a3871b82695691320012340, (packedPaletteRows 10 0x2f0051440aa040d00a2480f20828885442221811048)) [(0x036a7ab519a462295848ba998b1358269bab31855641230013240, (packedPaletteRows 12 0x2a101d041a440d21069043c501e240f11078843c41121217042))] [reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07436a2825a692a85469a8938574589aa831556191230013240, exclude, exclude, exclude, exclude, color 0x043b9348a6593677a94ba547911753a62879656621520012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 8,
    color 0x032975a87948534a86434a8924967231678a67956511250012340,
    shareMany (0x709a5107363246894a92576b624915a34676b1549421310b57320, (packedPaletteRows 14 0x238011a008c0446011f00514208a04450122805524089104482222817108)) [(0x6719428579306a45a85626712439885a0965a398b943121032540, (packedPaletteRows 9 0x18406c013d101e840f4087a023d00aa2401104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x062a8475394a968469384a79531871973267a1855621250013240,
    color 0x02865969477a4182a9744a3761734a921868356956312a0013240,
    color 0x019384a6588a453773454278a75a6936781a27155621620012340,
    color 0x062937aa43458a9659434578976417816a53a5761621120052340,
    color 0x021478334779a6484556879a693528359676a8139512210063140,
    color 0x012757a8944965a84636947435a979835716a7155621320013240,
    color 0x06324a529434168a978682a975879a7923678a565611350012340,
    shareMany (0x5867902b3aab35463b68457645a711876a2421767a21340012350, (packedPaletteRows 7 0x6401710135008a404510228111402)) [(0x67380925ab35ab48b8a645784517617683242176ab21340012350, (packedPaletteRows 8 0xc8036202690134407a104d02268093402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4035806769621a9545a597359a6173724689a8461821310723450,
    color 0x03477a5298594a62a8a789648653782167a93a855611230013240,
    color 0x02934a5387248796798663489854671a763299575611250013240,
    color 0x03924a5a76347698647879a64852471823a29a585611350012340,
    color 0x0a798466745283194259938753654285a373576aa611210037290,
    color 0x05145a3694361798796854742687a98765183a56a721230012340,
    share 0x97ba3098ba45298164a586973b526613758586ab2612120053140 (packedPaletteRows 5 0x19004c204e02270093802),
    color 0x03a27a6498519a87946948314a6583712a99856a5621350013240,
    color 0x02934a5924869774a66978485a471176329a81535631250013240,
    color 0x0342a78624517967988a65415874a3712a9a92875691350013240,
    color 0x500785434676142a495398a752378a568a074294a912623318650,
    color 0x679236445a8014572968085965328795076a83677914132023140,
    color 0x5a290367543478a698a741658978267294aa83978612130021350,
    color 0x608709436781a442655947aa35967153874741989821320a13260,
    color 0x2354089a7968a4347591368657923a784614a5278612120071490,
    color 0x327364988419a52467a789695a1871753a6689235601520013240,
    color 0x230a889a924576679235864176a487519a3a89175641320013240,
    color 0x3a02887313765aa6547a4652958a4689371951825641720012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2096 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 2096]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 2096] tree2096 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x014a6875632987b28a93837964795972546b956a5631210041230, (packedPaletteRows 12 0xbc010d0206805524038604424120911012462053082d8088c02)) [(0x21354864b0546a738746ba7828579976154a62b57910323051680, (packedPaletteRows 12 0x2c2056008690034109a020d00ae421310488245c0c260486c80)), (0x7854933a6039a47a42951468761a5b8763921a655620712021340, (packedPaletteRows 16 0xbc0245402288114208a045d01228057104a81854092e018ac8096205b08158096c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, color 0x4865113953677ba4834786a278607a53275a9ba012321062540, exclude, color 0xa362769b9325ba4934a6757164074568b15695b120431017320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x846571153042697a78357896384b59ab4672b986b910321063250, (packedPaletteRows 11 0x46010b00494804a102504128055120a8184c03098814c04)) [(0x0645b772b2916849841a7863b941a4629a88a37ba813230063210, (packedPaletteRows 16 0x7c4035021a804b24059082c822e2817120b8820c2426060ac8056202b02158088c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x63ab82a75960733459278675189a8a721298a87010391512360, exclude, exclude, exclude, color 0x095866a4364573a3a79626749847819398275a5112320072160, exclude, color 0xa58b6854b03a3471ab3663924120165b9b26449012549612530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13689a587297a4213b0456767b9837b80a4a92b8ba43121048230, (packedPaletteRows 16 0x1c400e020e900d20828a04c481a2113104586034122a024d00c56102b0215808ac02)) [(0xa1753828a09654627bb5a7383465772605b94b8665b1214041230, (packedPaletteRows 17 0x15820ac0456012700475001a040d0092441120838a03c410a1817090980944030d810ec02))] [exclude, exclude, exclude, exclude, color 0x826b540876129ba73458a7498559b473357299b130121034280, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, color 0x4297691ba792625833573784150815968546956130274041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083717596a63987b45a62458765289472958a4569a13210042130, (packedPaletteRows 13 0x17820aa205d080e440720818a00c482a1805090a8215c0c2e048d00c)) [(0x69b33872a07469884b96a58b75927b31567a84562810242051430, (packedPaletteRows 14 0x2f400d8806c041d401e90134109a025c902a420b20838900c412a024300c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3ab2795408534651346b65a868a76483a98944a1201210823b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2594b1780894ab3b487ba749843a9770ab937686512123032140, (packedPaletteRows 13 0x158800c2056008a810540259201c8816420b20888840c302e025100c)) [(0x783494b5a2095a4a36b803a84481963659a19b85562121b031240, (packedPaletteRows 7 0x3e801f100f8407c103e021f00450c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, color 0x6458575906383284607915143679a075892569b213124041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x260490579753986b98324a5163754184756a67298013120b41230, (packedPaletteRows 11 0x5e082b004d5005a405c48262113104a821240c2e0489012)) [(0x69ab0875228b13a42386845ba3754147256b3a515a17430017280, (packedPaletteRows 16 0x6d0036201b080d8029a804d202688134209a084d01268045240a90444240a0843024)), (0x87b3235a967209815897a683b37549b08a642b590610621513270, (packedPaletteRows 14 0x2700898027a403d04128057240191054842e410512068602c2412024700c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0298b71648a34653545638745a68b74ba6363574ab12120032180, (packedPaletteRows 12 0x9d003e012288054082a014c9026441321099045c4806180f00c)) [(0x02b4581a387b9343646738543a7b69b4a78786a4a612120072130, (packedPaletteRows 15 0x4e0116a0054089a021500a24817220b9082c5016210b1041860342426049300c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x59a7917b4b6305356497234659603847b4273a9012121732b50, exclude, color 0x0a75b58359ab367283959a35267163486b92ab9126120081750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046425967ba6535978a29b6823b791980b57b6455713127042130, (packedPaletteRows 13 0x118084a102504128109404391034822e28150908824540c060495012)) [(0x94ab1527a0765389476159a7139848a70b553697b524213031240, (packedPaletteRows 9 0x138044a4045012a4807220690854821a120d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x96736b620178829b1459372ba846517b694567a130242054130, exclude, exclude, exclude, exclude, exclude, color 0x5b738a86572463707568a14863698057465a17a123214041230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6254b643879457ab6898a65a258760ba593894ab1510121032460, (packedPaletteRows 14 0xf080f8202a801d100a820540239203c882e281510898481c109e060f024)) [(0x0978b541a76856584a34567542a7387a41623648a612120032150, (packedPaletteRows 14 0x26a0134409a101d042681134049a011c842e280d120b8845c410e061100c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, color 0x7568a203754998b41387b59638ab2675ba36965110231072a80, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 8,
    color 0x0746953a88639419862a76592347556207885179a713214042130,
    color 0x3915754960276485a842237a964a584a973a82946710321013850,
    color 0x294a63738052879a9675a6838541a817a29471655610254041230,
    color 0x28756274a083649397a57829164a23945a75a1794610321015380,
    color 0x32a779a8695a28643518649543a170216a89178a6540293031240,
    color 0x536874a964697a38a71332a592153680285674569710241012430,
    color 0x1a4726a84701359967a809873325674501a6328a5984126032140,
    color 0x785424a69392a676179a8564337540538469268a4a10121035270,
    color 0x0453479a8a7189618975674265984816037792386532125032140,
    color 0x453972a16873a643645a4972a4759067853629589810121032640,
    color 0x683487a2606a941376025892548935a908697a867913214042130,
    color 0x29a545406478538a479786557692373869a8a2936110121032450,
    color 0x41299780896a57354617a386a4893a2689785a265630714041230,
    color 0x76394123a043698a825685a935298376587914569a10242051430,
    color 0x1875649722496083254a47856893a75a576a36795601213031240,
    color 0x75028059628913a63a94a86413764461285342699017530415270,
    color 0x6275455810748693678a3452684a3a37845349529a10121032760,
    color 0x624815598a362254978176331958493708aa73897a04215031240,
    color 0x976576408149526384427653a8926845a1753a28a210123037160,
    color 0x247383a028a966a542379184795a3a961789817a5610624041230,
    color 0x236598a0289a37a48939576457a16a76259892515610714041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 2320]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 2320] tree2320 (by decide +kernel)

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
    color 0x09785473518a639693a132957a45a63946a57456a421210062130,
    color 0x459759a8620386461532067485937453740869a38a12121037250,
    color 0x734834a929630746a85958137125768587a494562001212651430,
    reject 7,
    reject 7,
    color 0x0695873413825a5849245a3677645a93796188a99a12120046150,
    color 0x3697a62503897184a32a9043792a154856a974657401241512830,
    color 0x29739416a647809523a6a3518797865a397814568a01242051430,
    color 0x03740aa43561987938a72590361652368795a8a77912624412830,
    color 0x29339a728674809a4765317a858671316589a4568a01242061430,
    reject 7,
    reject 7,
    color 0x4a8657306a92723978706439a5486a33710499458912128041260,
    color 0x2684a351593a836851796432a8a395492a8464655401210062130,
    color 0x21a085672385a394a794a6378a397845879264656701210541230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 3074]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 3074] tree3074 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3200 (α : Type) (reject color : Nat → α)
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
    color 0x79424304865869a1a8509672381a76574395a3921901721632480,
    color 0x548763630978a837a5058319424169597406364aa912212041750,
    color 0x2955a341784068452739a7456739a857914a24986801132023150,
    color 0x9384616a071987386a054a871347627609884a565912253034210,
    color 0x6a7529489456a745982479323864735706998a361601121032540,
    reject 7,
    reject 7,
    color 0x25a748239469483218a495636485a739651a96536501120031240,
    color 0x92854a5230689a576407153534a68368a177231a1701429634250]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3200 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 3200]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 6146]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 6146] tree6146 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6152 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 6152]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 6152] tree6152 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 6272]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 6272] tree6272 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x31287a7580965492a360945a67136a477a208565821564913031240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 6656]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 6656] tree6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [84, 644, 770] [1288, 2096, 2320, 3074, 3200, 6146, 6152, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 1288])).mp certify1288 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 2096])).mp certify2096 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 3200])).mp certify3200 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 6152])).mp certify6152 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 6272])).mp certify6272 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 6656])).mp certify6656 ht

/-! Split the outside-star certificate at the next block. -/
