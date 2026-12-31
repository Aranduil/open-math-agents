import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1044_1090 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x381baa2075280b3849435467a519757b31a2873b604a012512340, (packedPaletteRows 13 0xf4808a105ca0262413024280912442d180c89064284a121d048c812)) [(0xa962005874b668b79b9a4426351348192a55ba373721017512a60, (packedPaletteRows 20 0xac8056201e900520208a05c4822108d0488812240491900cc20454002902d20508c0444242140d0904812)), (0x1842679a5ba430b46a3b8b70399870ab854427566531251012430, (packedPaletteRows 16 0x1c100e0416900530029401c901e240f104b80932c025241290424813a24210914844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39a7543a729564b9388295761814a39728a7406051012412350, color 0x687539623b412708756b90a644b90a7568a43b4125123013520, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 69,
    shareMany (0x26578074339821049bb41aa8474a72593ba878a55613251012340, (packedPaletteRows 19 0x5e081aa00d4806a1035021e500f202088804412a0a1302456405302255016904b4605212010886824)) [(0x1b5782483932a076a439a760584a961a057968195623142012340, (packedPaletteRows 25 0x17c001c105d402e90174204a044ca01e404d0903812234015840ac08b58042a02d4816940b4905a422d20968c034423a122d0896824)), (0x1247803a465ba473b9a937963a3a951809764b985625152012430, (packedPaletteRows 20 0x1d000e080aa00548069403c8082280111048604421220891024464042a021481694054423a12010896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a88940b22643b4a5ba5395802380467815a965116265012430, exclude, exclude, exclude, exclude, color 0x38497934a571708b428ba08b9b19634a0967b5612a132021430, exclude, color 0x49a57349a9618036b7238208a68508a39636765112742021340, exclude, color 0x53170a6948719760b45b8a4268418279a6a850b132023423710, exclude, exclude, color 0x0a4a498278367a41b7690a882b7963b90827356316241012340, exclude, color 0x16574a734a3ab8686329385ab892286b7546550021014214630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a49934b625705379b85170382b9a6768aa42855611265012430, (packedPaletteRows 22 0x2340018408c0435200e8407408494024902a40531209888144226209310208225404a99016c08950102440d2116848)) [(0x0183443b2693aa7805b5975849829619a732a9515616265012340, (packedPaletteRows 22 0x302095003901245012240f110488434212a0a1504878095b40219016a8045205a809d2806902b4605a242d0a0e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18376497a340596b630875339758a0472498656251216012430, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x43a93501885aa604974a5678279527636173407192021621350, color 0x49779531a648056a58084976287420783569a8a112623023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x59749328a6637a4847126753a658785946928a0011032512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42b713295a7469a4b1a6b0582689a716a95b89675605142012340, (packedPaletteRows 23 0x1e401301075008a041cc01e481720238a01c4802220710438815424260a11048b8091b200d8416c0835400a8089204a890)) [(0x167a372499a5b2456b48a058474ba398679397b65601315013240, (packedPaletteRows 23 0xe0226900d4206a0414902a404f12008883c420a181309088425c0909a00ec20760412c00d5010a0224904244092054890))] [exclude, exclude, color 0x623a50a91a7b86b372b39b6524653745b935a54104142021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2765315b348795478a590636b38aa47b9a47bb4102129021780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06213485727969a28b4798a0377a639a408a58395614125013420, (packedPaletteRows 17 0x178206a1024c0264803202b8905c0921a016c80b5805aa02d4056910b4825a40a9120e884)) [(0xa3814971076b80754896a53b162a8423587b536a6012026523710, (packedPaletteRows 23 0x56802b1015804bc014d400e900740899805c80a628131109884244126204902476805b20258408b0045015a441d2046890)), (0x4a2280736796b93b83a54b39508ba10245b657825614719012430, (packedPaletteRows 13 0x9a00bc08552022810528078603404899016a8055013a48152046890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x318794a966234825a578b792a5840a719713856014623013420, color 0x25640347883507546a81b3a767a97685956b1ab112023123540, color 0x7630a30ab859985a51b8567b89891b3726374ab121026726350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3721a04b6493b9526b89a63821a57859ab4ab9855604123013420, (packedPaletteRows 21 0xfc003c013d401e900f42049400c90064041104982444111a0244c80861022c01d500ea0274903a411d204a884)) [(0x24a1803276b7a9b45a4b5782315b78564a7b79a55606162012430, (packedPaletteRows 23 0x16008e810324019014c500220930c088421c12220891024b8091b40259012c2096041ac0215010a0234904a42252092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x793b901588a4a5732b8945a76b36a7858273565106261021340, exclude, color 0x607813465897a3567938473326972a018645695102524a24130, exclude, color 0x35ab560341790786872997b465705a432914aab123162421360, color 0x91a278b443783572a289a8b269603587743a856016461014320, color 0x0318a957a379710b46b31258499284a547ba95b182023423710, exclude, exclude, exclude, exclude, color 0x149a85258b846992b4726632ab0b94a5a46b556301318013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b3a70243928406858a6728a6339a5776a9654975641512012430, (packedPaletteRows 24 0xbe000e022ea0134808a105d0226501520208880441261813090881214048d8412c08b5805a90154056940b4905a442d2104902)) [(0x0644318797bab923625943a590923b780a7a7b615615265021430, (packedPaletteRows 21 0x178401a8035020660092804920248086211510238485c14220891024868042c01d405094084904244212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x571430a734168a494509671b6937a9069a6b527122325053410, color 0x78910b1493763ba2732394835489567464b7148012062521730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a5277293b4a30b4569b508a917a61806748a4655631215012430, (packedPaletteRows 14 0x1a840528029013c481e220f102b8421c122d8416a40750112422d2084902)) [(0x014356a34ba87b2844285870a87b597063a237155616261021340, (packedPaletteRows 21 0x13804ba401ca01a211310478604c212a091304498124404a5a012c2046044ac0254812a0294a04a48252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27514713ab839668a95678a94196874bb975440012025625310, exclude, color 0x413769859a4035857a047a84797a06833281556216261021340, exclude, color 0x9a320134828a35ba8507484569658a031b39556416261021340, color 0x49833746b5708259257b60ba949013767298556113245021340, exclude, exclude, color 0x4aa3753b828904759a08bb974a903a7882b9556113241021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b71369809a80657a54a6358326b42413784597b5012025423160, (packedPaletteRows 20 0xbe004602230053480ba101d0206404d120a8884c2426109505048094b401d8106a0294904a44252112904)) [(0x31579a4716940869a4540857b2894280751876395612623023140, (packedPaletteRows 22 0xf8007810bc0455402e8115300a8a054442a2115104a8815c12260496d00a6102b022d6016a02b4905a442d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x756480174835627a283b7a53641347683b894ba012052923150, color 0x41603246358097ba835b679814a594726b78908212013573210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5198003794abb39a8a274285743b5877a95184566712032425130, (packedPaletteRows 12 0x1a400d0822404114098485c142e088cc8066103302195000a40)) [(0x36809b357591908a3127427684a659b5476184658a12032425130, (packedPaletteRows 16 0x3c045d4006841540809803ca02e2417110b8823c30260a13044b6405b08218116a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3287075615a956045a64a967164a47892189404123023138560, exclude, exclude, exclude, exclude, color 0x39a75306418073285a82674a5689764a5946509112032426130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x148a9936329474856b35a078538a67968b9257465601215012430, (packedPaletteRows 18 0x2f04038084a101ca02a4805202b8904c440a204f0c008283c111a0496c8086105302095012a02)) [(0x3972b0ba7a586854bb463a0763813271408427655651216012430, (packedPaletteRows 19 0x4f000f40078809a804d2026841140829402480a2210f084a8285c092a0254c8046104aa0254812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x89a148a3972385a7b97058a254374a95625745601123b042130, exclude, exclude, exclude, color 0x137ab65890953b8b9790a36a3598b7a54276556281216012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079b8950a63163948278382740465346975153b95a12162421380, (packedPaletteRows 15 0x7002f40018047a403d022a5017240989044442a1815090a8425b2025840aa02)) [(0x342650739468279458a5970a18ba6a85307197825613942021340, (packedPaletteRows 14 0xf04114204a0434c006404f090a8425c122a0896c8026105aa02d480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26a30971624589a48398254456834a1979a5157013062182360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x643061378a8134723529750465b5967a57b868a01214252b340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x194283697a8309a8563a4896a5327b7a649426755601271012430, (packedPaletteRows 18 0x704178047a404d020a500920238a05c412e1081044b8124404919016c2056045aa02d4810a02)) [(0x1932436b7a4909a586ba4836a5b27b7a649426755601271012430, (packedPaletteRows 15 0xe0826a00f4809a041cc00a500714038901c422e108104488091b080d8110a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1a37428784a4a58a6363729768025694b567a56301851012430, exclude, exclude, exclude, color 0x03b23484a75584027579a815271576ba64795ab261013613420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6738098bb41509a76463a58112548286745a56345b12023423610, (packedPaletteRows 18 0x1f8013500ba403d081e81133008901045026221310898824c40ae1807090b8421b2025480ea02)) [(0x01398a673b718750a4559384628412485b675b9ab612023423710, (packedPaletteRows 12 0xd0055402a601328099202c442a211510468245b20298110a02))] [exclude, exclude, color 0x518a2454764805360ba699658b7068158ab95b9213243032140, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x192302574b35586846965a74a7849b86973796820631012412350, (packedPaletteRows 14 0x70103804aa041c80ae208908458245c112e0484c80a6103b02295012a02)) [(0x2a54739a9a82635b13714879897ba035678789265601251012340, (packedPaletteRows 14 0x2f0405808aa1024c012500924038814c211a0917024b6402b022d5010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5647798363546a7381a5724a6802476898314ab102321021950, color 0x43507a2733847a9629486615971736949862a06851012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1487247363ba379048a1909581b59a89085a3a675625241012340, (packedPaletteRows 12 0xbc04352012810d280288434301a120d084b82454048d9014c20)) [(0x76594a9534a218a06b3768025ba987402385a2875613146012340, (packedPaletteRows 15 0x3e201f08178207c0225402e840728099205c48060917024b680232015840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6379284975a463915818b29a384725768445670021031612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x147b9257a38208565b470a4b8a13728071a39ab55642315013240 (packedPaletteRows 18 0x70053500aa403508128113300b9401c80a6280d12098884c422620950c028123c049d8414c08) [exclude, exclude, color 0x5a8078937945795b1a367b27a826543863a1b48102021321570, color 0x2a704957bb24894730987178a564830b483ba56319129013420, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138203757b67398a548b9a308a6259046b7427655641261012430, (packedPaletteRows 11 0xe080702074203a045c441e121308498125c04958414c08)) [(0x4b8860937593476ab6819a30317250754b1257465621259012430, (packedPaletteRows 15 0x2700130417500ba4055080e810d300892044809a210d10498603c242a0490c08))] [exclude, exclude, color 0x49507a6206173618b354a17a9b6a498b754618b213723039620, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197a0465834387b89b63a870786b9b09467247565621251012430, (packedPaletteRows 11 0xe080702178049a4034a012481520238884409159016c20)) [(0x1a7839756963b0a498b0a83798375b06897247565621251012430, (packedPaletteRows 14 0x70403810bc025540128415408692044808e241708468242409159016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b71954a48390483b1a5760275a61870264296b85627135012430 (packedPaletteRows 12 0x9a805d0812500520298a04c48262213108888234242a0911024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, color 0x09a3865367b094549a42b53b78164758a982787251012412930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x486109b473a220a6898ba36915627a85b463b9a85625153013420 (packedPaletteRows 13 0x98804c013d2022810f2806901044402208f09078421414060913024) [reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x087267924341a819280a69a187a13608b6371654397b2012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6b82108436a409b75462b3a7976a15a746b437560812013a23410 (packedPaletteRows 9 0x13808ba803d082681112808920448096108b044) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x19506725b3378048974a859b7489543879bba6370621012412350 (packedPaletteRows 12 0x1c040e012f005720268a034481a220d10868825c408a1215050) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x790687a9436a354012a455218768539a467815469012032126430,
    color 0x38a5245989a2436751a63710686748963a5923a55601241012340,
    color 0x74a7085953848903a263742a716453a6971953166012052124380,
    color 0xa19234978624136055a78697276a8482796798526504531012430,
    color 0x37560318a481709655449731259a8825746687959a12023423610,
    color 0x74a6528383927a44916184793a596270658918766502351013240,
    color 0x5479053476805939a67386514298a261478678a9a312023124750,
    color 0x48163a326553064a475814722758a6528719a8757901034218630,
    color 0x93204648250a937847a597a837651768945a28966515132012430,
    color 0x3105494896948a37a5860275a9861837206172385626145012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1090 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1090]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1090] treecertify1044_1090 (by decide +kernel)

private def treecertify1044_1096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xba73409b42691a035754a26584584916a7b83697602b012512340, (packedPaletteRows 16 0xbc405e042f004728089013c48060853024764052902524129108484321429084a824)) [(0x0936ba48176342a9b8a7b71380396b80956254765618251021430, (packedPaletteRows 16 0x9a1034900a404f110a884544112180904436103aa0094816a02449022411d1094824))] [color 0x92403179368742805ba64564775aab513784660139026521390, exclude, exclude, color 0x21870348593463074375ba6258799768a569706124012512340, exclude, exclude, color 0x2751b3458b9403b5683a067ba8a3068b9762556116247021340, color 0x87a15504a6806769183b175b6924698a92a4847132023923a10, exclude, exclude, exclude, exclude, color 0x1537038429365ba9b52b98485a9867a3ba69706721012412350, exclude, exclude, exclude, color 0x169a032b583194784b27590ba6908ab545ba856425132012430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 93,
    shareMany (0x2ba13043a758640892a8675647692875a313458a9611024715320, (packedPaletteRows 18 0xb8017500ba405d082e804130056405ac00d5000a40b4a022482d2116904b4605a212d0896824)) [(0x28510034ab7654639239a756477a2a453866948a9811029715320, (packedPaletteRows 21 0x5c00bc4045200e8417280690104502e1817090a8421b402d8416b0005205a502d2416908b4823a212d0888824)), (0x485a9736228a310b94ba4830686250745a69b8a55613251012430, (packedPaletteRows 19 0x26802f040f5009a013cc01e280f12078883c421e205702495405a900d2416908b4823a211d088e824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x374520834295aa763a68bb76997210a8b46b965411236012430, color 0x28513b430569705239a786547ab97a2b3286909411026416350, color 0x71a93408782458a27a495b92935b9a48378a965015321013420, exclude, exclude, exclude, exclude, color 0x27407569368589301683457469a8374949832b0115026127350, exclude, exclude, exclude, exclude, exclude, color 0x015b49b8a361605649756477858219432793897312026421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23894b048a57b693544978a3907360a8b17629855611265012430, (packedPaletteRows 21 0x59002c4016022ea0074803a1054a0064057120b8885c422e204d0c068220c04959016c02b5402280a90a0e842)) [(0x065987392824341a07a76278a9ba53a9819874635642156013420, (packedPaletteRows 23 0x6042f010d480aa10249006404f10878821b4015900ac02b5805aa0054816a02b4a05a440d2116902b4605a242d0a16842)), (0x32748a0479256019baba9692781a586b7759184a5643132012430, (packedPaletteRows 17 0x79003c405d080a80553004940544122108105008223404ad8050a8055015a5001220a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x93b0346186891065476ba493787a23782897bba112025723160, exclude, exclude, exclude, color 0x037a641874ab923b68ba90a7a9b680281937665134241021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x084697a4526b8049b5a3b97b56297a467a2357a1120231364b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b31684103a790854958aa89576b3297164497b35012025423180, (packedPaletteRows 18 0x1f040f8082c025d202e840728068841c212a0a09012a6402b0819600ca8044882242211214884)) [(0x583a239462a790754b7a29085616a7406896987a4812145013720, (packedPaletteRows 24 0x5e002e082290114206a011cc02a481712038881c420e208710228484c142e0496d0036405ac02d501691094845a412d1214884))] [exclude, exclude, exclude, exclude, exclude, color 0x08724a3753a17a649418570b684906873684a65121263023410, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0xb169324a037ba654657950827493a76ba576472012315413690, exclude, exclude, exclude, color 0x41538938aa9560527680267a940673597695367213412014580, exclude, exclude, exclude, exclude, exclude, color 0x3186065279a57482744a78557ab4826aa98b225012013413670, color 0x0b724369354b76b96a17a807129891a60ba2656143237012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x398a73687506547589406985b824037696743a6112521023780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7244b329765a8b962186403578a9b8a4791358465605123013420, (packedPaletteRows 16 0x7e003e021f004d28008885c301a1097050b8214c04a99010c20b5400a80892106890)) [(0x2378973956a471a2894ab05836a86b4964186a975605123013420, (packedPaletteRows 22 0xb80058802c0435200e804324049013c501e240111078843c412e1089042b6403b082d8056a8015015a480d204a890)), (0x23894079a4926852b75b4a1389ba56ba8134b8a65601523013420, (packedPaletteRows 17 0x58083a403d082248032020888344112180908468123b402d840eb00b5013a441d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x9a1534059a9b08353b6a56768b2869b28a16486142021421350, exclude, color 0x031723744a9885a397485b910a9520ba8ba7265142831021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2739753ab20a65584a10b63ab3807b916b27a65441275012430, exclude, exclude, exclude, color 0xa1404785a3580639686852417a7695928631706239012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89b144327324a6297b9862a871b058647a7385165605153013420, (packedPaletteRows 17 0x11808ac014d2026804d24048900441122047090a8215c092d9014c20760152a011404a884)) [(0x34b170239697aa642ba567b321585a4b794ab7165609123013420, (packedPaletteRows 20 0x8c021e009a90094200882342122089102498091340219010c20860142c0215008a028490424221204a884)), (0x34872073b296a142b84a6ba8619a584979ab14635607193013420, (packedPaletteRows 14 0xf10054809a013ca01e404110428485411259010c02b5802a411d204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x45337014aa648628ab875968a9384772865ab65107215023410, exclude, exclude, color 0x0615789434788305495a97aa7251a82381675a5162426021890, color 0x1732976484a347869a2bbab330a7b4684b9a756021816013420, exclude, color 0x493875842a4b957829367612b0781419b534856027513013420, exclude, exclude, exclude, color 0x097a252489874a1968a075374895077145a9865362321013420, exclude, exclude, exclude, color 0x8b973434ab76a9a9781b66270a6741416a9b756201923013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347740a81b5920896a86519b8562786ab951a4b75613235021430, (packedPaletteRows 14 0xf20094804a104d009e5005240088804410a0854d0076102290292214908)) [(0x734ab1079453b27399ab50387529a640785926a15616265021430, (packedPaletteRows 21 0xf8087c010d400e8411402198024a0224057140188424302e0a1704488214c09118408c02b58042902d4050910))] [color 0x38b1a46ba790879b293597263b6a50677965860124143231540, exclude, exclude, color 0x5177ba209850498a45869156a534762368714b8123031432750, color 0x317b4849458a2968950917572b9a8425b174856013235021430, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3544a802b6578014b58a75a9b7a9b4127849b09213032132850, exclude, color 0x7459806439729b84b3750a3856278b044827956113265021430, exclude, exclude, exclude, color 0x87690386ab55280645357494b524766721b4809111023423650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023a4187b9833975b859a790624ba072347b938a5611425024310, (packedPaletteRows 14 0x2f0085402198054a02a480312068844c2122048ac20b60142c0212110904)) [(0x074b518633a649208a3959a62748ab936621a9b55615241021340, (packedPaletteRows 17 0x17a000c023d400e900f4207a015ca012181102486801b08216012a4084903a422d2090902)), (0x083944871a5729a5b15a37b06293a087bb728a355611425024310, (packedPaletteRows 13 0x178028a105d00a65013202488424408e108504445014250212410908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x712685703570453983a956729aa687a69312490416021421350, exclude, color 0x4b82731a7a5908538937aa5b3a8b7512739b556014241021340, exclude, color 0xa26147533b83948b4156768ab24786753682440011025725310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73614609a9b7065b87183457498257689528934bab12023523610, (packedPaletteRows 11 0x3e021f0047480092034481a2051090b8123308198040b00)) [(0x06792183a3958647485297a0a594a0672b3476985612513023410, (packedPaletteRows 21 0x178021a8035082e8051240b9010c422e2047090484244112e0845012b6805b08216004a02b4905a44212110904)), (0x0177238a49364b0a489296ba8516ab472b34a5675612513023410, (packedPaletteRows 18 0x30201804bc014d202e804f30079401c4426108d02428093b401d8410b0025014244212090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a71089673a075541a451868346487ba587436b312025423710, exclude, exclude, exclude, color 0x4b512346a878281b307658917a856467345a8560172a3023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x048a579394316374b8975376501abb2a7542549a5612129021430, (packedPaletteRows 12 0xc0254a01a48111207884343026120d04468214409219016c20)) [(0x09218354a943249a7658773085b788a65044a78256131a2021430, (packedPaletteRows 11 0x5e0226a00d4209a010ca00e2417108b64013082d5016a40)), (0x0821534ba39424a5768b99b850b9a7a0b85458925613132021430, (packedPaletteRows 9 0xf8048a40350806500d120788254241a0484c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4329598136a20437a74689a69a7a48698a69256018132021430, exclude, color 0x037655414a3378794aa8390ba74207a529a4556912129021430, color 0x3020ab8164989b6a9b8474082ba5689b0264545213134a21630, exclude, exclude, color 0x0359a146783a652a97975a07b9a209456759256412136021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ab89490236b304756748982a6546798bb2863950651012512340, (packedPaletteRows 21 0x15c001c0155400a9015420aa0144a00e4809110b8813c210e089704268125c048d900ec2026011aa0294814a02)) [(0x4823a76025766048358a4a7549b9a185691372a60631012512340, (packedPaletteRows 15 0x270013011140299013c501e240f108988114242d9016c20b60152a02d4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x368a7a2590573819b8b16492459ba7879b26a56401256012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x315a49a38a7b708516837b209a407839229b74355612415024310, (packedPaletteRows 16 0xbc084d4022900d420998014809a241711088483c141a048ac8056104b00915012a02)) [(0x264ba9b017a880973391a756915a83b6543975ab0612024524310, (packedPaletteRows 17 0x17a002c0216009a90074206a010ca02e481114098822440a20a11042480923200d8046a02))] [exclude, color 0x084b49aa53626192b819087768390a376258456315254024310, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1834a640952830984b89776ba4b593b7627639580621012512340, (packedPaletteRows 17 0x178201c020e00ae840d30068a034421620870c078482c090d9006c20760152a029480ea02)) [(0x12aa338279484796a9b15852689054687b465a195605361013420, (packedPaletteRows 19 0x17000a9005420ba013ca012481720238841c409e1201044b8214c09220252c80a6101aa01d4806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x429566331ba02154a489a9baa796b573a946265107372023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7390315486274aa9282605468a793636a598748011542625310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37805a36591a80154461786a9ab2478656259473b612023423510, (packedPaletteRows 15 0x1e202aa00f4807a1004c0224813108a8825440a20852c8086015aa02d4816a02)) [(0x378a903867151079b46965485b62478658296b53b512023423710, (packedPaletteRows 14 0x2b40078807a103d0082601528019205480a61203050a6405300a55000a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x21493a77b35a164680619a59395a4b679a45356012726023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2976845a8539714194b038a9ba6349687a1843655602125013420, (packedPaletteRows 11 0x16202f011340279203c301e0a0f04276403b00ad5016a02)) [(0x3b847a7289232649164128796ab04567875493865605351013420, (packedPaletteRows 20 0xbe001e022aa0174809a105d00aa6011280989054441a2115104a8810c1426048301296400b082d5016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa9855367154378496a86735b710289473796a64102123021950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7365204612740478b6a8b43986b818ba6979573ba912123031720, (packedPaletteRows 9 0x74209a012cc016500b24008280411120254c20)) [(0x468539a6237406748b748807591a5720956952a3a512123013640, (packedPaletteRows 12 0xbc1026041301075006a405d081a8057120b8124404a5a006c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1278a4936349075b5629062a7a848079a398a5675621315013420, (packedPaletteRows 14 0x2f04038041c0155402e840d280b8903421120889024b6805b20158416c02)) [(0x045b23a769baa957294180278a697540a317986a5642351013420, (packedPaletteRows 10 0x1a9009402298034a00e404d09068420c142d9002c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81504739376250496b559861ab12465387328b94b018027427310, (packedPaletteRows 11 0x560206840d240489024421a08530245809534019840ac02)) [(0x8a6b79b037076545a844315995612863724193866b12024321850, (packedPaletteRows 14 0x30815500aa402d082a804f300b9205c809e220f10878814b40198408c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x72393b8b4645a79ba7561258a4818a76352a16370601042512340 (packedPaletteRows 9 0xf8082a4044a026404914018121b20258412c02) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, color 0x4972a628b064895b74917ab3568ab756759a6a8102021651420, color 0x23347875a0691445598676197839a6a5476839a102025623410, exclude, color 0x75a6389098a1b8654a0562168097ba94a6b5856124215042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x87ab034934629148567952078619a452908b76a55623136012430 (packedPaletteRows 9 0x11a008c043d202a501710298284c10920497012) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x01425b897857839a14a37206b3890b674761556325162012430, exclude, color 0x492945a4770a83189a01769236870964a124865361235012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a8543927a4394a02b80859727a607b8939876515626361013420 (packedPaletteRows 10 0x7080f480aa0124c02250132404890244112204d084) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0523aa973478561978b293a891640886947a165241367013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a7885b43659034435a94178ba72b65a712759ba6712021321540 (packedPaletteRows 10 0x320115004a103c90222411108888244408e1207084) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07236982b718a34b1a7398a0a724a05989584a715645251012430 (packedPaletteRows 13 0x178209a0134c022500520268a034481a220d108688234408e1209024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0884a7429a2562058561920841796350698573464313731617520,
    color 0x79854327384261459a456270681a985a79281a755603136012430,
    color 0x9774268a49618390a58a43097650a7846a2461786512123031490,
    color 0x36582a7374921394a81a9536a98470586924a6786505271012430,
    color 0x98648039a3450a8565436a74476257816527a1987912023123540,
    color 0x847a28a44253156916753087a6939678417983466502125013420,
    color 0x8994403a75086533a5676941a2757162825678936314023127540,
    color 0x6475583276230948a2796487a7319a56351826a34801014315270,
    color 0xa10894348547a39896a10578732967a055a786196525231012430,
    color 0x9820a4a65704a6349851a89772357948181427966531236012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1096 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1096]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1096] treecertify1044_1096 (by decide +kernel)

private def treecertify1044_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 65,
    reject 89,
    reject 65,
    shareMany (0x1873294ab65809a54ab72076a8312703a48b95875631519023410, (packedPaletteRows 13 0x942039404c4826220d084b82123402d840ec0845805a21210916844)) [(0x24310a85995836408b975647b78216437817b3490912025615320, (packedPaletteRows 26 0x2b20155004a1025021e8055300790154502a2415110a88454412a205309068425c121a0486c20760452a0294816920a4423212290888824))] [exclude, exclude, exclude, exclude, color 0x18963037b7920459526793838716a67846b8956421512023410, color 0x3a4488751972036b62970595970743b89b63565128612024310, exclude, color 0x182b77363584a6a94017898752248697a459756031523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x342077583a688408ab156476459bba54ba54610211021625370, exclude, color 0x217b3409aa9448556b2b39836a7a3b943458b65012691013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0968324757a30a48965472918585a9417a9684a112026516320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a98241b37542076b790783a1a67960a89836a45564121b023410, (packedPaletteRows 16 0x3c0425402a8411280990134210a090504298095b4021804aa8025015a242d0a16842)) [(0x4296873a135b9024a890786a8a457b0a8123a6595611543023140, (packedPaletteRows 25 0x98807a8015080a810f30069203c481e208f10238484c12260896d0096045b00955010a02b4a01a442d211690274485a142d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b5a18634788594b2905a312ab74b063ab92856421315023410, exclude, color 0x24813785b709a9a56304ba95640b75b73a12556411273023140, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x1872370644a64959b88a939216698aa54832656021315023410, exclude, exclude, exclude, exclude, color 0x428a97343a153209b580a546ab0b8ab15368265126165021340, color 0x1742796338550a49a56788a5124897a32876565021316023410, exclude, color 0x427823a156997b96305789a5867985183672965011643023140, exclude, exclude, exclude, exclude, color 0x879052ab3460583a867b9544158a6471937b826132012417350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7955a3087b4308589a2a2b8768394134765479a32b12012413580, (packedPaletteRows 18 0x1f040d8086a042ca002480b202688454242e109505048093340198400b0065403248192208890)) [(0x2195647b07a3085b569836973b72494a567a57346012021413520, (packedPaletteRows 20 0x8c080d080e8115402a901244822221109098225c09220250d008610430219501092084844241291208884)), (0x4ab85389aba9075725429078631b410756957b2a9712312013580, (packedPaletteRows 23 0x27001340098804c0836021300954206a041cc022500d10838815c242e108cd00661032c019500c92064884242191214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x3b98476a917b60927b60145a4305467846289ab213231024730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1942705b343684a7b59a9856b2a19647a3a796525601315023410, (packedPaletteRows 15 0x14901e2401110a848441222084d0244610130211804eb0085404280a12212890)) [(0x24a89738b354174a85204596b19689a676b129575602315013240, (packedPaletteRows 16 0x7c803d401284094086a011ca01a404111078845c1226048ec08a6011ac00d2106902)), (0x13872046565b4899b57b738529b86a1968391b265601243023140, (packedPaletteRows 22 0x7040d28079203c80822215104a8425c1412091502446804308298114c02a58052a0294054920a488224229204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2489136579a58486a907a563a589a745497a865103136021430, exclude, exclude, exclude, exclude, color 0x76250457a838953b2985a8a1954a97138624706317012412350, exclude, exclude, exclude, color 0x839464437257725a01b585a789a968978254365101263023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a365206b3790858a199b4a6b5a16857458ba3417912023413820, (packedPaletteRows 15 0x1640131011420694004901a404510838484c14160250c0205803aa01d120c884)) [(0x385402b38587065ba67a4968746961a741795a4b6912023143520, (packedPaletteRows 20 0x2c801e200f02078028a103d0222804114028842c212a0a1304498120c04ada00ac20760102c02d2090884)), (0x6872013b439708552a74b9a6a48ba25747536a429412013563710, (packedPaletteRows 16 0x6e0036081b00835008a104500822807090b8425c112e0480b0095401a44211210884))] [exclude, exclude, color 0x0b5379828467b5539a480a9a36163507675a329121219076580, exclude, exclude, color 0x56b1a7a038905848894b7a7b249765b62754a90121028423510, color 0x085b324968758774a62a85096aa704681754649312315013720, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0b8437685ab8a4294ba631039a9104ba4a26865123276021430, color 0xa496023475807554a883a962677a89368594198112023163520, exclude, color 0x2a6697141430755a92068849430a68785a64295312712083a10, color 0x0a978a5093bb964631b5a4b9264875672a3498b121023423710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x481390296ab41ba674897328ab6ba384973ba4915602621013420, (packedPaletteRows 18 0x1e804f20208824c241e085702456800b08158106c0255802aa015404a92054842a4115204a884)) [(0x2179a5038b8386934baab769527754a3843a57b80612021415320, (packedPaletteRows 17 0x178801a10350206805328099012c441a2117084882424109e048901276104b0201600a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04a214653969437658a9853278870452897a565127139021430, exclude, exclude, exclude, color 0x89241a3757a7866b358ab89203b4a824a385765101625023410, color 0x3198723576b9a4b85692857b4b95869583b6760012021415320, exclude, color 0x13ab0347893b972652a429a7a89413741953b65205715014320, exclude, color 0x38a94356a42627989a7a157908597a72469a365101253023410, exclude, exclude, exclude, color 0x1ba93042b07a971487a5a7b236579b75a381b60243021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937100859457a82518b24765659abb137a3b74988b21034234150, (packedPaletteRows 21 0x138209c0836020e8115402190104501a210d0482809334019840ec08660132c001480ca0264a0324821210c902)) [(0x39509508b468b5474a161752a7329b67926479381821031236450, (packedPaletteRows 18 0x2b010f4204940049016240b108882444112e048ac2056043300a96014a40a5010250292214902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8499024138164035ab3a8ab6896574b2819540a513062562130, color 0x8b63434846957072a60ab526b8a1a94b725a859113712028430, color 0x76b39581462374945710658517295b86249a7b8021328036410, exclude, color 0x65a34287451064856a965a31587694274813a98012312037450, exclude, exclude, exclude, exclude, exclude, color 0x26b974461ab6a89184a5393a87398b768ab9150012024134620, exclude, exclude, exclude, color 0x3a0587839180a9b44b5265689bb638129634860245012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9ab5032577661308a19184249a8486ba3b36849a0652021415320, (packedPaletteRows 17 0x13a009c021d4022840b202b88124211a0a0d048b8212409060256d0076103b020d804eb00)) [(0x6348bba7645a90257911959158b23567875a94380821034234710, (packedPaletteRows 24 0x6e0036101b040d8086c015d400e811128089203c80ae2417110b8825c40aa0a15048a8221409296000a40b5015248292114904)), (0xb1305487398326079b5567879a4249b836a271b4a615021421350, (packedPaletteRows 15 0x6802f20178088a043500a6500912038213c0921a006c02a5010250212410902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015823a9b8723566a947b018a935794860547b955614231021430, (packedPaletteRows 8 0x7c08350812404f110984214120a084ea80)) [(0x08992374b3524b567497b610a81b315047b4b7955616236021430, (packedPaletteRows 14 0x2b01075008a105502228053280a8843c240a0905042a6104b02295014a40)), (0x093823a4b8a2ab7695b1b059a569374590a4b95a5614231021430, (packedPaletteRows 13 0xf8048980449022404d12018483c210a090504268123b081d810ea80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49573ba174208589463a85968293287aa86475601a125021430, exclude, exclude, exclude, color 0x495832b7297568b53a7b9293461095b3b643556011427034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17a8324142504ab985ab7568ab873675135b78625601342032140, (packedPaletteRows 14 0x2704038022a803d08225013120b84804141a0492c0896014aa0254812a02)) [(0x165a934b435078574268a96bb8a19274b9b74a655601316023410, (packedPaletteRows 19 0x5d02268047300a94054901e241111038841c40a212010502822440489840ac08b6011aa0094804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1b7382552467894620b757a613968543567b865041312032410, color 0x48652b6b9401737a395387492758a59b8576937102123015620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01356253a9b679838a782650465b4073595b7a417a12942041360, (packedPaletteRows 14 0x2f0089408a94014482e2085102884854212e0897024880943080d804ca80)) [(0x4a965b3a8a128b03759705b99750385ab12b973a5614142021340, (packedPaletteRows 11 0x55082a810d300694034901a404f09028281300a1480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x23ba77689b1083938286746564a39776a3b42ba012142046380, exclude, color 0x263309b56a7998b3a58714568b793119785b274018062125360, exclude, exclude, exclude, exclude, color 0x529305a678806428767481a46536947aa7396a9113052421350, exclude, exclude, color 0x523768a1930a6b3928596465a9378516b982a70014142521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1833426b42579a5b8479766b793074683a5b98435601512032410, (packedPaletteRows 15 0xe022b00455008a0455009e4805102984804111e0857024a8095308298114a40)) [(0x1a9b436743575a99ab58722b7160746826239a4b5601513023410, (packedPaletteRows 15 0x15022e6017280b9203480a2120104478214c091a0250c2086041300a15004a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x38b517695407b8a467a24a36a2b648786342b46101327023510, color 0x4a293985678417863878a37970a329297a3b565011625023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x139845aa6407594738b7a81652874a89723a565201913023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3851707949b268454a087bb863972b6089b236746411324023510, (packedPaletteRows 15 0x1e202b02174088a0154442a121505028242c09260254c08560152a0194814a02)) [(0x03267a5095a8a57467364916894284765547932ab911023423510, (packedPaletteRows 16 0xc2055401a5011240690144502a211510498424414220844c08b6015aa02d4816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x82397547906bb83768512657469b8a75483296a011023523410, exclude, exclude, color 0xa39706a7462087369a5127565849a6652439889411023523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389721345ab4528490ba78a15b2b7849594b85736501213023410, (packedPaletteRows 14 0xf101140879804c80961215048b8225c0926024cc2066043300995004a02)) [(0x4b9502379b338a87462957875a171684b13268940656012412350, (packedPaletteRows 16 0x4c405608130117500aa10450206805328078421c112a0490c2096045300a95014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x18577b44299a13a9651287ab03578664358a756306421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08653796154b271285aa4079637b89a8657745a64b13132026530, (packedPaletteRows 12 0xc2006010a8411402b9205424261097050b8225c10a60492d00)) [(0x02a8375943775246b91a9650b478912068796ab75611345023140, (packedPaletteRows 11 0x15080a8105402398044a00e2107102a8485414218408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a52767403643956a05192498b7605184895795112423037620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x293637a8859701a6408935b9528a0546941856975642123013420, (packedPaletteRows 12 0xbc045d0212804d280b8841c40a2108f04878223b402d8406c02)) [(0x291b37a6a58051a84780318972b409b86634187b5642523013420, (packedPaletteRows 14 0xea0134206a015cc02a500f0904842341086048d012b6805b08058106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ab5058a4ba09987b342678691429658473294586721013432510, (packedPaletteRows 14 0x32015420aa045500ae480f20278811c142e0917044b8212b40198106c02)) [(0x175a8b9040ab5b8373426797a1429a58453274986021013432510, (packedPaletteRows 11 0x45402e8411300590144420e0a1702466802b0819810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08426542775a9a397b80631ab2897a50839ab8675611253032410 (packedPaletteRows 16 0xbc0835400e8049280290134482e220d10868825c2412109705078241b082d8108c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x759683475ab9a671814638a642357813a47250b201021324760, color 0x167b537ba0644809a628ab15480ab5529a67b65231312023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23a70985436108354ab65479987a58b75497b268ba12031417230 (packedPaletteRows 14 0xb40058206c081601168407408098054a02a481520268884421060a11024) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x304678b31580587942856a78497956ab9637b60214012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a82653779440182ab407289b951406789845a615612563013420 (packedPaletteRows 9 0x78803c081e009aa013402990134422e0903024) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x197629839a042784a50287a14038678a7159356235165013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa31423a565709644b9073bb259787091a7b496a15612623013420 (packedPaletteRows 11 0x56802b1015810ac0446012e810740288824421220889024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a5937681206b45784b4b67898b543847b59160213021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x153087745a5804b69b952698b64673b9823764180623012412350 (packedPaletteRows 16 0xac200e0207008b4205a0454902a2817110784834212a0a15048a8225410920497012) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x436a27909650938387684571528a775136957346a012024145320,
    color 0x437a08568792054962aa2357348799a8559a31686511642023140,
    color 0x5a34673978586a0257a02891645905a38438129aa912462014360,
    color 0xa94881463455290267a3761a6789756a4735a9486501213023410,
    color 0x720883693569a705446195648a2275486a9357685011023423710,
    color 0x43153276a478467a9780692968a81a9749a845635602523013420,
    color 0x76802a854589037544376a92461641578a5369410912023136520,
    color 0x39148242a58949a678719aa12562398047645a326501537032410,
    color 0xa887643474069924a031672a9587905a6657a3285611253023410,
    color 0x3725607256089548aa98644a9758349a698a63120613012412350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1216 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1216] treecertify1044_1216 (by decide +kernel)

private def treecertify1044_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x98335107a718089432b4a57a3b2ab975289a74656b12421041830, (packedPaletteRows 23 0x4e80270411420a9405c4816108105008225c0919900cc4036101b0215500c9406490324201208c8c06442321219088c824)) [(0x096253875b48a9714384a6b960731561209874656a12534012830, (packedPaletteRows 23 0x3e02228413408294054902a2817110a86054142a0915044a8210c092d900ec4036043ac02d5012a40b460122125090e824)), (0x47537108a31528a056598669848a24b92b43ab690613021421350, (packedPaletteRows 20 0x4c103d201e880f4207a0454a02e405509098421410ad9012c2056043ac01d500ea40a4845a412d0910844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1937b6337482874baa924476054a86a59781365025152021340, color 0x2780456471831b20aba345894ba9a97582975801320135372b0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x257596ab7108374986ab62a8ba16748195465a6012042152730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a527439694a30845786708a199a3627056b26a55641231021430, (packedPaletteRows 23 0x5e00aa8413408b90144480e180d090b8215c04a59016c4056045ac02d5016a4075015a50212216908b46042242d0a16848)) [(0x497126048a4b0b3a513b778b59a9632ba67257645611265024130, (packedPaletteRows 20 0x4c044520268415408894044301e1211084082804111d9006c4076041aa0012206908344842142d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x8534196b6289075a4a48270a846504b939a65ba152162012380, exclude, exclude, exclude, exclude, color 0x2a94038713536814a14a587608456249672549a051237627130, color 0x7644806b1a73679525b40576423a2840a91839a132125031860, color 0x1477236356a203947a9881a895a669859a48556041231021430, exclude, color 0x5874a9024570451a9492ab838ab9b893139b706712032132450, exclude, color 0x23986047486327586907a384a539a8909576256111452024130, exclude, color 0x12a36973504825a34870a13a8936804959a7265421591021430, exclude, exclude, color 0x64b14582a87320997a8063717a38075678614a9522154014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a4b5630279a07983728a167843869a8a16294655b12034146230, (packedPaletteRows 12 0x9c081d022e6005280b9205c8086120f024461002c015500e884)) [(0x28330987b74967805765b145835b912a541984560912026164730, (packedPaletteRows 26 0xb1005804ba40351022810730039402480a62413110a8825c302e1215084a8223c090d9006c20360452c0295014920a488424229120e884))] [exclude, exclude, color 0x2641a74567b0b8933b9ab7395835b292a5456a5012127017430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x3a8049752a785604b6985963756b71268587b60123013213840, color 0x798163082354b74985462576b795547869456a9012132012430, exclude, exclude, exclude, exclude, color 0x2a30b4587633540a694a963275191a946746550712012712430, exclude, exclude, color 0x2346037a974583186a8a9275781696814745675012032162430, exclude, exclude, exclude, exclude, exclude, color 0x5409768638425307a9923581865987a945456a0312012716430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b4a173449a7089a39875108573a962691a872465651238021430, (packedPaletteRows 20 0xbe0016082e9017440ba101d022a404114078843c4112108d02446105ac02d5016a02b49002442d2112890)) [(0x13529a76b361895ba7289068575ba439571687244a01238026130, (packedPaletteRows 16 0xba403d082a6017280a89004442a20910c0b8484c21119008c20b60422a0254048908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x39259017685b78632a8975b9a465b873871b2a6103162025390, color 0x873a53061948924324856756758a596a927544a011234026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x147a049738498a8963a87133256795672574656601251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8250a7286973a4605378914687465931a865649ab013052142370, (packedPaletteRows 18 0x230045480aa203cc02a280f10818480c04a59016c20a5804aa02d405692024885a41251216884)) [(0x23b04896b653597086a2378a42465a3b961178399014052124350, (packedPaletteRows 16 0x2c015ca022240f110888444412e180f090a842541106024ac80a6104ac025240c890)), (0x2391a03b86a76b384ab7470a52465547b08b54a89812162015360, (packedPaletteRows 18 0xb10058207c081d200e840940889400c809a280f050a8123c04a5900ec2075402a808d2406904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x852910b7543769b38727a1b4653b9a41a45299a013042125370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28975034314b43a58987b1676b592b48576a72b55601231021430, (packedPaletteRows 16 0x2c1056009a810f30008823412120853024a8094b20298414c08a4901a42292094884)) [(0x1a458036b76498273625a7813a754864957257644901231021630, (packedPaletteRows 22 0x2f10154809a201d0216501324098a004412e181709088424c1226085102446105b022d6010a8085015a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6a758078146764523ab4087b8924650849186b2132123031470, color 0x298050867133ab98567b589b46a36479417267b143021421350, color 0xb6a7106254a014568b987a67435371843789484122032537160, exclude, color 0x79ba30b528404783487a257a317b8549a1456b9112032512430, exclude, exclude, exclude, exclude, color 0x29a79434a8275106150798b769608729189b456332164014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x582603947a90358a4489b17652a6379b867245789a11032721430, (packedPaletteRows 19 0x2e4017040b8088a40250822810d280690104502e0889024b6201308198100b00b5205a80ad2412910)) [(0x2840ba63ba61574037831934283958a57644a7916012052152730, (packedPaletteRows 17 0xf8208a4054c02a2413110a8825c30261203048762023022d6016a407501324819220c908))] [exclude, exclude, exclude, color 0x36516b5498283782a65903aa7b8507657b4929a411472021630, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a99a3032b07389a6572b856268b57648b15970116032581a30, exclude, exclude, exclude, exclude, color 0x589840637462389a471256773a85a9462479867011032521430, exclude, exclude, exclude, exclude, color 0x3a07804a4669a36275157b49463b56747ba5649211032b21a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x026193a84b3b79028a53b57682a64689a37736549b11025751320, (packedPaletteRows 17 0x19002a40450212501724048425c142e0917044b8213409118408b0095015250112408904)) [(0x08519268a6337b0929b3a57662ab8b839a7736544a11025751320, (packedPaletteRows 15 0x640229011420a9405c21118808c20260422c0114812a0244a02248112108904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39a855016484364957b407439a068573a7b5361122162032540, color 0x542a98083503946a97a4675748a2a48626374b0311021621350, color 0x86775065a9319856ba8448093a067843a347694122512032710, color 0x37992548654038a7ab56627a351a74b96472556011236021430, color 0x017838443a2a46574a60bab57875ab069273856316251021340, color 0x21663b94a85b733a955769476a894b27a7b9470013021421360, color 0x037b9488b64289377596670186baa3096bab556211247021340, exclude, exclude, color 0x68a8237b2539b87463576ab284134a78973a440011026561320, exclude, exclude, color 0x0325387a639b05879a9ba64a927a593bb2a7556411241021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b9319446a345aa7982465068ab97a09b1b516956123b2032140, (packedPaletteRows 12 0x2c08452022880f10428483c210e090f04438213b080d404e920)) [(0x08972148429364aab469806bb3a282a9b0865392561b316032410, (packedPaletteRows 15 0x3e8022900f30079403c901e404310848423b081d810aa0274903a441d2108904)), (0x089941b84572456a8743758065b987a09b1b217956132b3023140, (packedPaletteRows 12 0x3c0855081a8105240a8903c410e1205048961012809d2214904))] [exclude, exclude, exclude, exclude, exclude, color 0x093a267b3a784561190a58216b78a40bb764356415283032410, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x317b50794848a68a349b0a2b17048257782b356215a13032410, exclude, color 0x413752662b7a389a2a953b9a1690b745a735b56014612032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b18a5038491034a7748b4972567a98a5b6953680632012512340, (packedPaletteRows 16 0xbe005d201e840d40889802c4812220b108a8420c1206088304278120b02295014a02)) [(0x231b046896575890367985a724987511764a43b90632012412350, (packedPaletteRows 14 0x2f4007420b98044a01e48152024884442422108f042b6402b102d8416c08))] [exclude, color 0x2531a939457031b1a60576886b599b646ba244a401237625130, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x261805798657b337545a724489611469b478906932012412350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a04a84293670a59732867475649965a8163560172012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73650088ba1a3965295b448697b782475061a7436212123431580, (packedPaletteRows 19 0x3e201f04114803a10549016405514098900444121215050a824541126048cc8096202b082d5012a02)) [(0x3548907427598ba51ab84276906a3708a451a375b512312032890, (packedPaletteRows 16 0x3c104d1016810928089014c502a240909068243c0919900cc40661032a019480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85656214703659b3843967494a1478254798b2b012023731560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4638a9531840ba235a5481762956878a649b26955601231021430, (packedPaletteRows 15 0x3e0113004d420998044809e208104478125c049d880ec20360452a01d480ea02)) [(0x2697b4531860a793597b817683562b59486a82b55601231021430, (packedPaletteRows 17 0x58203a4024c01e404914048905c412e1081044a8094b20118808c2036045aa0114808a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4838a6316a59487a4517669a73978506b297556201231021430, color 0x2b45a789073695817b4a869a849637a4734163a102132062750, exclude, color 0x23873646a1049a83987a792a97a917545196a65104632021430, exclude, color 0x173a90598705b665b7819b89577364894263706241021421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb76400852a1983657892769a6584b13764534915a912032532180, (packedPaletteRows 15 0x5f002f4017880bc085e012f004f4207a0424a002281304898225320014814a02)) [(0xa769708651a438057543478ab9a4282641a184962012023536170, (packedPaletteRows 17 0x17808ac013d081e811330069400c80ae211704858121c04ad9006c4066045aa02d4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5670082b51a1597b4276b96a47136749b476aa9312052432150, exclude, exclude, exclude, exclude, exclude, color 0x3764578525a906960a69176843a0827589a4742112321038560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19735496987528374368a516b2679a83479236470601021421350, (packedPaletteRows 16 0xbc042d102e81091104884544116180d084582454112a0491012b6405b08155016a02)) [(0x04397a8186b68238279713903a569b90456254765641251021430, (packedPaletteRows 14 0x2f0089420a9803490264055120788854411e121704488121b0829810ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8575672b7865a3613946bb6481045728914372a102123034560, exclude, exclude, exclude, exclude, color 0x24536a57a59b3874769a49761301b9264ab81b9102324031570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x76881b7a3b4354b06947a4065ab25480a972327b5613126021340 (packedPaletteRows 13 0x138207c083e022a900d420898044a00e480310886404b10218404c08) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1397b1846b40986a35786705294508397bab856225146021340, exclude, color 0x03b27894b386453a9b8106946a9b79380653b65126241012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b5640b1b3484959a8501867786a3a96804248655621235021430 (packedPaletteRows 11 0x1e401f01174409a103d0206500f108184254111d900ec20) [color 0x2a6734983a360487450985ab6840965a1457656512132012430, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x13406983498bb8749a31083b9607b4a62547656721251021430, exclude, exclude, exclude, color 0x04a9172686ab497b2789038961760a48ba89665132312032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b3a05b3864723b495617850726a89047a82a8565611235021430, (packedPaletteRows 12 0xbe0025082e810d24078844c411a181308468222310258406c08)) [(0x739a0461b82543a284961780b3a5940897a9a2655651231021430, (packedPaletteRows 16 0x7e003e081f010f8023a4045102a601124099015c421a120908488244410a60250c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1922a39a74063757348073188a762680492b58a256415a1021430 (packedPaletteRows 14 0x2f00474809a1045022e4055104684224109a0497012b6405b100d8416c08) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0xb57924353a465873627858965741678b3769406102012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5b0467112473078469a68265818a97895a443657a912032532410 (packedPaletteRows 10 0x1704174803a204d0802600d10868821c120e088f024) [reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x375a890143820893ba691456b297548b6a7673480651021421350 (packedPaletteRows 14 0x2f01078047a4015102e810b3006901444822211309028221410920493012) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5a7063892b315044a39285a6b417a31479b8b6370672012412350 (packedPaletteRows 11 0x2e2017040b8089a404ca01a240d10868824c242e0903042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x247a175980854623564509676378a860497a4631b912321031450 (packedPaletteRows 7 0x16020b008f28079012c24220495012) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa998340426a0387695a4827185863a16591a75467012032152430,
    color 0xa976345137a4a3269824a51780276988679984566501231021430,
    color 0x9576483a279573106398a206896540a9387638a78412152012350,
    color 0x937a308847642a365a984730685a9075986254765611251021430,
    color 0xa4780658356502479643714a4579862871529a659a13023123640,
    color 0x827694041a9632525371a564a8469538279392876701081531240,
    color 0x92874a065704a93a4733587669a78536429264590811021321470,
    color 0x5170825631835079487a2546879646a4893496a70632012412350,
    color 0x490a69361345a87768451780a839610549a879266521237021430,
    color 0x38954623a01a678a3862a0937968580a794175465642172012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1282] treecertify1044_1282 (by decide +kernel)

private def treecertify1044_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x094a81567319328405893457464672a38976238ab71a021521340, (packedPaletteRows 18 0x3400f4806a013ca02d9016c40b6105ac02d5016a40b4a02a481520968c0a44212122d0894824)) [(0x046b73958376248305753657469ba1a8b796b849a811024921350, (packedPaletteRows 18 0x340058402a2025082e601724038821c40a21203084282414110a084ac20a4821a212d0914824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06b13346a6372a780585b574682b7ab37ab5495411025421360, exclude, exclude, exclude, color 0x0b154678286337b548a3405456a63b07357b879122861012340, exclude, exclude, color 0x259374a2678049894a607a6a838b04737849565131215032410, exclude, exclude, color 0x498717b895320b53aa329b83576a57981798656026162021430, color 0x984a306316446125a2a087375958790629847671a3291028430, color 0x3a7749a168923876a93574628a8b6394923b440014021621370, color 0x0486a17357423a5b8872590b45a774890a549b9123132021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b4198354768703b456870a926a519b3838726915612546012340, (packedPaletteRows 18 0x2f8017480ba105d009e480720208884c211e0a0f04878221ac01d5016a4004a052441d1214850)) [(0x0157a6392983524607465987a184aba683671895a712325013620, (packedPaletteRows 21 0x181048905c41161817084b8222b202d8816c02b5805aa02d4814a02b4a05a442d20568c0b4485a142d0916842)), (0xb57613494ab3a2380916508756957762b269781489321240143a0, (packedPaletteRows 20 0xbd005e40030217808bc01252016880b402694054902a2807102784254142a090ec80a540025021120a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0xa479420738623a8947ba098b65278ba069a4765113236012430, exclude, exclude, exclude, exclude, color 0x9673aa59487035489793062587803a213846746121456021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x238a97369107538456865b494ab7295742b696b012036142730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08973258674235469a46798057b281a4805475965613216012430, (packedPaletteRows 17 0x178088a104500aa240510238601c142e0916c8096105ac00d5016920b48852412d120e884)) [(0x0957427963a534a69a81419570b258a047547ba65613231012430, (packedPaletteRows 18 0x2f010d4809a104d008a600d280888214409a109704888225b2021840e920b4885a412d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x08472394b366b3549756809a3815b80449b8556212619012430, exclude, exclude, exclude, color 0x0827374689a375049a46539a961497a5456a756213612012430, exclude, color 0x27865488a24a3693463b257a751057ba457b856013612012430, color 0x362a06595788409379814781514758742b546b0213036126930, color 0x024382b378a7691b6aa906378a9a7b046a94756413186012430, exclude, exclude, exclude, exclude, color 0x8a37029247a8561596a038979293450a634a556418621013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4238079a5894189033a7897624b16a376621357a0654012512340, (packedPaletteRows 19 0x26082f010d40279803480961215084b8244c04ad9014c20b6015ac02d5016a0294905a44092050890)) [(0x19789036684a382917ab8b479a256ab76426ba785601214024310, (packedPaletteRows 17 0x178103a204d08268047240088824408e180d090b8281c10a98406b0095011a48112206902)), (0x043b79b2a48337a56785465ab012480732a163b75616215012340, (packedPaletteRows 17 0x13900aa404cc026280f1209888444126205508496404b0825804eb0045404a80a12408890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98450362926714465837985789b46951347866a102123053420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b8a74652a54398068b496381a515784694361b57912023135420, (packedPaletteRows 14 0x34005880ba4054c02640450c018124c04a99010c0275403a80ad2414884)) [(0x2899305747a2a3b653a5964890b10a37b781a3955614215012340, (packedPaletteRows 17 0x59002c0145202288114207a0124a012180d090a82834049d9016c0285015a442d204e890)), (0x3a5b990227b6764ba4a7604785818a30b621753b5614215012340, (packedPaletteRows 19 0x1f000f40079003c105500a6281312098884c4126204f04468092b20158412a809501424111120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b9a1721896ba343a9280946378a068436b5a56512514042310, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09278314489845a6593727830aa074467152965136562021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a9b2569824486475b839506740396318945656123125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x173370866a4b9a851a5232b7426b4a3278b5273a5601615024310, (packedPaletteRows 21 0xf4408a014c9026280110498604c12260893042b8124404a59012c2096014ac0255012a0284902241252052884)) [(0x1643a90843b17304ab725568a5889756328a635b0621042521340, (packedPaletteRows 22 0x2f04038041c0135201e880d42099803c9026281312098884c409e180f048782144092d900ec20860152c02d2092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87392413ba4387b6a498578b92604727b89a165106265021430, color 0x28b54a597633217b6143b98409658b735b89246101782025310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x346a28585b678b4394aba925160ba498296ab69103132012430, exclude, color 0xa34b5963628934975a64776501857642a5761b5101234021a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43982b7a9a405893b7a561085aa32607828b15465611235021430, (packedPaletteRows 17 0x9c004c8026080e900f420b98044a02e2417110b8824c241a0892c2096013ac01d220e902)) [(0x069a297873b34a7052ab515ba883946b9b851a275611235021430, (packedPaletteRows 19 0x6042f004d4806a2035081a805330038a04c44122093102481223102d8410c02452022501d2416910)), (0x793a418784345b2062953309b8b230b946b894715616265021430, (packedPaletteRows 19 0x3f002b400f8207c083e02269003300894054902a4054c40a6105300a16016a0254a04248292214902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2471a6909878093457835b72a4b3586795329b680611042521340, (packedPaletteRows 17 0x58204a4034c0224803202689034440e208708488242c04ad840ec02a5805290294046902)) [(0x36ab705a938a0b3974b7657672818b52a26918548911026521370, (packedPaletteRows 24 0x3c801e080f00878026a4025080a804130099405c809224150c0984254142a091504248122310298048b0005202250152408904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x034975671458b20923646838a64b761567845a9122013537420, exclude, exclude, exclude, color 0x683148932829a4a9435762577a493897631844001a026761320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49b5183a47720923a709b8a470a35b9271b8556315249021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087741a545324a6a86793068b273587046ba94575613216023410, (packedPaletteRows 17 0x138108a4045008a481311098484c142e0905042a8124b082d8052a0294905244252096902)) [(0x074821954b939b6a86b95860b382b08496a834525612316032410, (packedPaletteRows 18 0x1f800f4807a203d081e8049280a89014212a0493012461053009d600ea0274903a441d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08417a92a439a7937872180a5868074a9286a56416362032410, color 0x275174549638a998a7801a6a37a846693485756016239032410, exclude, exclude, color 0x4b3852768a73184a2087a7953a4b87a7245b3560115b2032410, color 0x039a1294b684b79b8473b80a736409a387a6956216218032410, exclude, exclude, color 0x3894a47b0a6768142b0a9a7870823a923a64756112639032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b274085613406a586ba41579397b8a642524b78a813021521630, (packedPaletteRows 12 0x3c104e022e90013007940241412091102496204b08195000a40)) [(0x3b4a9071a8b60285378949267a5b927894b8627b4613136021830, (packedPaletteRows 14 0x1701174407a1054c0065015202088804411a18050249809232015840aa80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06ab9556143256098915784a3b9b62a443a8284214031231650, color 0x6a3275489695815ab49475375a1267483896b80012013432650, exclude, color 0x4b760819a709567564526b463a2a7413a52739b312015432760, exclude, exclude, color 0x0a375684ba654803b68413769ab2428573ba578213021521460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b86527396b0743818b535467aa2575964372b689601214042310, (packedPaletteRows 13 0x158083a405d1016220708408283c09160250c80a6101b00a5500aa02)) [(0x48998a612672743083a5bb05466150ba7563179a7b32124091320, (packedPaletteRows 12 0x4c102600a28411402a9802c80ae0a1701276202b08155010a02)), (0x853617832b529430a47ab05947165b785a4975689ba2124061320, (packedPaletteRows 15 0x47002310118200c0846022a404912038425c112a0246c2036010aa0254802a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x467b52123714387a8350746965369523b647889081214052310, exclude, exclude, color 0x943537680256198a96784ba6b8a54751a4873b41021230a3920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42918a7374b0379858a54b9271a65984792841b75603132021430, (packedPaletteRows 10 0xa8415300194034412a204d08408223409258416a80)) [(0x5823a9018377095344978a56b4a2749866318a240615021421350, (packedPaletteRows 18 0x1704178086a014cc01a404f140688154241e0a0f04878215b202d8816c20b60152a02d4816a02)), (0xa371bb661a7426593782495a83b05748624ba1765605132021430, (packedPaletteRows 15 0x56082b01158044a2024902e2417104984804110a0252c8086102300a55008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75345768014685a37624949a62a978986213a8a102351032650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96378a9241a8091453712073b5a0a897447a25685612563032410, (packedPaletteRows 18 0x2702138089c01352022880940279802480aa22110c028424412119016c40360122a02d4816a02)) [(0x6a304765a79952801453786428612587689673b1b014023123540, (packedPaletteRows 13 0x13440aa10450096501314038484c1426091304436404b0091500aa40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x82ba08a3690954b864712456396ba4925b48356113052423910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x563382b879598744a73b9725a1b74931b12b94380605012412350, (packedPaletteRows 11 0x2e082f020d4806a20350806805709088424c12298404c02)) [(0x21850987b2386746537a7465b4a3168944a762180635012412350, (packedPaletteRows 14 0xb021330059404c48262213102a8483c21220912c8086104b00a55012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6475873864236991b353674ba10245874597ba9102123015860, color 0x7395498a547393baa25b96b10179b514ab3575620241a014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a53b728b41246054798935a7b9a64978b8349ba512123013420, (packedPaletteRows 11 0x60403008f40268824c241a10830486812440499900cc20)) [(0x06853a72b9417b608a64b836a4b499246a77392b4912123013780, (packedPaletteRows 13 0x18100c0255081a804b30059402c9022220304898122b2015880ac20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xba5806768487a5a9b407b16624157908475ba94211423021560, color 0x24b9b05680671479b86358248a5673913265707113042523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x093b6b434681795a9572507841687390678b95365622415014320 (packedPaletteRows 15 0x560806881542069801ca01e405512088821424060883042881253200d8410c02) [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x9b7609a8740459b7642a86341784721a5238453162015a12960, exclude, exclude, color 0x0454b05b9a843a866258378b86a2512358167a7112043632140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025a9453668b7041b3859b717a24375a9827b394b711028425310, (packedPaletteRows 15 0x3610228053300692054809a28070c0682834121a088d04248122c04a1880ac02)) [(0x4a58b0a37092b742793129585a37316589b178a36814042321740, (packedPaletteRows 10 0x2a901542009204c80ae2417110b882331015840ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x43917a372764a5932a06578960853756239a789014142621340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x03814714a8367a924a695720ba2a7064569741585625139031420 (packedPaletteRows 15 0x5e020a840740289203480a228131108860441222088d01286405b10218412c02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x3a98b8264b35593642798a1665a3172713ba506704012512340, color 0x465687827906a745307547ba0a835125a3418b9113264023170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x54600693982a2b856b75423854183947b168b3797a12015319b20 (packedPaletteRows 13 0x178204a4055102a480d20208a05c482a1807084a82854122a0895042) [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x9a20a97b431064725b4359887a542a983865ab8213071513270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x84940a3725b15704868b95635362694abab3869130120a1612450 (packedPaletteRows 10 0x1f10118108c04460112804f280b8883c241e1097050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x09a27383a218951478092a9756a40934975a165428351013420, color 0xb7901643256097485749a9a163784a864a5b2a0123012523610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b4a30594726b43189a0375879587b694ab492715616261012430 (packedPaletteRows 12 0x2c045d202e841540239801c48222093090884204141a0855012) [exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6437796b5105984a271530972ba04b368956b4288a13241023670 (packedPaletteRows 11 0x36082a8413402390154481622170c0b8480c14060855024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x94752085a62698074832932671a624819a7764350715043135820,
    color 0x127407891a34530a8a8798954626767955a863216034021521340,
    color 0x38205988547647a094a67971635a2618973a64180612053132450,
    color 0x822914653743a57094798568a82769a42914a7626503135021430,
    color 0x9480a965367658409544851772a37182626798130a13025123640,
    color 0x6a23745a941342657263102782946938a18763549501587081620,
    color 0x5a4930675756093679aa38612689274a884371290814023124760,
    color 0x875a0a563301897493a7842591a143867632784a0625012412350,
    color 0x2448739a8973a04a593615725a883956712796587601042521340,
    color 0x04137516845360778a9a964897a368a958a935216024021521340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1288] treecertify1044_1288 (by decide +kernel)

private def treecertify1044_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x014a925862934321078a57467869a37a8919a648b613024715320, (packedPaletteRows 20 0xd000d022a5005108584834212d9016c4086042ac02d5016a40b4a02a421520968c0b4425a122d088e824)) [(0x0a2ba2b979583714021857464596a934a87843a96413021715320, (packedPaletteRows 19 0x680228057280b9205c8096220510888811c3026048cc80260432a02d280a908b4821a211d090c824)), (0x29b47308742b185923ba6750a58460356b8836975616421014320, (packedPaletteRows 15 0x4f000b010f4801a204d020e6009202a8843c212a0916c0895204230251086824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a4107324b805689538953ab857756ab8654b8122172014630, color 0x742061549317a9305685746a4697986a3596480213021a21370, exclude, color 0x31a94708872383529a2a62564a6b3a7848a9656015471014320, exclude, exclude, exclude, exclude, color 0x0957849268512a403b95746472b9397834b588b613021615320, exclude, exclude, color 0x9a234581a967b538657466b594786b932693840014021721350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a998653847b408ab2572061b719608971ab67982612342013540, (packedPaletteRows 16 0x3c401e020f00554804a20550206404914068822412119016c0255805aa015280a902)) [(0x315a86b9894540ab82572061b46a905b69ab13582612342013540, (packedPaletteRows 32 0x3d001e201f02078088a400d0226804d300a94024501e220d102784844211e0a0f01276403b101d810ec0275803aa01d480ea0274a05a4411210e90274604a241d090e842))] [exclude, exclude, color 0x87469ab3935b4b79a5106b71460785359861726212342013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0xa8943245b65a04b9295b08632175089a7b93a65116326013420, color 0x3698a48b97b3419525120677b49868b57136826012342013540, exclude, exclude, exclude, exclude, color 0x0a73954b36728506216b77a38483abb8247a346151482023510, exclude, exclude, color 0x29b0406a15837215b48a79464ab87978a546363153023728510, exclude, exclude, exclude, color 0x04573456873267a596a2073864a0582a1985789112342013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0738a249674b3a489b89b036a283719b804492785616216012430, (packedPaletteRows 11 0x1c902a210ac8056042ac015500a91054842a4115120a884)) [(0x01a85283625b3b748b49307aa78b67b6a0546a585617261012430, (packedPaletteRows 21 0x138103a2025008a6009202988814420a20470c098484c140e091301296404b02256004a80948442410d1212884)), (0x082182b3653a3ab74ba73a80a7b68940768467825614162012430, (packedPaletteRows 16 0x9c022480a6209308438244c11260484c8076044ac015501291094845a4115120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0149873a5748296a82067235967968543678956412351013420, exclude, exclude, color 0x083532a4769853a719860985677a09464697556214231012430, exclude, exclude, color 0x0a73325652925864a889a7078a94087548a9556114316013420, exclude, color 0x04193768567a43a5725a0936a88a04564582656218132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0645a38683a7a547945b9420178967056261358a9212312013540, (packedPaletteRows 22 0x2f020d480894054502e2207108884844212e0a1504828213c092e0248c8046045b00a16016a80b50142442d2116902)) [(0x329ba805a634149754578610918a6047654789a36721523023410, (packedPaletteRows 21 0x17a003c8055200a8105402b9805ca006481720288a044412a121508466405b022d804ca80b4885a422d2050890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x32b4776b59885954810b7a9786047668495b39a121523023410, color 0x283b9066b17740593a9678358a46a82b5782b07112013538260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26803a4934575a4569028a81745986175a89374012a13913520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x259043696873827057a971ab465a58b3913b67a2b014052126340, (packedPaletteRows 19 0x160822880b402892054411a120d084882844109e049301286401b00ad6008a8064883241211216884)) [(0x2b70b3695a387230489a416b46563895115a67829014052126340, (packedPaletteRows 17 0x58205a405d022e804f240a8881c409e180f05078223b20158056b0085405a80a12094884)), (0x92570046538984b76ba189724656781353278156a613042129340, (packedPaletteRows 17 0x13c00bc104e0127004b2803901045016120d024b6405b008d5016910b4825a40ad1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa134980b78506a927b857a3554a982327854990214013235410, exclude, exclude, exclude, exclude, exclude, color 0x53b76687b28a347aa471946513ba58b25317880014052126340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b789347a85b14a59459a77a1b201847663a49b55602315013420, (packedPaletteRows 18 0x2f8005a002c4035008e601124069011c4202208d102a8420c109a0250c8076015aa00d4056908)) [(0x2583a906a7286902314b74796848549764319b860613021415320, (packedPaletteRows 17 0x58085a402d02168053110686054242a109102476405b0229600ea80a5012a412d204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x82735295487a6219986a65787a59384368a7560013021415320, exclude, exclude, color 0x3a45017968164a6b28b58b6946983aba8452992102532035410, exclude, exclude, exclude, color 0x098443b3ab950498a65261577596141b46a8957622813013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47b2a05935682a7346910685b7386970ba86b1975614235021430, (packedPaletteRows 19 0x268013004f4808a2044900a4057108a8815c1222088d024a8095b100d8110c02a58042808d280a902)) [(0x3a497198684209a3742780a5ba1760a8785726415615265021430, (packedPaletteRows 23 0x1f000f40078203c081e021a9017408aa010cc0265013202b8841412120496c40b6015ac02d4816a02b4a04a44252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb41245a756836904750ba36842087ba87315267122381031540, color 0x04a237856458709769a5231549894aa69813454122316036870, exclude, color 0x37aa58729b1039ba569b27889ba564b28197a47011532052130, exclude, color 0x68ab043724159803373ab4936a5764a25184708211052652130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0739519349828ab4367b70a4b873a07588217b955615241021340, (packedPaletteRows 15 0x2520228045240a88414120e0491012862023020d8056a4025014a42252096902)) [(0x2681304679880195a95ba64a217a7963839547285613425024310, (packedPaletteRows 22 0xb008f4806a0435009e5011140088804412e0a11048a8125c04ad8810c08b6015ac02d4816a02b4a05a422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a79629a6554b0315434b97a6314787a24691b4125072132650, color 0x79348078a632105964586a56482a6549942a706112031537280, exclude, exclude, exclude, exclude, color 0x04a8953a3523864b7b670845173706582b8a55611624a021340, exclude, exclude, color 0x368a779880135aa546992a860493282945a7856113527024310, exclude, exclude, color 0x8913059a480a869746526a7172a59854863276a311024524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5934734065802987b8697512756287945a985673b011023623410, (packedPaletteRows 15 0x5600a6811540249402480aa204d084a8215404a98114b00a4885242292088902)) [(0x5b44673035a0298a967a95126579a476528a56438011023723410, (packedPaletteRows 16 0xbe001d202e8817408ba0124a026208f10268484300ad6010a02b4885a422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x462987538bab60b5208a93a809a5488a9432656114312023410, color 0x2b8a59856935767a3b816ab99058ab8732ab964011263032510, color 0x412b53735aa4297a568a8b1560a9b48743b6256016312023410, exclude, color 0x453b3047462886679a512657ba654925ba763a8011023723410, exclude, color 0x417508a665892a72a909386a098745a89472656314312023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76992073456134b5a462a690ab2465081298ba93b513753027160, (packedPaletteRows 17 0xf8807c040d102a811140299800c90224055108882124090a0250c8086204302115010a40)) [(0x28435084a719067587b19724671435869a4b5928a612362031570, (packedPaletteRows 16 0x3d004d1022811740249401c80a6280111008822c2126091704258125c04a9900aa80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x276b843a349507a970a5695b320a56b7452ab56116231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25897358473019ab245b98a4a649815767318a526a02312013540, (packedPaletteRows 15 0x5e042a811328099011c421e2057090884204141e0256c8066045b00915016a02)) [(0x3955aa0187360287a49816b5b768426b872861340643021421350, (packedPaletteRows 16 0xbc040d202688134089a012cc016500f202a88854422a204f01256402b022d8054a02)), (0x65874a88145096ab3453b764b2a482756137b52a9a03123021540, (packedPaletteRows 15 0x36801b010d802ba043c9006404310288484421020a12c4026043b00855012a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1825b99568096334a9b2867185741628736b406435012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x098a4267623134708596754a4653a819782a5761b5130821a2340, (packedPaletteRows 12 0xd003d2026811340228882c092d9016c40b6015aa02d4816a02)) [(0x64a2306156837195b745089498a827406b85746aa912315038710, (packedPaletteRows 14 0x1b02178024a045d008a500524029015c408e0907042b80953201d8806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63b7595328a93ba998a62465846913124638b20015042146350, exclude, exclude, exclude, color 0x7ab95492206a57b3926b347b157648365b4916a012073431520, exclude, exclude, color 0x72605b18534a79a6290784653a8467b37842a8b013152421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x782502664a71893024ab8a9b687a3754631584670653021415320, (packedPaletteRows 14 0x1f800f8209c040d100a211510468480c142e0252c4026040b00a55012a02)) [(0x415903ab2838a32067b6942869ba9b45353764980612051451320, (packedPaletteRows 16 0x4c102602069003402b9404490222817090a84244111e0494c4056043b009d500ea40)), (0x715a03b62838432099b4b72968ab8945753784690612051451320, (packedPaletteRows 16 0x7d003e201f01034801a0154c01a5015202388234241a1091050b8225320158114c02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47b87a518762a0138ba2956403568736b42782a1034126b5310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a2301878155674ba6b4a98796a24ab8641769280635021421350, (packedPaletteRows 16 0x9d004e202704138048a0455008e5007202188834241e108b0505824432009810aa80)) [(0x75265b984a72b39a1498519b8a43a5b8413984ab0603021415320, (packedPaletteRows 19 0x3f0023100f8207c083e021f008f8025a040d009a600d280692034808a18070842824132009810aa02))] [exclude, exclude, color 0x29375814356b09b8751ba8a294a9462346a7906136021421350, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23a5046b35716803497687a2456a9a95174829a47011032425130 (packedPaletteRows 13 0x178802c105d200e811728088815c301a1217084a8123404ad8816c08) [exclude, exclude, color 0x0a58692b65b4089418463736a9375928431abb91220a1831260, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x0378491987647b4293b405b968a806157639865211263023140, exclude, color 0x4a20189653b0948a27a38b9387957a14752a906311052452130, color 0x94b08a5b3123709a7a41785a69388712b954660122034541230, exclude, color 0x095b572784862112ab950947157306484b8976a314132037850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b44a86698b26047a839151625792ba8435a84965b11023923410, (packedPaletteRows 14 0x1f0417440ba041d00aa6015140a88854420e204d08428213c091d900ac02)) [(0x089b63475a924085a3891616257a48b594238b959b11023523410, (packedPaletteRows 12 0x7c403d2022810d300794034411a20470907842141119810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6b7905a35102874795396a2a6898b673aa2963584811025326710 (packedPaletteRows 11 0x5d202e8817408aa0104c022108305018244409118108c02) [exclude, exclude, color 0x72506797162884a0429b5694698407328457648311532035710, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14b87b459620a48950a12926357386a5ba9158365702731631420, (packedPaletteRows 11 0xe200f0089402b9403c409a181709098125b100d8112c02)) [(0x163b72947375a08a508a198a791908a4742a95b75641235032410, (packedPaletteRows 12 0x6a4035101a810d40229401c120e088704298124b200d8106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x24a934b857606329b53970481b657708316b3a566812514014320 (packedPaletteRows 11 0x56800b10058102c04452022501524078824c241e0493012) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, color 0x8049277a491368054ba58b994a57b248b257460213013512790, color 0x740a68532725b8b5180932a876843b97365476b01452131a420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x69034292ab8148507b78ba63356a8749679648a25013012712430 (packedPaletteRows 7 0x36801b200548018220c10aa048f012) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08153976a342ab9ab8027385476801a9874616512736a013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x273a405985780b2a4b564a6982757934813b87690613021415320 (packedPaletteRows 13 0x178109a40350226500724088a024421220530c0b84844142a0483012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2ba80919530a2464574529573681378566a9b8718612034731a20 (packedPaletteRows 11 0x16022e880b4086a0104c026500d20278484c210e084d012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x689752023a4402a188435917a65797a8561754360913023165820,
    color 0x7a364372594a8590654629a4196875716918a6278702312013540,
    color 0xa73806949378390152a647826547536a192568715014052126340,
    color 0x8460437389212a904596a526157a1958495748630a72013513420,
    color 0x745209a4759a08652284678a61363781535a76919612034134520,
    color 0x31a273029a6946554964726849115847647695a38a02013713520,
    color 0x85a0965744826036a2415a576397386193298a760914072125840,
    color 0x295a0821303a72974457a896845a8674937598616013021451320,
    color 0xa8349439a814502572a7866215776859419746a59502013613420,
    color 0x0534851638a2704a99618542a69239a6818967346075021421350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1312] treecertify1044_1312 (by decide +kernel)

private def treecertify1044_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23703954b695108374135647a847969a7484a9868a12021615320, (packedPaletteRows 23 0x16200b01174803a0104c02e501312098885c302e1217084a82434092d8410c08b5805a902d240a90854825a122d0892824)) [(0x42b3a03665979203b7a95746865ba795b43a3b471011021425360, (packedPaletteRows 24 0x4c1026021a90054082a014c9022211510298284412260850c807610330221600aa80852042482120908c084421212090890824)), (0x42a36039658789037b3657469864ab2a149a98521011025425360, (packedPaletteRows 19 0x26081e840540839015c412e109105088223c09159014c2076043aa02d241090834824a301d090e844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a7197a338426045259025979316b807ab5674915612365013420, (packedPaletteRows 24 0xbc0155202a8413408aa010c902e404f120788444412e204d0c068225c04a1900ec08a58042a0292214908a4814230211216848)) [(0x03798a25432a714665b2507bba69387b0194b6a85648132012430, (packedPaletteRows 22 0x2f011740899403c90064055120a888544122108f048782114049d810ec0285400a902d404490254482a14050912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x73405a376a58043489b82b6758564782a146728112032615430, exclude, color 0x4597b371a7408a59ba052218b7a08b86a249765126465024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72460197a0893ba88365265b475746a26b5494a311042825130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082933b568742a9a7b91a8b0b9a28740ab849ba55614321013420, (packedPaletteRows 17 0xd4808a0134a00e210f104388114301a120d0847822132015840ac0855801aa01d240a884)) [(0x08a93247674b349ab987803bb213819b807478965616216012430, (packedPaletteRows 17 0x17408298054480a204f050a8122b2015840ac0855802aa011240a9105484224115120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x4180236773a854a7b86a497b71809164936abb9210213423870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09718347a4b825a42b930b25874598b73ba575621a153013420, exclude, color 0x4a3a3291576983679108547798a680794a54656210235482130, color 0x01a72386b43298b47908aa289b84b70a395ab56417321013420, exclude, exclude, exclude, exclude, color 0x3a692037b249ba5987a60a295604695a46ab956114321013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a950347928368b4579b826a8b1697a462a368190635012412350, (packedPaletteRows 18 0x2a9015420aa041500965007120b8883c212e0244c8076105b02016014a024488224211204e890)) [(0x92187023435b162a4956598738679b8917a846515604325013420, (packedPaletteRows 22 0x274013802aa1015021e8043240a89004442e208d09048420c122a0496c20160453009d5014a02b4905a44092114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x4a738b2a7932b51a673066125a964b85b431756204157013420, exclude, exclude, color 0x5298031545649a8673a9546a9704a1a73186468120623723150, color 0x039a7344b15b9752b7910a276a532896a465b65146531021430, exclude, color 0x0a123464a797a1392586950859503a9764a5265123417024310, exclude, exclude, color 0x347501672a487658346a984296a5971a495a3a6102523031780, exclude, exclude, color 0x783086425178a97695a365a67449a831a649806225013413250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x053163287589a74b47929768465674b98982b6348a10152412350, (packedPaletteRows 22 0x340178200c0806012e841340239805490064047120388254300a1215050682254109a0486c8036105a80ad2216884)) [(0x05396328a5876a3b4792964846587a6431823b977a10152412350, (packedPaletteRows 20 0xd005e08030201804aa405d08265003202488414241a0851024b6405aa019404892074825a40a51216884)), (0x0571932a6583784b439287ab4659ab738832b4a6ab10152412350, (packedPaletteRows 22 0x3400d8800c0806012e840d28079200c80a2204d0c02848342126088f04276103b00996012a809501324821220c904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23758ba86ab73593814294566043ba1a9654ba5012172076380, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38a4029752390489b747ab5851b9732a9b518601b3012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795890432a76614a815b8532b7941987613476595602325013420, (packedPaletteRows 22 0x1f04134809a104490224055120b88804412e120d04848120c04a99010c20b60422c0255016a0244905a412d2054884)) [(0x39a7204b4853146a9b86a227365b59a7481465b95602851013420, (packedPaletteRows 17 0x79003c021e00a6901340879803ca01e4041104b8424410ad840ec0816015ac021500e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x724938156a844ab7065381a7604958b97a368ab120312623410, color 0x072389a4a615979653805a136224796a794a665134125021430, exclude, color 0x3514a7895366782685a6246508913789a1345b2102492041360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x248506958979abba754a26987131ba7936457a7102614014520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2753604963889041893b32974a86357649721854a011052452130, (packedPaletteRows 18 0x2f020d4807a103d022e220d090882844112e0256c2056045b00ad6016a4065015a48292116902)) [(0x3ba4680b793690a2763a21b31b3a55674951a7b80812052751630, (packedPaletteRows 22 0x134017420498024a01248092028890444222209310268603c241a0853012a6102302118052a4065012244112108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x387410647a028986252948b9a18757647194aab613032921630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x439100596a82b347368576a2849b7638498563a48611025425310, (packedPaletteRows 15 0x56021e8415108b8825c210a0885042b8124c04a58404c08a5800290292414904)) [(0x2b89364779810a3857aa094a217079a8339a48275615425024310, (packedPaletteRows 21 0x17c002c025d202e84174083a0134c006480d120688834421a208710286041ac02d4816a02b4905a422d2096902)), (0x073951834ba8965276b6a0b48523a07b8a2187355614241021340, (packedPaletteRows 16 0xbc043d022a805330099404c809a22110c0384244142a084702468091b08094056920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0387150b692657a4b37ba63a2b58a4329a78449124061281560, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79259138356a765b720648b4a968a475948635270610312423510, (packedPaletteRows 19 0x3f001f01134809a015490062111084a8285c1212084d02426104300ad6012a02b4881a42292096902)) [(0x462a78a9b53547945201483894a15796a93b56270610362123540, (packedPaletteRows 24 0x6a403d081a8111300a9405480a2240710888824440ae121708498210c09260244c2086045b00ad6016920a4885a422d2086902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9a2354876a248a7904743869675981589736206110362123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0839235a9142b6367ba1a980b856a740b9846a855614231021430, (packedPaletteRows 13 0x1548099011c421e208f08428243c110a084d02496403b080d8116a40)) [(0x078174384ab9346a96bb59383ab826209a8298b65615125021430, (packedPaletteRows 15 0x61003020f4807a101d020a80432809920244812209304846405b021d500ea40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a582a14b6b0784925756687b22a894b76b5856013135021430, exclude, exclude, exclude, exclude, color 0x07439b2727ba65a789a10a25b31a045b3b54656416326031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3785a9047231085895aa259bb518968a321a9b480643012412350, (packedPaletteRows 13 0x178083c013d081e810f402288124241a108304468125b2025840ea80)) [(0x138a9279a7b0486835b40657b76a5783662453985651214042310, (packedPaletteRows 19 0xe20070107480ba0414c02a480d20288901442261213084b82404111e0494c8086045b00ad5004a02))] [exclude, color 0x0379b642a8156187830692958aab0978b1a6556452123013420, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x97150735281836a7342744b68984a624a6b7806635012412350, exclude, exclude, exclude, color 0x792547630468817663859b8697a7292a8435759101423023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a2946349b87519365780a6ab2b5860a62437a95613214024310, (packedPaletteRows 14 0x2f0091240989024442e20910c078481c2122091704488214c092d500ea40)) [(0x59b19ab735a246932a8086474658736a9b6874326010152421350, (packedPaletteRows 16 0x7a401d0826811340219400c80aa2215102884244112e0857012364013080d5012a02))] [exclude, exclude, exclude, color 0x01a66573944581b45a280635a997ba088b46a39217412082710, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x329b8a531689a58b5492046590814362b94a878013a62162350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x781509623784836193ab4a625473a7594a4673180652021415320 (packedPaletteRows 18 0x1f04114208a045500a6600b20298844c40ae1217050b8095b20258416c08b6015aa0014816a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x78140536486517490189a572284596b23764559130723623410, exclude, color 0x2197355476a891648a7a3576086957764391565402321013420, color 0x24a5979703646794a683186574189a5814a7286102532051730, exclude, exclude, exclude, exclude, color 0x5ab24a3606843867672a476327859a812437a7b105351021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25305367b9196824689b45b8247679845a4b98131010123453620, (packedPaletteRows 17 0x158027a402d0216804f280a90154409e120d08498245410aa0246c80860452a029480aa02)) [(0x215b063539876414689765a785b0847253425b819a10321723460, (packedPaletteRows 13 0x17a002c0425082a810d300b94044441a211504878215b2011804ca40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x32956bba6365584891a941a8805427a2583460b110326423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3845267a2b4056319a8b0489789349a0186469a26b11532052a30, (packedPaletteRows 12 0x3e003e021e8111402a9405c4426109705078245c04899008c20)) [(0x39b527682a405731478a0479b98347a018b429a86811532052130, (packedPaletteRows 11 0x1f002690134204a0144a00a2217108b824332011840cc08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0367932a8b1517b552a38839b79b8706a546765482195013420, exclude, color 0x793829743065a6891578452b178a6195b65836b012023531920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x189670943a7a52578b46209a65707a913381549a5623514014320 (packedPaletteRows 17 0x178101c0425200a841140869401c808a240f11078815c242e0a17012b6404b082d8116c02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x418037a6b89a2872ab0a9742063917813ab7665236418014320, color 0x64507148529a2b76b2597753983a876537456a9102034634120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x649507627327995a3108348a645a4260773249a6b811523056710 (packedPaletteRows 11 0x2520128411408590154412a109104898125b08258106c02) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x04b43765b427588a762a361878653b1286b7396510142321540, color 0x462926b887a975a808352a9b75601ab9375465a110748946120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x912704735a5b63475206a96b89181a906ba692875634512012430, (packedPaletteRows 16 0x9e004e0823008340249403c90222097102284824212a0911024b8091320218114c02)) [(0x2b946842338759b3aa58967a6511396a851a6b920604012512340, (packedPaletteRows 12 0x7c0445201e811128068903c422a120704276403b08258102c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x56a64ab30186453748973a848235762b8675198102021513640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x98081236a755623275970a18b496aa57496375464310341681520 (packedPaletteRows 10 0x2740138809c085e020a8411408b8843c142e0915024) [reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x80931537506425b967a527a5b8948637a1698b6127032821950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x174932ba4860735ba362309889160ab949b215675654152012430 (packedPaletteRows 9 0x38207a403d0826805528049011c422a1805090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3967a2b7a695482451084925b36084576b6739158910321513720 (packedPaletteRows 11 0x1e202f0045408698054482a2215108a8825440ae0857012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x95360778280649714b58a65bb2834634b617806153021421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26089733579648a35b0168a5b8254b73613426574610241721380 (packedPaletteRows 14 0xb04178108a10350226601312098884c42262093102b8485c141e0917012) [exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8a049212967758a634530684a628957a468764354810123531720,
    color 0x7a0538724984367a93497258568a193a782136946015012412350,
    color 0x37a96385a23851928a4902476544698377496a280210152416350,
    color 0x7aa99502735063843968478254a38794a541739a6012021415320,
    color 0x83095283674247a6470a96a52916a789547a13859810123513420,
    color 0x79304178a15846358a8596926a724639717a69240653021421350,
    color 0x4a05541576243978a28349a3687807653392a6877610162321540,
    color 0xa105719682763587a941a87284a4a879386239476035021421350,
    color 0x19729a824605947638503a91a530486152a576895634712012430,
    color 0x370252869704aa958836751a796914586658a7925643a12012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1344 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 1344] treecertify1044_1344 (by decide +kernel)

private def treecertify1044_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x183382045942a07913bab9ba56495787b3a6ab855652142012340, (packedPaletteRows 16 0x1c04452022840d40299401c809a205309078420414120901044762042a01d48088c0)) [(0x21537046b78368094ab6b8a74649825b957978535631291012340, (packedPaletteRows 18 0xb40058801a200d08128107300088804412a121105088222340299014c08b58052a02928168c0)), (0x1a448203583ba079b4698bb6953967a7a48659815652132012430, (packedPaletteRows 20 0xae000e80070105500aa10550092405312088483c21020a0704808225b201d8814a8075204a420d1814848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x724a805313167a75898975a469386b495056469162132024730, exclude, exclude, exclude, exclude, exclude, color 0x0973841863545490b2a859a791b229abab73856142315023410, exclude, exclude, color 0x0872384734b1a256389a55a7096470abb386765161245021340, exclude, exclude, exclude, exclude, color 0x124840a5837a7964638b950798310b6aa517856352172012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1236a0483a84749173897ab96a97b563b957a9655602142012340, (packedPaletteRows 15 0xe080701055002a4004442e1215084b82824120e048ac8036105b02155008908)) [(0x26a8b0493493714a76a31b76b997b25ba573728b5601241012340, (packedPaletteRows 17 0x11a002c4035081a810d4028940449002220704256804320158410c0855804aa0152408908)), (0x43b122894b98574836971a0675836b1a74867b595601239012430, (packedPaletteRows 16 0x4c101d201e480d202088814420a20570c0b84854211e0914c8056102b02095014920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69710539738636802481a564789241a7a53790a241025415360, exclude, exclude, color 0x0237976b38715109645859461948985648537a5126023423710, color 0x31974589a75348968375647267b583699254340021021621370, exclude, exclude, exclude, color 0x07a74363193480546b957462968796b8823b9ab121024521370, exclude, exclude, exclude, color 0x17250b2373694a848a6a8568ab4197a368a5756302176012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b48738a2723917a949514a5b068b490a58294785631231012430, (packedPaletteRows 12 0xbe005d102e840d408ba0144a01a210f09078425340158414884)) [(0x0952a83b7782963854178a4057b69a9260b371695612165012340, (packedPaletteRows 15 0x4d080e40491108884444122204f084a8222340118406b00a5401a480d2090884)), (0x08397691414b62730aab23b79546538a7b6795b65612412024310, (packedPaletteRows 16 0xac10060122a0114808a204508228111402992034440e1086c8056104a4821208a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa15b903959b782378472687595648a104831b64312412025370, color 0x041b764232539957439a5ab6076a98076476956132512012430, exclude, color 0x294b5703a37a8145918749b85b49857aab92856031231012430, exclude, exclude, color 0x597093824437560ba47a1987a941a875685b480123023153420, exclude, exclude, exclude, exclude, color 0x729384858364a47095b0715659906584479b656112362023410, color 0x02557a343498795a918607a465839a0798a7376121421024350, exclude, exclude, exclude, color 0x06b8397a433746b14ab4a609288702a3a317856212176012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81349046838b5a46399ba52760a592b6a84b25977621531012430, (packedPaletteRows 16 0xc8046082301034401a105d0092500920208825c4096180d02476101b02294816920)) [(0x49318a0b73a905248b2645b1598a163546768b9a7912032521430, (packedPaletteRows 14 0x2684134086a0154c0024803202a89054442a2086d00762033081d8100b00)), (0x1a5372046b2904b13698376b79497a5857676b9a5632142012340, (packedPaletteRows 15 0x5700070403808aa404d080e405110408280411260496c4056104b02212414908))] [exclude, exclude, color 0x29447786832153ba319037638b57b487678b456051251012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x024873a6597483905759168a45387aa97456441162132026930, exclude, color 0x34826095a93bb934a8a1672504a8a389529b665121645012340, exclude, color 0x014856b346b492378237a1097a5b7064ab19556312562021430, exclude, exclude, exclude, color 0x0382a753947432ba68ba678504b9a083516b765112645021340, exclude, exclude, color 0x32b8045998b89566543a843b932116b7512a44a026014612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x859b466ba274305ba63574642a587a94324baa6131021721350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01568a3b584b27409427795a39a15478ab5b8a465612312023410, (packedPaletteRows 11 0x5640030093420698034a02a240f09098125b40258106b00)) [(0x379a720b992406856b3741a918564853b7158ba3ba12052182760, (packedPaletteRows 16 0x3d0036080f010f4807a01049012221308488122340118412c0805802248192108904)), (0x2b468109343a07547925876a95a6837a864a6b825613512023410, (packedPaletteRows 15 0x5f0006a017480ba205d082e810928018840414260901044a6045a482d2100904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5160438a6b355706b47426872814879265b85a0213013243510, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a667574845283093287a36541378a464386a39112512025870, exclude, exclude, exclude, color 0x056785b2a74a3831418b0b427547062b3861429612351037650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1852b643932504379b49b57b48a8621b863391855602169012340, (packedPaletteRows 16 0x1c105602228415408788854421a204f090082854121d9014c4076102b02295008a40)) [(0x03a6519b98b12743054b6a57468215ab68772849a931024721350, (packedPaletteRows 16 0xd0026080e90074208a041d009a6013280690144422612130842822432011880cc20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x375476988b3a0841354a7a4692915a9b9632756101256012340, color 0xa2941972386a34852548a065786b3967a256475102135016430, exclude, exclude, exclude, exclude, exclude, color 0x026734a8485b4a59a1750b9a89368a053519865112342023140, exclude, exclude, exclude, color 0x238a152479bb3056a54071469781957651749741062346325b0, color 0x27840151938723595b45746845b9b74834798ab031021921350, exclude, color 0xb34a92b23592846a913564716b89681b495a370051024615320, exclude, exclude, exclude, exclude, exclude, color 0x02682899b73370249b35746879b4368773b69a6141021415320, exclude, color 0x890581b392473059785574672549478b3279a60b31021421350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428769431769835204a53607565796053a939187b912148021340, (packedPaletteRows 12 0xac1015080a811512098884430220a10c80b6204308295016a40)) [(0x495a6635b8a1732804278a075686a3087561734959121420213a0, (packedPaletteRows 21 0x9c00ad005e201300935009a404d0826811728079203440ae181709038423c120e0494c80b6202b08195016a40)), (0x4a537965b83a732804267a075689a60879318b355912142021340, (packedPaletteRows 17 0x9c00bc405d202a805330019014c48262213102b8605c241a108f04878215b10158414a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a4936519372578043789075675a08956918356412142021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1780b3735699625044565b7728412497b659b6a0b13023423910, (packedPaletteRows 16 0xae0046802b1013840ac0456012ea003480898044a0224811202b884430225500ca40)) [(0x62b09368783413a50645ba148a459957a86a864b5412032192630, (packedPaletteRows 18 0x3400f8802a8015201e5015202b8881c421e180f09018240c11060849024b6403b101d810ea40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a4477353581829479609829a52964076729a561135a3023410, color 0xa650834978624310992754a531a867544956780112032726930, exclude, exclude, color 0xa710356542748a1093928a69634589713a49260127052837150, color 0x036787a142963409b45b4a88a931b7a698b67a7212034182630, exclude, exclude, color 0x716807454a65ba2456a783a4b6235876a876398021031231540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7140335828b64297ab345746b2698956317685b38601024715320, (packedPaletteRows 15 0x56081f01138041a100d022a240b09098425c1212085302496404b08298114a80)) [(0x8a339297b52414837a6803679b85667485b45ab95602152012430, (packedPaletteRows 15 0x55402a90154407a1055022e500324068825c302e120304818211b080d8108a80)), (0x527381976415460a9a58b6857985282a396a36480631021421350, (packedPaletteRows 11 0x1500aa4057110b848241412090904476403b082d8116a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34807989135273a8b2356b9a9b41b5a48956474102042125830, exclude, color 0x38971a9543a25679723ab695640a693b6437b46102152021350, exclude, exclude, exclude, exclude, exclude, color 0x816542b384297a4865746b75286385177b6530a301024715320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2956476a78321a04b418036939725809567a49585631251012430, (packedPaletteRows 14 0x2f04134809a1024c01e500d202b89024411e180f090b8125b40219016c08)) [(0x47b82784932a35b6b849605715639096485a96545612132012430, (packedPaletteRows 17 0x18047a401d101e840f4087a0144a0224055102984804112a0857024a6801b20298414c08)), (0x1ab7208ab42949b88a4337a5653910845799785a56321b2012430, (packedPaletteRows 10 0x7040d408794034420e12170846824041112084ac08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013a4872924690a65b3ab2785b89b564ba59856341281012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32597a3b497746a496b6b1ab59684507a7b95560121a2012430, exclude, color 0x217753bb8568234a659766928b83a49ba687306401025415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a8b32867a3bb51497a017b5889041a478a656241532012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078b564735829604672b2975951a71486354681aab13042321870, (packedPaletteRows 8 0x9c042cc02e481720258814430258810c20)) [(0x5170896a35a0382441276571769b59b467a28639b324031416250, (packedPaletteRows 17 0x11900ac202e082a880340209804448222211108888254300e1095050a8245410a60494c08)), (0x075618b481274a5b943a3069a2836496508ba2785631251021430, (packedPaletteRows 11 0x56021e900f4207a043480a6241109048421c142da00ac08))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b6545a9357340864912846a3879829592ab589121036162530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03695202a78498416574aa379548a63579a8669112032532810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07b6a5a853714145840899385a384706a487b79212132032b50, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094b184518385a492739a037627ab8957047a9b25631251021430, (packedPaletteRows 10 0x1a8109280790134421e2055090382444092d9016c20)) [(0x0a5716831b328a942943b0a798376478605675ab5641261021430, (packedPaletteRows 12 0xae00550826810f28039205c4422120705056402b1025840ac08)), (0x47b839186427ab85932b6730b9853054b68a59645612152021430, (packedPaletteRows 14 0x1380098200c021d401e900f4207a043d00a24041104a8814c09298806c20))] [exclude, exclude, exclude, exclude, exclude, color 0x74ba5335a832b6484676918b891a2a867b56406102035125430, color 0x97801363172490547985746b6597b68a2b348a0351021621350, exclude, exclude, color 0x358791b7306423a82b5a08b279b806744687565141265021430, exclude, color 0x235846a894750a947095a971567ba69569a2856113263032410, exclude, exclude, exclude, exclude, color 0x0a1254871374896638a905a961720ab99267a65143673032410, color 0x7146825989276b362897592758586b474397a06301041541320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93b7a249603b837646037ab7360567484b79a56121251012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19782043b576475983396ba69089a0458676b4715632152012430, (packedPaletteRows 10 0x740178801c101540268057280a88824302a1217084)) [(0x189840232364643179397aa6707ba079854b97585652152012430, (packedPaletteRows 11 0xe0812a011420ba0134902e4049102a84834121a088d042)), (0x2618075239a4804b35b5749ab7769a498164b78a5631235012430, (packedPaletteRows 12 0x2c405e082b008d4806a203500ae240111008824414220915024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83590534a180267432687a968973895b9726a65141246021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2997a3842143b05731903988b7a05794b758a564512a1012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16482395a523073b48b8709a3957680a457987615642162012430, (packedPaletteRows 10 0x740158801c0435202a5009202b8903c24260857024)) [(0x24673092b48a75198314ab9089b7a085746978a65631251012430, (packedPaletteRows 10 0xb10058084a011cc01a500711038845c302e108f050)), (0xb49728a43425893b061605977193a609a54ab1745652132012430, (packedPaletteRows 13 0x179003c405e022f00914407a0444902640510c088284412220891042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09417a63a452463b7a5806a6b735754b065a856132172021430, color 0x5819820245660b517a7b6a4973583ba6768a306412032432150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa940835a61870324567457296a56489a86a9409231021516320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a1259bb429184598636a3039587470895845765632172012430, (packedPaletteRows 14 0x2b40178807a404500aa5015240a90134442e180d090b8420c12060849024)) [(0x3192b78548a70863a59460592953770a6588742a5641231012430, (packedPaletteRows 15 0x5e402b04175001a104cc0265013202b8a05c482e2217108b8825c4092108f024)), (0x18390a926824ab639b34b39073b81207b98461b856421a6012430, (packedPaletteRows 8 0x1c103e021e81150c068483c122a0895042))] [exclude, exclude, exclude, exclude, color 0x142430869735954a892a2856717948656519756023173013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb57480b936926054a5461473438ab6935a8295180816021321540, (packedPaletteRows 12 0x7d0056082f00954202a013cc01e480f20288884c30260a13048)) [(0x06789635a485904653721b573458227a934b461a4912091271650, (packedPaletteRows 14 0x320114406a105d00aa500f20298844c40a2181509028424414220891042)), (0x083826a954154736a47594707391ab70986456796912312082510, (packedPaletteRows 12 0xac105e010aa0114208a0445008e5007202b8822c212e0895024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8697348b324a509b20751357b64056787546856112362023410, color 0x42a1749838b57b3957b9119734508b97917a336052342012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a416351728594b978ab5a782ab349780564b9a5631231021430, (packedPaletteRows 9 0x15a009a103d021a8045240888424210a0849024)) [(0x094b683685b85301156a57467245a2a17988b792a931026127350, (packedPaletteRows 15 0x6801f01134809a103d0212600924049015c501a20570c038425c142e0917044)), (0x06b5a827b6941a731985709532a6848950a857b65631231012430, (packedPaletteRows 12 0xbd004d101a84052809920544412209510248424c12260849024))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x2987a38b5032459b9a80a7542b409a8738ab756114521041320, exclude, exclude, exclude, exclude, exclude, color 0x384a9681520a1575270a99176807a964a67b456142562023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x083397452926a46a13879a503928197a870a74656511265012430,
    color 0x326740739957a045834a91651a598a7816497564a812032126430,
    color 0x092497518136783605367456476a8947385843a9a421021521360,
    color 0x75692a9482a3708354487380594a203687139a766511265012340,
    color 0x7189540628234398a5a4738a3a57669574824a975601261012430,
    color 0x087a9925369843160214a756472a64858a9637a97831021415320,
    color 0x4a238153031560579a8976a85a674978624296430671021421350,
    color 0x05228319743578a47a65a89089165460892946a26513713023410,
    color 0x0934876a318524798aa924807565a937a54084765612132021430,
    color 0x427908635391324806768a6745a9147a8938349a0511026a21370,
    color 0x7a94a073564832574a24858970869038167932686511265021340,
    color 0x4933a9418179206583a7565776a395874a9186546502182021430,
    color 0x259947353a7146180984098aa1862708659862476513263023410,
    color 0x345102737a988296a6395647291a49743186a7838401025615320,
    color 0x0757429369a514680338178a479a865a3589638a5621291012340,
    color 0x218730a969425783a4959670835760a45977652a5641231012430,
    color 0x846770a935052a642975a37861987541638315499a12042321570,
    color 0x269452834610a732987a46755a149379561a39787601028514320,
    color 0x0568294a4a697314851483a6809275687039627a5631251012340,
    color 0x06a943a83a516295085439254756478163a9237a8711062421350,
    color 0x6a52903a435931608a54726989267247856a96540718031412530,
    color 0x6730751913672405a9485647482a99a3865296430481021521370,
    color 0x5a98306436267014742a65738759a417589a47890912012325460,
    color 0x0985a4935a324906a739674524a674637857635a5811021721390,
    share 0xa3842a5b9b23154968b183306768b9345ba4918a5602152012430 (packedPaletteRows 0 0x0),
    color 0xa86a07518634234967492379a06453089a7593a89412182021360,
    color 0x687a8026264503745a544a19a43183578165a8969712032132540,
    color 0x8314285375286a49674a973831a67490a58a76915602152012430,
    color 0x5309251a954671027a4883a99486a67948536745a012063273510,
    color 0x42a91815379873065a946745875947658232856a0431021621390,
    color 0x6a03453796153784941a7680a87298095674597a5621231012430,
    color 0x2907248a4534a8677593a930937a5608294467515612561012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2066] treecertify1044_2066 (by decide +kernel)

private def treecertify1044_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x704b889b343896a245a17160279b7285670327a82012341613540, (packedPaletteRows 14 0x268117280b9205c80a2240b1046860341215a008c08558052a025220c890)) [(0x309189570a6357598bb8a47b928b42656702b7386012163213540, (packedPaletteRows 18 0x2b1007810aa4054a026240911098844c412620550c048485421120a0f04866402302116008a80)), (0x40613754029b78756459bb826a378ab98a0a58376012146213540, (packedPaletteRows 14 0x2f02098083a045500aa404f12078821430260897012b6401aa0292110890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x406ab8393986a3b87b930281ab4976a0694ab50212418214630, exclude, exclude, exclude, color 0x706a4893464289ab9a15027a9b2556706a25820312341513640, exclude, exclude, color 0x3aa92760b89467b9a5068248b1421370783a990412516213740, color 0x4506139258745829ba670198924775902a978a0312431864530, exclude, color 0x483952635b7b594b48174988627a5670a683220012361713540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06213285b374a476a598389023a3776b0b5a24865614158012430, (packedPaletteRows 18 0x2f004d4806a1035022e804924019014c480a210510488485c10ae0254c02b5803aa025220e890)) [(0x9a6b41057254937086894732a96ba56744b3a9250a12013235410, (packedPaletteRows 15 0x3e0406a0154408a105cc02e50172407809432019804eb0055404280ad2050890)), (0xa58966738b52a802a64650328979b10753b1597a2012413713560, (packedPaletteRows 19 0x5700274017480994024481a220d108b8605c242e109104488214300916008a8045013a44112046890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09133487464385aba778930258a0596589a7256214157012430, reject 0, exclude, exclude, color 0x4a395302628941845b6a97318968a987435615602152b013420, exclude, exclude, exclude, color 0x061473a939467354ab2598710a962b795ba6256124531021430, exclude, exclude, exclude, exclude, color 0x032a385997467258972903ab826ab015a439756414157013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a9b4528b8948420a169275625b73a65a7156b85614ba1013420, (packedPaletteRows 21 0x13a007a4045101e841324099011c4112204509038423412220886d0036401b020d8046b0035401a808d2106902)) [(0x235470379b842821697826a3196b59867a1965475604153013420, (packedPaletteRows 22 0x2f1005808ac015d200e8049300b94044902a4041104b8605c242e109104888212b20298116c0275405a80ad2106902)), (0x08a9b4725b5977469a163302627b52a60a9146b55614ba1012430, (packedPaletteRows 17 0x11c008a8045202288114208a0445008e120f04478211b200d8110b0035404280a1210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024b7483569839710ba697a591b6487a613562895625142012340, (packedPaletteRows 16 0xbd0055082e6007240b9011c300e088f01286805310298114c0295201a80a12116902)) [(0x0a437153475b9276b869847029b648095b8129365613251021340, (packedPaletteRows 21 0x15c00bc0155402a90154406a1055022a804728099203c21260a17012b6044300a96014a407501525015210a902)), (0x3742849158b990a73468b0a5a257bb038179382b5615241021340, (packedPaletteRows 13 0x7c00ac043d201a840d12048844c14260913044a6202302294052908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x0239736b44a584607b957a9a917359ba47a2b65121632012430, exclude, exclude, exclude, exclude, exclude, color 0x896439b7a4830724bb380a827136709a28a9b6511429b021430, color 0x034b7513489927a05a988a429a4bb81852b3756713251021340, exclude, color 0xb7108a4563a14830236ba83b675746475b891a6252071215430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a774136a938245848738069ba257894059b64a26512513023410, (packedPaletteRows 16 0xbc040d40269015420794014901e4043108b8241c0499a00ec02b5803280ad2206902)) [(0x0a3561a499b7274846b37650b917a80ab745a39b6512913023410, (packedPaletteRows 14 0x2f0105440aa102cc00a4807090884214140a090504286044300994054910))] [exclude, color 0x03527178b4a76348a656078689ab80941ba5348213245032170, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0xa582413977452648a5390a5971a8684639872650127130234a0, exclude, exclude, exclude, exclude, color 0x83529346a9802a861540965946a37049a846756112a35024130, color 0x0148a9b7534259048a9358aa8217987ba384265312715023410, exclude, color 0x013248b58aba264b4995096518504b478a65265312613023410, color 0x09324948a857260738a6447659867a65a138256112593023140, color 0x36920b17a36784b997a4218a495674842936b7a012013423610, exclude, exclude, exclude, exclude, color 0x83741059345486b5b609385a617298b07849b65212713023410, color 0x0b78a975936264848b3608a7658470542a37b65112513023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062b3497157638a26498a29830a73597095854765614158021430, (packedPaletteRows 15 0x5e802b01095006a1035022e6003280b9205c808e2805012b6405310098114a80)) [(0x04213a34b5783859047862973667a9298a7892a556141a5021430, (packedPaletteRows 14 0x2f1001810ba403502128043280b8605c2426108704888095b10298116a40)), (0x013a234bb5a86874537b629810876ab9062485a65614531021430, (packedPaletteRows 12 0xad005e201a480f12038844c412e121308498221404a99006c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, color 0x8263a058a48703b927945ba17b571a9b5845647121026165830, exclude, exclude, color 0x4182954073b40a735a6b57a372a6b6846782b06812031521430, exclude, exclude, exclude, exclude, exclude, color 0x07993681b8627a4034356585a29b674584269a8312071521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b518465793a3429ab98787940a4620876293b85561312b021340, (packedPaletteRows 16 0xbe003d202e841540849800ca0064047140489044441a024ac8056205300a95008a40)) [(0x495130a73a48b98247a397086582a639028765395612145021340, (packedPaletteRows 20 0xbc203e042e881340819405c9006405714068825c302e0a1704868225c108a024ac80760152a0254816a02)), (0xa941345639678b327468978b50b2a0a8925783695612145021340, (packedPaletteRows 17 0x15c00ad0056201f02158029a040ca006405114008821c21220905012b6203b009d5016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2394b0a68736a82b5957059ab77860856193b56113285021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2196b3a743b9013a48a7987b97826b8a77842b915604231012430, (packedPaletteRows 14 0xb1003420698024a01a404710808222b2015880ac0856012aa015480aa02)) [(0x834a245979860514a36981ab2a637b64997a12655601235012430, (packedPaletteRows 19 0x1f002340118408c0446009e900f28048905c4112204f09078420411260256c80b604230089500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x8564238a24ab74369b34738a31259b50ab85665101256012430, exclude, color 0x274a83b741236349ab8a985564089b67a918289103162062340, color 0x4a8173546a92528942485936b1b68a89b3a6156021365013420, exclude, exclude, color 0x0879843bb5429a021739679b5858aba34295865114253023410, exclude, exclude, exclude, exclude, color 0x21a93487452074338a0a8a8391406a896a25156651265012430, exclude, color 0x467b237935898547b43b7821b3067ba54286156101265012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317820ab7924a3782b6908516483bb2a6485172b5651435014230, (packedPaletteRows 16 0x3c400d022a4813110088224409e120f084982854122a085301296403b02255014a02)) [(0x385a496227b3178442579852b2136049b68497515601365013420, (packedPaletteRows 18 0x2b40178083c014d402290114208a0454c02a5003240a9014c48262114c80a60453009d5016a02)), (0x1386376497ba429821b0283ba9726b3678a4b9165604971013420, (packedPaletteRows 13 0x38103a041d00a24055108788124302a090ac8056042b00955006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x4731538627ab48986a6078aa9146b6982751356021543013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095a724b6823148639b7a2784049657807b3b9565613192012340, (packedPaletteRows 11 0x1d009e6015280a9203c409a108304828092b20298814c08)) [(0x0b814756293773498569aa50419462b83603196b5621285012340, (packedPaletteRows 19 0x5f002b0217500ba403d102e84093004890542422108f05078243c111e085501276804320298810c08)), (0x098a84532937b3417567b1594047b2a30a871a9b5621285012340, (packedPaletteRows 12 0xbc203508268117240689044422220570c0b8223c04a19010c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x596673bb4a8108293a58486278372b9a7245929012134014530, exclude, color 0x038975a2974b34805ab35868412a7b391a87b56421275012340, exclude, color 0x23487264965817365aa08247594a15a99a35656013792012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a4768232376485a95a1905787146b780356ab185621345013240, (packedPaletteRows 12 0xae004d082a810f202689034441a20890c028425c11119016c08)) [(0x08464862923435b7b7929760179567089a5b7384561318b014320, (packedPaletteRows 15 0x5600a2811540299403480922109104a88114142a0855012a6801320118116c02)), (0x0948283a6327485ab593905717a497680a5b97285612145013240, (packedPaletteRows 11 0x56009a900530069405c4812180d090380923201d8116c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x9234086ab7987938b56b1a2654a74852a63b775101092126390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0156839429a758a77908aa72419a70348759156231425014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037389a945673a6589076678452680457829156121439014230, exclude, color 0x0368ba48547a6965190388714bb69035a891656221543013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x416969a035028734b988a7615721a2475783a594a513026426310, (packedPaletteRows 11 0x6101301034207a015c481a2051090b6805b101d810cc02)) [(0x726ba530359015b4496134685a897827664718290921073413250, (packedPaletteRows 16 0x7c8055400a841530099203480aa2815120a88854412a20530c088424c11198116c02)), (0x9816079535507a847a625463182a9a276b4673184623014312750, (packedPaletteRows 16 0x9c084e00a29011420ba0104c02e4057102a8422c122e0845012b6805b102d8108c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x420513a834ab67575b256a78638074956b4276b016132721430, exclude, exclude, exclude, exclude, exclude, color 0x785206a93a84935498697404a20987321756856113256021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285ba36849307895495790319312a06a417a28655641265012430, (packedPaletteRows 14 0xb100d4808a1045022e5007240190154481e220f090b6405b102d8114c02)) [(0x079343a35895a7b4b8517098246718a70681a9355621245012340, (packedPaletteRows 17 0x158804a803d081e8053240690144411a205509098244c111a084d012b6405310118116c02)), (0x063b458593384a76a13190a597b8179b02184a965624285012430, (packedPaletteRows 9 0xd5006a1035022e481720278421c140e0906c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0432916588670a8589ba4579a27895327169565141263023140, exclude, exclude, color 0x041a539a1b532686b8870492949ab02863ba156143258021340, exclude, exclude, color 0x02895b24757b86ab170a6346718a60791a82556431345013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0212995748ab2ba789035a7b813a80713549b56434129013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa20475ab1643639805953371824b3875674874a6b0120a1621530, (packedPaletteRows 6 0x2b10158087a8015021e240d048)) [(0x2b847853657ba047633a419045471ab0ba89a2185631265012340, (packedPaletteRows 15 0x16800b10158402c0435202e841128099013c481e220f104788134212a0a13042)), (0x024a3489164373980593ab518aa96525674827696712061521430, (packedPaletteRows 12 0xd005e041e8815408792024808e2207108b8483c141e0917012))] [reject 0, exclude, color 0x73059453469aa79035baa967223678b5b725860112014214530, exclude, exclude, exclude, exclude, color 0x047357b16ab8764a582a035843ab9370386a765121842023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a9278485b23a610447b68975b677a6992475815631235012430, (packedPaletteRows 10 0x30213402894054808e2805108386044212e090d012)) [(0x09482576a38271439513a37890b38607b89514a25624159012430, (packedPaletteRows 12 0xac40552026840928079205c420a209509068423c121a088f042)), (0x09814b32b7a3736a041b53a9286ab2869a87461b5624167012430, (packedPaletteRows 9 0x18104a804d2026841340289403c502e108f050))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0826735397473984654998012a6b4850429a765112637021430, exclude, exclude, color 0x03675434968139407a7983b8757628915286756224159012430, color 0x0293a488964468197557610a75705232975a865114326023410, exclude, exclude, exclude, exclude, color 0x4b78a9348803165a8b3906b19a05a4621b49856251256012430, exclude, exclude, color 0x0b83476278a54a37a96a058a2b48b0829156756131235012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a42285a74b68175b6369082172ba36a0951746b5631458014320, (packedPaletteRows 9 0xf480aa104d00a6404512098813c240e1091042)) [(0x0ab2382783747159284190a26759a4a50951ab875641358013420, (packedPaletteRows 13 0x17a00aa103502268047300b9405c90264047108388144241a090f044)), (0x08736842b4764958a9719057376912a90951b3685621345013240, (packedPaletteRows 12 0xbc405d20228411408790134481a220d104b8605c240a1089048))] [reject 0, exclude, exclude, exclude, color 0x0673987bb28a82549a95687236a690351647856141325013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07938576492678321903847195265bb584a1756321458014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b38a246991586928903a17543a650458296156321458014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2808176336793504578a39584625aba766a574219014021421730, (packedPaletteRows 7 0x4502228057104a8485c212e088d012)) [(0xa489b65035706a9498a5716364278247515743280813021321a60, (packedPaletteRows 13 0x17900ac015d4012841130089403c902e2817120b8885c422e2097102)), (0x54b7786036a058b487a641539a257247616843270b13021321850, (packedPaletteRows 14 0x174013808aa202508128117280a9205c80a621150c0a8284c122a0895042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a1798783443b57a69ab5620396b18096217b49a5624132012430, (packedPaletteRows 9 0x178104a20550226601311038843c241e1091044)) [(0x2b8403476b938a65394187307b381a98769712455651265012430, (packedPaletteRows 14 0xb40058802c0425202e8817420ba014c9022404110498602421260a13048)), (0x08b143a3921847569ba39780275b360ba75a48b25624158012430, (packedPaletteRows 10 0x2f40158808a103d00aa501312068825424060903042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3827648199028b37a90176aa9387ba7667a4b65142931021430, exclude, exclude, exclude, exclude, color 0x38590142a0a79698a2765786139a76273461906451032132450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x0a9423a85263887a64967570a9731258470457966511236012430,
    color 0x163a5204698724a75678a3a758495819a87213965602143013240,
    color 0x23763084a4a58025967a68617a4655793a9873459511042128360,
    color 0x3189a40522943431688797356297a7a69a5648715601265012430,
    color 0x93143504967a08a2757538a19327986a9a2816456514265021430,
    color 0x29634791884680356a475a04a75420a59518a3766513291021340,
    color 0x382970148634072a795583792a196a795495a6826514613023410,
    color 0x041a867479538392045383791a2a6379a652a7686514261021430,
    color 0x09437952a36448a1357848a097127898025387615661265012340,
    color 0x021364355a4742789689a9801575aa79079816326513642021340,
    color 0x052459a637682397019846987843a67458a79542a411032126530,
    color 0x03825369849a5a784657903246a79a8509726a186112143023540,
    color 0x03216863894739a6a75579302a871702891542766544189012430,
    color 0x357560a72684094623739983518215aa4784987a4a11623015720,
    color 0x095932a823477806167789a26a251a689817a4535644153013420,
    color 0x692045a845581603a863176487619297a7a453280913024327510,
    color 0x3978421645605a18465728a45a897867925a6731a901032132640,
    color 0x08536a5246a8a9210737927835724388754574369411946016a20,
    color 0x0a92a485384a46913787657068325795029687a16511236012430,
    color 0x07729854436536a1096597a8a48358a721a982766521436014230,
    color 0x1967902a25343587875a83603a571069a72814955644198012430,
    color 0x789a85a046097813397234564129a5674a6573286012013425710,
    color 0x38652819a75a70364657018426391a65994527868701234142530,
    color 0x2449a08373156832549a4371808579a06a7687925612561021430,
    color 0x67a604a79a1570391285623845498457635842a75812013234610,
    color 0x6547a245289313760493837839a75895a712869556041a2012430,
    color 0x2391349a65a76284a764708919475859778562135602153013240,
    color 0x738a56a0460829436872935a346974176a5928169012045125830,
    color 0x28743232494156789a5694501a689896aa5916325603185012340,
    color 0x450823278a69387489aa45909a645796a32756185613162012340,
    color 0x932084a53238679489609371671a5759012567a85641258012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2084] treecertify1044_2084 (by decide +kernel)

private def treecertify1044_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x93870075a8464693a167225978b394256746a584a421031215630, (packedPaletteRows 19 0x4e082f01074801a105d02225009240790104502e211704828095b40218410c08a5805a482d220e908)) [(0x3290b783a8479b8061675b429a67a935674a89b64021031612830, (packedPaletteRows 12 0x1a1015020a804f11078815c24160892c20560452c0152408910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x6970a83497a36805193a528b8259567448279a0321061512730, exclude, color 0xa6126487345370598670968879a605973a81495132214024360, exclude, color 0x67a8739043604985ab141527629b637992478b0521031512430, exclude, exclude, color 0x0864583a6192b65a45590b8b326439069ab27a7121428043150, exclude, exclude, exclude, exclude, color 0x623985b9897b341762a546874a6257644879b80021031415930, exclude, exclude, exclude, color 0x05677a944898061672285b9896345674b458694321031215730, exclude, color 0x834049ba838a04571a162752593798b4a475809721031512430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x973153a864576240326b7849ab49804567856827b821132015630, (packedPaletteRows 14 0x1f8013a009c1006011e8107108a8242c04a9a006c08a5803a482d2114904)) [(0x0263795786348462b438ab035413718470b7ba64a921512015830, (packedPaletteRows 18 0x26a0054202a014cc026281312098884c42262093102886034211e024cc2066042ac0292416908)), (0x0365815a2a139546bb483870639ba27053a42a937921461042560, (packedPaletteRows 15 0x5e082e841324059010c480622130c088284c112e0491012a68042c0152416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0158824693a4589463670293a747059aa729b56731251012430, exclude, exclude, exclude, exclude, color 0x07382546137974b46aa90739184609379243b69521152082450, color 0x07182594674a895463a6093a76460539623a989321172012470, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017822376a9b3b497a34878b30b96a8986748a695641261012430, (packedPaletteRows 12 0xbc040d080e480510828811c1226048f01256402b08158104a80)) [(0x013822956847384b5b95a7a096a56799ba7479685641231012430, (packedPaletteRows 16 0xbc103e04068415408898034a00e280510828811c301a108f05038241b200d8104a80)), (0x3147a23669a50b453b59480a79a25b7946a472955671231012430, (packedPaletteRows 17 0x178208c081e021a900342008a044441a1211050a82404112e049101286404308218110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3148b352ab40a3677870a3ba26b5964b65a7856481261012430, exclude, color 0x9138381567480763725907485a467241964566b201235924130, exclude, exclude, exclude, color 0x6a8b7b2b97404a589483a795b586a9461554625102217017430, exclude, exclude, color 0x321903627a4853a86970a699a57689a569a2556441132012430, exclude, color 0x031896ab739ba4a948726809b638896b486b956241132012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b578369238b52379149567ba0874960783a36454921125016320, (packedPaletteRows 12 0xbe005d102e8417408aa013c80aa204b0c068482b20118416a80)) [(0x075a86b9234589736b4874758091b16095356b493921214012680, (packedPaletteRows 17 0x15a00bc103d201e810f402698014a02a481520288a03448120a11048b8121b20158406a80))] [exclude, exclude, exclude, reject 0, reject 0, color 0x015574b0a3489b56946a86394ba386536839b39221019218540, exclude, exclude, color 0x085165673282943aa4783745093680767a39669421125015820, exclude, exclude, exclude, color 0x08537749346460b27496263796188b72a389b59121019283460, color 0x015366723746480aa4898528a997a63259a8779421015215640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0735473464807984352685aa131862576a73959921019216740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b8536768420a4b3a485976b37a57a4586456285601231012430, (packedPaletteRows 14 0xb010f8043a800d08226013090982804111e049301296404b080d8112a80)) [(0x013872a465b234578b479970a253b7b0495489b55681231012430, (packedPaletteRows 12 0xac04352006840d28028811c301a120d084a8241b20258114a80)), (0x01b85246623438b57b478980a9536780b45467b55671231012430, (packedPaletteRows 16 0xac040d082a8105300890114420a204d09068424c142a091301236405308258104a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2147a953826684799534870a756394574798556031612012430, exclude, color 0x2147b7a3924096b7a696aa3b92876a496a93756401321013420, color 0x2149724386ab37a9858267538a609487478ab56031a12012430, exclude, color 0x934802a2a799681b84a607268a8074b66ab9856431123013420, exclude, exclude, color 0x36849866539047384192571295767a5496546b7102231015430, exclude, exclude, color 0x98240a63a273781754ab072b8a8024ba67ab256431681012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5237036586920869745a8732691ba1a84b6b78a69b21013413520, (packedPaletteRows 10 0x1f400b8805c0215022e805720208a01c40aa1217012)) [(0x92607735639aa86044538a27841621a4b96578b6b021013413520, (packedPaletteRows 10 0x2740138109c0455101e210f104a8241c04ad810ea80)), (0x523b9360789508a4645869276b182147b9697853a021013413520, (packedPaletteRows 8 0x7c402e012e600f280b9205c808d9014c08))] [exclude, exclude, exclude, reject 0, reject 0, color 0x52a1934897648561458305a687594786a369776012123023450, exclude, color 0x026789303b1a8b4645379a496787b4966798bba112023423810, color 0x59620386b736280945a97247314b4976837a507121015453620, exclude, color 0x756694738950758a049769a28425068931a68a0112321823570, exclude, exclude, exclude, color 0x036597a2387720464589aa41b9179486896349b621013413720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0461752bb82583a93a4a7640843ab5803426b4833921156016270, (packedPaletteRows 12 0xac083d4026840f30078a03c481e211709058424c092a0254c20)) [(0x0a6b6597847253a147b9746053ba92803454392b3921136016270, (packedPaletteRows 14 0x2b8011480aa102d022a8057240490134409e18110907824140915a016c08))] [exclude, exclude, exclude, reject 0, reject 0, color 0x586060a493937ba3723796574186837542758b9221019518260, exclude, color 0x5169402a68386bb4a3893a3b593789a2293ba89021561015260, exclude, exclude, exclude, exclude, color 0x9761836452095365245076837896a74889724b3021135417260, exclude, color 0x015863a972830bb32886a64a95a725963975b59721091617280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x568602ab708a239b1873574a96a735289835a09321061517260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0199236ba336b49b47a8307aa2b977ab45945a695671261012430, (packedPaletteRows 15 0x46040300834204a012480a2220510288483421220a0704888094320118410c08)) [(0x213937694b05ab3a7958b076b5827709a4b4b7a95641231012430, (packedPaletteRows 14 0xb10158208c08352006840d280992044440e211109068424414220246c08)), (0x21593463a206a95a4b780a9bb93687a0b454862556b1231012430, (packedPaletteRows 12 0x8c0816021f008342049011c5022220d09068423c111d900ac08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x38a96774b580581a0198779234208569b9416ab152321023570, exclude, color 0x2198468293567a947575a30a7368a7984872956031612012430, exclude, exclude, color 0x03a92829674b939b6b3a0a3768140b6a2647956481812012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a766574435a54b07349197a138b92836a5b65941921021326570, (packedPaletteRows 10 0x34015420aa0134441a2113090484244120a0897012)) [(0x09a64579534285436146b2809bb896728097b8633921153012650, (packedPaletteRows 12 0xad004510268055300a94054901e404911048842441122045012)), (0x05169543b3828a967749827043a75682903367a94921154012650, (packedPaletteRows 14 0x2f100b4807a101d00ae501124098845c302e120d084882844121a0485012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0387370596191584456193b456254876796b5a6182023423710, color 0x06a7574534258684a648270784160829296a539921315017640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0747823454869b981615097a538927046594856321631012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03ab27985372659a4458a390b91421508769a5b77821413013520, (packedPaletteRows 11 0x35102e8107402a94034901a2805110686034141a0911012)) [(0x05b8936265742ba894539720741b6170856a37488621413013520, (packedPaletteRows 13 0x17a009a802d00a6600d280b9014c4826211310498811c240a0915012)), (0x03582374a5b998ab44569820b419217085675ba38a21413013520, (packedPaletteRows 12 0x6c085e020e901344029803c809a220d090a842341426088d012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05267530933872b43a8b794aa41b9184a62678a58921015415230, (packedPaletteRows 13 0x17810ac043500a6500520278903c421e208d10298421c140e090d012)) [(0x06b7357954a5689938626084741a3184705498278921312012560, (packedPaletteRows 14 0x2f40154406a0425008e600b280a9205c808e20550c0a8283c122a0893024)), (0x045625983768905746ab748393a64183975a54728921012312560, (packedPaletteRows 9 0x1a00bc083d082a405711068605c241a0a15012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01485876596453497619034768870b5695348a9221321037520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05650873549a746328a4793178178569a782969421012312540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39172b65a805a37a8797209bb93588074954b9855641132012430, (packedPaletteRows 13 0x7880ac105e021a900d280490154480a204d0c0684834212a048f012)) [(0x08922869b53ab04a8141ba86ba65874ba5645a695631231012430, (packedPaletteRows 15 0x604030089402998034a026480920228843c410a20470c078421c121e088f024)), (0x07132862b734b78ab8498b30b7639840967429675691162012430, (packedPaletteRows 7 0x56080e8815420490154480a2215024))] [reject 0, reject 0, exclude, exclude, color 0x487339689aab73ab489ab9a16810b4972b64856021612012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x327288a547ab98a765a32a71581097454b53756041813013420, exclude, exclude, exclude, exclude, exclude, color 0x07324623b3a864a8458735057b94087b4758b561b1216012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x47215905737468a69639a2a357a938584a58a4295601182012430,
    color 0x769405837a3785604864a9a1674a6124589385940521023123870,
    color 0x42385309267a47a62a2848a5196787a5896956835601173013420,
    color 0x01369342889776405a54782539975a3a689285965641712012430,
    color 0x217734528a890346568a70a8a95379407a5845925631612012430,
    color 0x96a307895537560a67147698832a4243875518430112021423560,
    color 0x36290538478a85703a971187297a9465691a84560421032162530,
    color 0x2188795465733468994377038aa3967a458429a55601612012430,
    color 0x018859a4623936784a753736a0a799407a8492785621216012430,
    color 0x035873a4689276a8494769501a273a20798489575621135012430,
    color 0x0a3872497952473a841180396a975958407284575631251012430,
    color 0x2831756a3824456a4799a35869527704a964a9875601123013420,
    shareSome 0x3a2450399b460ba874a7b15782879a3b91a485467821035125430 (packedPaletteRows 10 0x1b800d9003c4036081b010d8046a8035101a840d408) [exclude, exclude, exclude, color 0x523805a876b07a34a9a73424a7687619426450b121065425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x834a032627899751975a09387268a954608658a75641123013420,
    color 0x01353246867a4959458875a0a98736a0487479a65621231012430,
    color 0x07385239a598a36a41817a202a975820479642985641531012430,
    color 0x3517a0186a8507a9374a542678896355671486459821032426130,
    color 0x0815439a396274805a47897286a536274a58a7655621139012430,
    color 0x324a248997538a7049670a8565732087a95a48595611321013420,
    color 0x058732646382587a419180599a37679a406296575641231012430,
    color 0x05184389a28945794a72705aa976372a40864a285631135012430,
    color 0x07a5384986394a584a6980261a358624a057529a5621139012430,
    color 0x67a3328924a8435079a171853979568a9688924a5601261012430,
    color 0x4a970635691887315539228a4989a75826a35647a012014274510,
    color 0x17698a25453234708a86479692a35246795758925601831012430,
    color 0x835830266a720a7955449732941a817584679a86a621013413520,
    color 0x460820358961485739685a2997a13a4937235746591201627a410,
    color 0x13644528a7379a4a58787650925367a96544682a5601231012430,
    color 0x190357328a649a5a86470698957238a94052a6855641231012430,
    color 0x170394328a758649a658026aa537969a5072a5875641132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2114] treecertify1044_2114 (by decide +kernel)

private def treecertify1044_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x92735081a73b8905aba5957662b47a6931687324401b021621350, (packedPaletteRows 14 0xf40138089c011c902e24110c078424414220908c2085804248112106902)) [(0x4b7751938a433594b628b0679b6528a73239b7855610241021340, (packedPaletteRows 16 0x4c040d402a9015280290104440620550c0884234091d840ec08a60142c0294052920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a2405b474b36a376a697759311724917a45256230518012430, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x91773059b9a0253434a85672b87a37a23b1948a418021421350, color 0x824356a05b806983a7354b5a579361b38641a6b112024124350, exclude, exclude, color 0x29514713738296b97856786b91a4966a8753440018025625310, exclude, exclude, exclude, color 0x9648358a328a49b5390764a98b3ab8a21963556110246021340, color 0x94275201a7465389b3a7042462973a59563477b110658961320, color 0x9b3407918a74283972386b7645b63923765a8a8110452026310, color 0x2894037536a4971554a968926a5a46674382576110321023490, color 0xa50998b273a309b6a35671b9a63769631758480221015615320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2138b084a8453a65b695b7a610b56389a684ba285614231021430, (packedPaletteRows 15 0x16800b040f8102c043c440220870c078484c211e0a0f01236403b081d810ea80)) [(0x01b8238aa8452a79369547a01bb39789568479585614231021430, (packedPaletteRows 14 0x1f02075006a1024809a241710878484c210a0905042b6402b080d810aa80)), (0x217890579b34382976ab47061bb3685ab6549b655614231021430, (packedPaletteRows 14 0x2340058202c042500a2501120208a0044126121308478093b081d810aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26a803979137858357ab483354a995a1485a756110267024130, exclude, color 0x0178a8a433b907623973618a98729867297ab564142a1021430, exclude, color 0x0b823a49347239686a5b7906557ba5174857b56114236021430, exclude, color 0x4269a987a8ba6187b30b738986421b69274b656310427024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26ba408bba713274573a59574a456836b17356b25610162021340, (packedPaletteRows 18 0xb04138104a0454c00e481520208881c3026121108498283c09260252c8096104b00a15010a02)) [(0x32aab0871579694b8724a945a74658965b7516a25610162021340, (packedPaletteRows 13 0x7c003d001e200f04138103c0115102e804111078124c04955010a02)), (0x267a9034b8a13879573489a542456876515236a85610162021340, (packedPaletteRows 16 0xbc4016082e9015300b94004440e1813090b842241226024ec8046103b00a1500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x54804566718975023a64237a6894a852637a870121013238540, color 0x2b43778183972495495a6054a9ab78a59136756013125021340, exclude, exclude, color 0x8a439321a6b1899b8a406572b6b986629ab4856015214042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9476539478a983165b48a0671358aa52621687455620137012430, (packedPaletteRows 16 0x9c104e02270049480ba1015008a405712088285c0929900ec20b6045b00ad5014a02)) [(0x2186a3579b640794874b9853b7a264876a9486575601215012430, (packedPaletteRows 21 0x5a002c4016008ea0134801a040d008e600712038845440a61213084b8245410aa0246c8036101b02258046a80)), (0x1ab327862458617439845075b7328496b8574ab65630215012430, (packedPaletteRows 18 0x2b80138201c040e00aa900d4409a1055021e241710878823412220252c8096044b00a55004a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x183509749a8265945ba7872ba9243ab87314906357021421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1270536638107a954598746269b1ba763b6842a8714023423510, (packedPaletteRows 17 0x15c00ac404e042b010b3007901045016208b10298485c212e048701296045b00a5500aa02)) [(0x37a80039b6155918a45a9637128762576956a4286714023423510, (packedPaletteRows 16 0x8d005e200f00574807a103d00a25001140a8885c302e121708426045b00995016a02)), (0x01259b36368167a094573841a79482976956872a8a14023423610, (packedPaletteRows 17 0x1a00ba800d0216600b28059205c502e2215108b8825c40a60250c8026045b00ad5010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379a64278b5316934978b0256745b9ab87323a585610146012340, (packedPaletteRows 13 0x118804a043d00a2500d12008883440a2180304898122340259010c20)) [(0x48367269294535b4aa89b058671725693b6b7a82561014a012340, (packedPaletteRows 20 0xac1026022290154208a045d009e600528039203c4802220f10438601421060907042b8091b200d8416c08)), (0xa947472bb385169343b590286569ba78596236875610142012340, (packedPaletteRows 17 0x15c00ac4056082b0213402794004441221170c0b8485c2106090702476804320158408c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x4327204bb78a7534856a86219a78a837615b756031512012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2380a2634a53566b5818b2a9514b7381a879556410642012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25bb157934498a56a8b0436797a8b8671731a428a810253023150, (packedPaletteRows 13 0x58202c041d201a840b40849203c8086280111088422412198106c02)) [(0x5b397a0b35182348415084652978a697ba2481974b10235a27130, (packedPaletteRows 14 0x1f200b802ba405d102e8117402798034411a0495012668033080d810cc02)), (0x78995a6434b362521a704368485b7a97816278496320153019250, (packedPaletteRows 16 0x7e002e401f0211480ba205c90064041110b86054212e0a0304228125b08158116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x756295164684358a3b907327a94769b197826a8130251021b50, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x293a07356b8413979b5b72a51829b6a244152ba95640135012430, (packedPaletteRows 12 0xbc0845102248111400888344122181105088213409298406c08)) [(0x327ab842951387a614908a7585a36968a7a512965640132012430, (packedPaletteRows 17 0x7880ba8035081e4057140b89004442e2117104b881243012108304896403b081d8116c02)), (0x1248ba7a34481966874092859b56aa79b32958b156306a2012340, (packedPaletteRows 15 0xf001f10038201c045d400a900f28008883c301e120905048241c109d8408c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x62a0491a8239175ab8b8a255648b34375628949130612056310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb719243743a634869a869058279785a6a7583b165620142012340, (packedPaletteRows 8 0x1d005e202b0417810bc043d08268101110)) [(0x574823b5a652b97148927029381a8629ab5364576b10413083520, (packedPaletteRows 13 0x9a007a403d022a5017240088854302a1213084b8285c122e0851024)), (0x5648972514a67826b23ba028738971aab8737456ba10413034520, (packedPaletteRows 13 0xb8805c104d401a840d40899804c5026240111098824c40861803084))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2491758a9733a76478b38506b465ba8565b8a56130142021340, exclude, exclude, exclude, color 0x2483497b526a8364916a0728589a516ba889656130142012340, exclude, exclude, exclude, exclude, exclude, color 0x372045347a6a85a8921a796856a996276897556210341013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b4923657b8213b45a479058673ba6a4591467825620137012430, (packedPaletteRows 12 0x8d003e202304154209a010c9002220510418244c109a0493012)) [(0x19280469a72537a89495ab27866b1854675862495630137012430, (packedPaletteRows 15 0xe802b1003820bc080e00aa900942038a004440e1815090a8425c14220497012)), (0x3827023ba5744b8a3145969781b8575b898a147b561023a012430, (packedPaletteRows 11 0x56201288134022940148082220d09068284c1086048d012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8170295395b96a347625a6868371b48541a68595640132012430, (packedPaletteRows 10 0xf10158089920248082221710428484c121e0485012)) [(0x1637849272464295aa603b96b9a372a3998317b55650145013240, (packedPaletteRows 15 0xe0222a00f4806a043500a260111408890044422211110478483c21120905024)), (0x79a1247645a3b49366b028758a6913a271b275a65630145012340, (packedPaletteRows 13 0xf8089a405d1022811340229805c90022205108b8605c1422090d024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x076b54347158670ba834a659827326a7a582756131824024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x805a163357389445240655984a98733a4972867120172a21350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x279a1684366b7a4a95307953586b14576839b726b510213028410, (packedPaletteRows 12 0x2d0016080b010f4207a044ca026481120208882c12120491012)) [(0xb5721874358b6a4a64305963276b14678643852b9310213025410, (packedPaletteRows 12 0xbd0056082288154205a043c901e404111088604414220915024))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x50644b5153289493678706112b876879832b5a8210329735410, color 0x3a840b47516394687a96a96b1778644a962b7b7210312032410, exclude, color 0x0428a36318547676a49758051293a8594659265192137021430, color 0x6254b483618ba485b649350b8a9571a3591689a012623023140, color 0x27416a95ba2734984b074a9465b59a395a76265130162021340, exclude, color 0x93757698b64825450a5972b8a15876467ab98a8120124043620, color 0x57806473665464a59a1572b53a4b731324ab6a8012021321450, exclude, exclude, exclude, color 0x293763652834a8351945a4a7898a79654a97270016071521630, color 0x84557a03607a94749626b58a96856478b926790121012812450, exclude, exclude, exclude, color 0x498b4358a254a9b7738692a5915176126a375b5010213723490, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1729b3853638497681a038a19a625a64542a87655640271012430, (packedPaletteRows 12 0x1c013d022e6005280b8a05c48022217108b8825c40a21087048)) [(0x31586085734579a793a2a546a794b9364b4a67380621012412350, (packedPaletteRows 13 0x178028a400d02068057202689034422e20510c0284844211e0485012)), (0x1630487435ba7085b879a526a7b648b6428763140623012412350, (packedPaletteRows 13 0xb8209c080e02168417240988854422e180f09078424c142e0853012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x14ba368ba78497620a67b837ba792a39a576856240316013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x427510953834aa7453698a2798a869a7578362956510142012340,
    color 0x2a3184095896a547394866353a1287a45574286a6501276012430,
    color 0x147930218a528a759786359a74a689165249a7386530214042310,
    color 0x8345a01733a798245765a7964298aa59329186356510241021340,
    color 0x048398167a94569527497a5026138a06873a85266514215023410,
    color 0x031793a54a5687a03964852716a726529758642a6514831021430,
    color 0x12873a948649415635738092a8a46797692785a66530512012340,
    color 0x237a134549867289358a60685a4569a738a637526510142021340,
    color 0x23193a48749287496158373aa8673465769a72185600261012430,
    color 0x02168930a68786a594593417479a158463a796487512023423610,
    color 0x241873247539762a9681096a3a57996a76893a175604821013420,
    color 0x9386017573a426731a59664a594259a5497728538a10123024760,
    color 0x132907965a435898673a82739365a74692481a766540152012430,
    color 0x5919740a34a32158a6507864287966379328769546102345271a0,
    color 0x0397a7234686a3971589268018a27a07665829175644135012430,
    color 0x47a20a6321986397a59288596276a21317a364579810415054320,
    color 0x320471694857a7531973a26098546853669a38275a10412824310,
    share 0xb75803a932baa47595471b589a58b4276249b71a8910321013450 (packedPaletteRows 6 0x1b400d9006c4036041b010d802),
    color 0x1924038565239a887a2a26759a17279a4385a4195640316013420,
    color 0x2a0451363576a94964785063679a1487a3958427a810213725410,
    color 0x1834a7826a7465993760937aa7981495a56a14826520152012430,
    share 0xb769520a7623281798496058439364b49b7573463b10125415720 (packedPaletteRows 0 0x0),
    color 0x78960258542383479374929a7664543a8a3976186a10152012350,
    color 0x177a43a929633540764358a9a2976864995462875601215012430,
    color 0x6438750a26a99856454078515329a4276a2943768a10321713450,
    color 0x572a0593454a813a38474869691a5367582397659810214027310,
    color 0x357498894a41576a8731a25067a492a7991236875603861012340,
    color 0x4708256439186458593a2679915a7798629687355630142012340,
    color 0x19053848957a643a7866a2789467139258172a95562014a012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2116] treecertify1044_2116 (by decide +kernel)

private def treecertify1044_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x02897491817a34206a63765a98795567483a5297ba21013635210, (packedPaletteRows 18 0x340099002a1024c012220910848811c142a048d012b68043082d8056b0045014a482d2216902)) [(0x94874105a81503986b79236472a67567423769456b21013235910, (packedPaletteRows 12 0x4a405d0812811128009205c4822121702456804308218040b00)), (0x01a784529ab434206869b64a589875674235a897b921013635210, (packedPaletteRows 16 0xd000d40069007440794024421220550c0382844091a024ec2036012ac02d4056920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5a67491a18540923379620378847649a3657468021513245910, exclude, exclude, exclude, color 0x736a291394b8755a94408ab25665a7b47623515031214072390, color 0x965624353b4027854876b098454a70953976587121123013640, exclude, exclude, exclude, color 0xa998208142573068b5a987a346755498473560b11202a471920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a413b9627362970536284a89b508396a6b584378a21154014320, (packedPaletteRows 20 0xc023d202a8815408aa015cc0064057140b8905c442e208f08468093b401d8412b00b5013a481d2092902)) [(0x76423a037b983298716729405b608965349815b78521154014320, (packedPaletteRows 23 0x56401f00955006a202d021a8055300b94054502a2415110a88454412a20470c0b8421c10a98414c02b5801a80ad2416904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x52639605784684959378449a7839641438276b7021152012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a43406793653a16726895290857633591a7489221154014320, exclude, exclude, exclude, exclude, color 0x951364828b729805670a772bb09368487653b5b321154014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075b756983466138724ab9605aab748a10938ab71912215025860, (packedPaletteRows 11 0x5e801e84074028940244126121305048221c048d9014c20)) [(0x02536b7883695a401a493784a694617a436637954912025157320, (packedPaletteRows 17 0x1a00ac1015400a9017300b8a05c482e2213108b88244301e121108418125b20158416a80)), (0x035765b3631a49578246a1705a9a8a89407b82638912281021650, (packedPaletteRows 16 0xac021d100e8407408794024901e404914058902c421a108905048215c04918414a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3187295826455693a4a96054788a7b973a9732466401216012350, (packedPaletteRows 18 0xf800fa003c400d00aa405311098845440ae1081050b82224092a0250c8086103b00ad5016a02)) [(0x7b89235826755639a4a3605748842a34813ab4766401216012350, (packedPaletteRows 16 0xbe003e801f0417500ba405d102e84174081a014ca026404105086404b08218044a02)), (0x9157b4322a6554a7bb79606578ab9349a8279a646401216012350, (packedPaletteRows 18 0x2710138108c01550206804930089012448122111102384204140e088702486402b080d5006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5236a0198a57403949587659b5ab878693724b0121024746310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x234b379587290684aa9839674566a839718762ba5601142012340, (packedPaletteRows 17 0x17a003a2055080e804f300b9400c80aa240f108884804111a049301246405b081d5006a02)) [(0x735682b95a210ab379381a89465b6798a8297a6b1401152062350, (packedPaletteRows 14 0x1f800f820bc021d201281074024884444096181708408225c09258054a80)), (0x567862a9382b037899a81a76456b97a5472913a81401152052360, (packedPaletteRows 15 0x1e202f008b8026a40350812810728048845c410e1081044b8123b082d804ca80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x32914578856b4a379b34a4566704b17613984a8021862012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9343279728aa43b5288594560b59831a9832ba8501142017340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02695a3663878720a453a524794148596591a768b721013413620, (packedPaletteRows 14 0x340155002a044cc0265011240a884544116084701286405b00ad5016a02)) [(0x028a573bb3416194597390a716a47690a84975ab5612523023410, (packedPaletteRows 16 0xad005e202e9005402692044809e211110268605c211a0a0d04248121c04a19008a02)), (0x027b5836349aa19457469b1016a4a0b8993845ba5612523023410, (packedPaletteRows 14 0x2f40154402a0144c022221110898811c241a0a0f02468093b201d8050a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3266aa579b38b14580954a9314ba965b198a698012328063120, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b90a8b375149702531b8b75247865794835205121043243910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04557b1617843a70b9a3823a58625842a6bab456b821713032410, (packedPaletteRows 15 0x4e080302018044a2025081a810f12078843c408a120704298124b4019900ac20)) [(0x07393728b24aa6b4385a62856068a49085715b8a5641132012430, (packedPaletteRows 15 0x5e201e900f4407a043d00a6601328099201c422e1217084a82224090a0254c20)), (0x39651a8625740b756a73460b838427401a5b174a4b21213032760, (packedPaletteRows 10 0x2780135009a404d102684134089a01434015900cc20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x145230a5a786b145682b32b8767984a5b376556042173013420, exclude, exclude, color 0xa360841778658065297b3a64ba286374ba54250132015423810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63750b46b8827947a922039b9b849a70b1354768a821613013720, (packedPaletteRows 11 0x36081300874801a012cc01648110444812234029840ac02)) [(0x6875a5b61409723243990364ba44809a773641583921513086720, (packedPaletteRows 13 0x159006c020d202288054208a0454c02a241511078810c2126024ed00)), (0x07852b36364570ab92a864b26451485b69a14763a521a13013720, (packedPaletteRows 17 0xfc000c0806011e900f4209a012c808a211310248604424220a1304288091b40218410c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x64755867b327a8a83b203ab8a2b54713547689a021613045720, exclude, exclude, exclude, color 0x38654164a476a5976923592a2091a4175432878021713053460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6755619b8703893b90362ab908ab9773641583a221513086720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327693ab8504a83159ab02454657806b38253b6a5641182012340, (packedPaletteRows 13 0x158802a404c5026221310878824c409e108f04478123b201d840ec02)) [(0x7ab8b26273097351346908b446535086729317b65641152012340, (packedPaletteRows 19 0x57001f0215500aa4055102a8415408aa0134a0224811202b8904c442e211710498481404a18410c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x3149486a3428b7ab977a2279780b9489b764356021613013420, exclude, exclude, color 0x637929423085894103476ba7a13976781a6454a102824683120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a8735439b24a30685790765bb3a90b47a6725a5641215012430, (packedPaletteRows 9 0x15a008a1054a01a405112078841c24260891024)) [(0xb4258036346791475189a07286679a94207785a95623531012430, (packedPaletteRows 14 0x2f4017900bc400e082f02158048a80250826481114088844441261815084)), (0x0b962584734887309a4361832545937a541517a46921972012a80, (packedPaletteRows 9 0x158200c0806012ea017480ba2055082e810b202))] [reject 0, reject 0, reject 0, reject 0, color 0x0576257463a23965a46980789397a403438a939112251017650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a57793a2379952b44568250b941508763b148a98a21413013720, (packedPaletteRows 11 0x36042a901540859013c481a220f10268483414260887012)) [(0x0a648372784a9b8461937a2029bb509a449316785621153013420, (packedPaletteRows 13 0x178048a8055022a804f2809920444822211110438483c21260a17024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0468397448a5767883a60561a605842a3954795112253023410, exclude, exclude, exclude, exclude, exclude, color 0x0a65384479a678397902585a1a730594185a656221419014320, exclude, exclude, exclude, color 0x6148357492857645394a0a799028a683a76927a021513613840, exclude, exclude, color 0x01792b44983857b73805983a738a09a59b34756241125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07564518816a379146a37960246a807239387241b921529035860, (packedPaletteRows 12 0xac023d081e811340249802ca0164049110488244302a1083024)) [(0x057615934838b7a84b2a70b496a684709b3498652912215065810, (packedPaletteRows 13 0x15810bc011d1012500f20218a00c422e20470c038281c111a0495012)), (0x0816359068275a4b4169743674248ba375367891a921029318520, (packedPaletteRows 8 0xbc105d0822810b40238901c4226120d084))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x963403537b76ba891485379a2864978b26147a7012021421630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07650b82a39484b168457a4217b983537486b49321025175320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74602858979b4063984a4b25b75159387821b7390631012512340, (packedPaletteRows 10 0x1f02094804a0434c026480d202a88854242a0a11012)) [(0x7218a75a738503494380298a465634b973689274b901152412350, (packedPaletteRows 13 0xb8807c081520268415300190154482a210d104a88134211a088d024)), (0x78a02768944a905397454826b4615937692b65370631012512340, (packedPaletteRows 12 0xad003e201a90114408a104502228055300a9405480ae2113012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x870426625870574961835ab5497861356814ab0132023143720, exclude, exclude, exclude, exclude, exclude, color 0x217959a26a83a8b260a5b45636b15785631275b0318120863a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa8573309626792a5392a842a56469a48718347964701152016350,
    color 0x487320a579389468a78a360275a94390615296785621145012340,
    color 0x372170a586a943568a5899705648037a6984327a6421142012350,
    color 0xa9640318783658029466542781a54296873a59480712013253910,
    color 0x091273498a344786956a7a987035a7801a448a566512236021430,
    color 0x0259a246847378506a3976782946595a818a79355631142012340,
    color 0x61340867a785849065a9492a3557954a834719280521063213460,
    color 0x25436a78a8277954383a276a465603587193a6289501142016340,
    color 0x321a803565870618945794a54965274a68679a439a17023423810,
    color 0x8a36042392755845789197a646535819626971357a01042162340,
    color 0x029332a7854973a46a789648a04659a0356856925611152012340,
    color 0x079a243997285a4a6458375038648039751a38796512125013420,
    color 0x019a2734847589aa485650244688367019275a315631a72012340,
    color 0x024928a85663849759a8a9404a517035893756a25631612012340,
    color 0x3689275648a363a095a9870451a4901a643473569512825017320,
    color 0x537a02494758860a23486197a359681476874195a021023135420,
    color 0x07893a86243165a07697216456443789a95a7238a811052452310,
    color 0x0a9748937236408a475657a936283a976198a6535621125013420,
    color 0x82062013799576a497aa49585641a7438638a5427531012482390,
    color 0xa28739248374a85193a5067946536790595712386801142512340,
    color 0x35087023238784615a4964651997857a931659a76912024147320,
    color 0x81253468923474605497517a68a59789668972155603231012430,
    color 0x271a423874a564759936a92a856350687a9867355601142012340,
    color 0x26a4307557866408a54481979368593167398a560a12027123540,
    color 0x4538209a276801394385674a7a4873a41a3746580912025157320,
    color 0x623a35a9482708673919841545684a39515849325701062124360,
    color 0x18054843297962567598967037aa0764894673855621315013420,
    color 0x830a59394668a47a71610259478783a0595a17385621642012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2120] treecertify1044_2120 (by decide +kernel)

private def treecertify1044_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43961056b74918a3ba879278b32a6849b9ab72465620135012430, (packedPaletteRows 20 0x4d0026082f0107480aa1034a002208f0c018240c10aa049301256803b08258114c02b5800a8095240a902)) [(0x4378b70849a369a38195bb97a862706472a495b85625165012430, (packedPaletteRows 17 0x7c001c101d080e810540279801480aa210f10268605c2402088d04228093b00854054902)), (0x7340a13789a769405b6254a6a5193567429614a58012032521730, (packedPaletteRows 19 0x3e081f0047480ba104ca01a4817120188824241a0917024b6804308118110c0285804a80ad2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3965083946a0a39675175a75465674b2a715670214032421930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0138b36aa9b424698648b901b2a8378460a492b8561a231021430, (packedPaletteRows 9 0xf80478823c211e088f02436402b0815810aa80)) [(0x01a843b69b3727ba46748a01b927572480b49a6b5613621021430, (packedPaletteRows 15 0x46800e6013280892044808e240710898604c2426108504256402b0821810aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2b4379b18a548957a934b7528b907428874a956013521021430, exclude, color 0x0653796147825b9843a092935642b5967a94b56813821021430, exclude, exclude, exclude, exclude, color 0xb47a478123635168a86b52765a3706a49554687210132052430, color 0x07856349413749ab3865196975a2b7644862756213521021430, color 0x051463b8ab93a704399a3ab9567946ba46a9b56212162021430, color 0x05377641489b9689b3a0798357428b076754856213921021430, color 0x236478bb7342a587a496aa8b370a54b64756b56110231021430, color 0x983491a36027682753a09726898054a96954256413781021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a2763995843b68ab8150768b529a75612684755601231012430, (packedPaletteRows 18 0x1380138804c104d201e840f40829405c481a21070c098484c210e09150249610530225804aa80)) [(0x37a249368b574b583a51b0766782aba6712684755601231012430, (packedPaletteRows 21 0x118803c044d4012881330029404c5026241311098844c4092181109088422411259012c2086044b00915010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x318747b6b93a84a24902789ba69a7b746a39556201361013420, exclude, exclude, color 0x96850896734a4271739426a58a26489a463573a110517058420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x029b3748a571386048a596a8465973ba6183a6755612142021340, (packedPaletteRows 19 0x5e800300954802a1015009e6017240b9013c481e22070c068484c2126089102496405308258046a80)) [(0xa24150366378893b4976ab754567b59a332879565610142021340, (packedPaletteRows 18 0x2b8015a00ac404e082b00454402a100ca006405114008825c241a109104878225c04a18050a80))] [color 0x475209b3749937451867856ab1b382696238b56120145012340, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3490756247858406961468a7a3a87592a352780121031237540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23863b497a9515a6847a81971320573498427a935610628023410 (packedPaletteRows 19 0x4e020b0097500b98034a006480d202b8a05c442e2101104b8813c301e1212c80b6045b00ad5008a02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4310865958379a0b528a697ab367542a7586ba0132072621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73289a0324982167594256b87505319846537b6110634584120, color 0xa29450a3791487328329a64503856765a32977911046256a310, color 0x53b18a528b467a1576a498b3370685a4587b296120432034510, color 0x2835a47735b8b6468619723a0a54286ba2875561103a6023410, color 0xb6784a645a428393517825b6039658218a3966a150241021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238407237948976a3645ba8513958b56a478a4565610192012430, (packedPaletteRows 14 0xb10178043a103ca026280110478485c2106091304498215b20218416c08)) [(0x2489042b39671a63ba379752b73686578948ba795610182012430, (packedPaletteRows 13 0x15820bc042520128809402394004412220470901824340921a012c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4396031aa74a74286b87391b62a786947496a56120213023410, exclude, exclude, color 0x362a537497824b9587b4986456086b7379b3256110152021340, color 0x23189ba7a231675495745a85394078a66a2b756043912012430, color 0x972856931874518b4b675a7139b804262947856130325023410, exclude, color 0x4380349296a258129a675a75218564979786356710183013420, exclude, color 0x02b73897b39a646148902a369174260918b7656428138012430, exclude, color 0x28a519343a532ba989b298b54676085363b85b7140412064310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7166850a34b79652b9153742b7804961898374a6a910243823150, (packedPaletteRows 15 0x3e081f0083402b9205c502222170c048245c112e085301256803308198106c02)) [(0xa93169573428635816b5477b2a1078642b5742984820135017930, (packedPaletteRows 17 0x15c006c8056082b00958029a404d082e80432026888344202208d102b8215c04998406c08)), (0x4758063b342a1451925b27a167893867b6784ab55820135016420, (packedPaletteRows 14 0x1304158084c023d081a404110438605c2426108504898223404a58416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0923b4585487a94657ba719b78042529b465865116326023410, exclude, exclude, exclude, color 0x12471863b6a9689298ba38b709648b7b3a94156420a31031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x128a0b7a344967b34a59258b5a3b749a8627b81a5630172012430, (packedPaletteRows 15 0xe080701054804a203500a62201104688144121208570246809432011840ac08)) [(0x24ba0734257518b98141a7653bab15a4787a426556308b2012430, (packedPaletteRows 16 0x9c104d081a810f24089014c481a210110438601c241e091302418094b20258112c02)), (0x065793239a34856b81aa8789a2747089512867a55641291012430, (packedPaletteRows 14 0x2f040d5006a1035020a5007240b8904c4092108704848122b20158116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x217a938593829483756592b7458796836574906601021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65480b752a8786329973a1857496aa5967836457b910421014320, (packedPaletteRows 10 0xb100d8202a402d0816810928008821c40a20911042)) [(0x7b4892a514878237b5346a16295ba068547364576510321031420, (packedPaletteRows 13 0xf8089a805d0826601314098904c44022093102a8484412220855012)), (0xa4520389847a7b8126b27253b8a2617a548364579510643063120, (packedPaletteRows 9 0xd8204a043c902e210110488480c211e0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4532014b984b672a959868b132a8934b7968b65130215023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x148238964378564a97b57a2a9761b508967b956320142012340, exclude, exclude, exclude, exclude, exclude, color 0x3910278652b458498b23a7869a87a461a569856140962012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb98a256b78a3a713419543796980482674182a955620165012430, (packedPaletteRows 11 0x3e202f0417804bc0125009e5009202288804412a0915044)) [(0x3ab864b975349412b29688761a807586441963ab5620153013420, (packedPaletteRows 10 0x2f400f480aa103ca01a210110478604c12260891012)), (0x174b03982743a872684b69b8351b8495769317455620126013420, (packedPaletteRows 12 0x1c1055101a8055240a8a004412a1817084a82454112a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x478701438a6385b492b765a2a95768231b87565160241021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843b63a9b2547b25a941282a8b6058647a46571b5610361013420, (packedPaletteRows 13 0x11a008c013d100a810728079201c8082208f0c0b8423c12260495012)) [(0x174793ba32868256a27a2bb965705874668a14b55640183013420, (packedPaletteRows 14 0x701135003a403d00a6600928098a04c4826220110498811c2422090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6208956957130784b47a84658a03974183769a7132152421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa485170a367ab342b84697b356204856796b45815810231721430, (packedPaletteRows 10 0xb0415808ac024e00a6805128099015c421e090f042)) [(0xb646170a358a234a2b45977385b048657254b6719a10231721430, (packedPaletteRows 9 0x17900bc0235101a840d40889204430220855024)), (0xa549180b3597234b2948a77b35a04765825a79816710231821430, (packedPaletteRows 10 0x2b4015820ac022d081240530c088484c12260897024))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74ba0b57558314657882631a698a7b231846ba6120312032450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a6035583796302b4194a6295788564a3139a8450621021415320, (packedPaletteRows 13 0xf8207c023e00aa9015420aa044c901a405712048884c30260891024)) [(0x21477385960829aa92bb823852690a45863a85495641351013420, (packedPaletteRows 11 0x560806840340208a03c481e220f10878823440ae120d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb30143a897ba0498a1692a49687564267481a80123072672130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3550674a871b41b724994183b89a4579345288b120732039510, color 0x319749b248a681b6982a83b90b3874678391b56420671013420, exclude, exclude, exclude, color 0x350b64138705a783186629788a473678a316b06254021421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x931400847a96869352675a97538a4567467281a57412032521630,
    color 0x243760918a95321a75863691845a4768987a956265105a2024310,
    color 0x43157038489a6292a5685796a17a975847248a596510213023410,
    color 0x05a79794438134a65967580aa123724870a862956512135021430,
    color 0x4238979378543a6591a84623a17685a49924187a5600152012430,
    color 0x2479a6387183a247583a95494560856973965a826510162021340,
    color 0x28a05627973617302391aa7864aa3956741583976054021415320,
    color 0x0914a74839712a598467a5a853182047553276496516326023410,
    color 0x1487346237a87a9269a9865a238a09418891476a6502316013420,
    color 0x3a860275253484736416954a9a58164a798796a27910132012630,
    color 0x069835729a4328727a4802a259674a60813896a75641361013420,
    color 0x2069845034913755871a374a96231a68967829a57510245a26140,
    color 0x012849456774a02a97295a2a57667a95483a46975631361013420,
    color 0xa281059a28597821369785249634a437a91463573710635064120,
    color 0x1a950294234842176a9656897a578359484736a55630126013420,
    color 0x18360972729846a85459a387a39a346795a346186520571013420,
    color 0x1938064a52876844a7587397325a4367873a59166520521013420,
    color 0x5982043736375a497656177a862a6859321a39654810241021370,
    color 0x8976303a7501a82a7361585264795a634415876a6024021415320,
    color 0x92450641297838726743a8935867967845956347a310123051420,
    color 0x1a47724a89736983495383052369756a4a4826575601261012430,
    color 0x349805636a8779a23a92829554657a98343a57188210162015360,
    share 0x2b7467a5b26858a1454427384b6830576a5718369610132032540 (packedPaletteRows 0 0x0),
    color 0x0682a8453635a9447a65176983294056825147867a10231921430,
    color 0x17a095385693802846376949276658749538947a0621021415320,
    color 0x72043838454567a8962a962786995a78463945185610173013420,
    color 0x41028665292a87418647a3a9751849765974a3585630123013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2128] treecertify1044_2128 (by decide +kernel)

private def treecertify1044_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x61485a2449a730b58ba56079149b7825067389a62012321631540, (packedPaletteRows 18 0x23400d808aa805d081e480720278a05c482a2215108a8823c3026090f042b8122308118106a40)) [(0x385089641b7740925b9352784a469785067a75396012163231540, (packedPaletteRows 16 0xbc101e042290114204a044500865015202b8904c412e048501246205308298116a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x946387a28a032754b598a6887b495067276a560112341531240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x904b6a7646a3b9735a857101a247601939a5250212345132640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a578089b1414736569452076b9288b07476b2955612315032410, (packedPaletteRows 15 0x57000f0407802aa8055202a88154209a0455009e500910268124b08294810a02)) [(0x41809246964b5a801a3b5369b482957646a928357012013532a10, (packedPaletteRows 15 0x5e10130057240b8a054480a2217048b8225c10aa048ec4036103b009d480ea02)), (0x836092461749418056ba5ba963a2b576447b28a57012013532410, (packedPaletteRows 14 0xf80118208c084d100e840740228884c302e121304898224c1099804ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2548b39917107358b78a458baab96538952477a013214042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46928a79356038764b2a51758a31978a9971a4265601235021430, (packedPaletteRows 14 0x138009a004c1035081a811712008223c09260256c40b6045b00ad4810a02)) [(0x4ab1903b84537502a72856b9931ab5764b59a1872081032791530, (packedPaletteRows 14 0x2b8009a004c20260213005542089401c301a120d0122610330219804ca02)), (0x0899a7431a6473b09b35937a6b7852a86a814b695614b81021430, (packedPaletteRows 16 0x8a4035021e600f12068843c411e204709028221409098804c2026041300894804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2981023648514387393787364957644956172a4061052752130, color 0x07473566844195025628976b934887ab5b93828123132017540, color 0x479235886753799b86158a31b209b727b914656601235021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x786abba097503165a45592b825369347668b274a1012031432750, (packedPaletteRows 12 0x7d0045402290114202a044ca02e2817108b8823404ad4810a02)) [(0x697a58abb8703165a455926824369347678629411012031432750, (packedPaletteRows 17 0x15a009a404d080a81113000920548082281110888823c40ae180b090b6205b022d8050a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0936578167568904454518725a74363912678a8212031432950, exclude, exclude, exclude, exclude, exclude, color 0x56708742a801829435b8365692a746a846537a7123015316420, exclude, exclude, color 0xa50772a619320838869a1147565b96283b657b0412053637210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387592a86b71638489b726a5a514bb3a791267480604012412350, (packedPaletteRows 14 0xf8007820ac041e00a2810b30059404c409e0a0304498214c04958114a02)) [(0x534872196829b317863467b81b9560675b276849a903214042310, (packedPaletteRows 15 0x2f0017400b8101c042e008e805720228845c40a6181304446105302298054a02)), (0x48b12978a9735b82345751bab83620467671ab495601265021430, (packedPaletteRows 14 0x1340154808a103500a6600724098904c422620870c038285308298104a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8475361756329496845b67b6a808572198574a4102321031960, exclude, exclude, exclude, exclude, color 0x73546486299734a869a3b839a1576412b765404201052152630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095a14a567842368a398727690b84958075723955613142021340, (packedPaletteRows 9 0x178086a405d020621090c0b82453402d8816c20)) [(0x078a94a73644756392945b568063b8280a719b875621235021430, (packedPaletteRows 19 0x5e040e900f4081a014cc02a501311098844c41062057090b828241112085102418095340218406c08)), (0x0a824329b68745b031935857a9679a138a797b825612145012340, (packedPaletteRows 14 0x2b80018104a805d202a8415402792024421e181709068242310218410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83a594727a0561ab4560547a3b2970369164b46121234032150, color 0x287661b547b9537a391036495b46a72b3257849041523021760, exclude, exclude, exclude, exclude, exclude, exclude, color 0x579102bab7608973142874384a95651b39a75b9412063532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793b20438a446891a7b38a70a9263097464897a25612165012430, (packedPaletteRows 10 0x1f0113420298044a02e404709056801b082d810ac02)) [(0xb75840913b46459248b9a37012a870687a8197255631265021430, (packedPaletteRows 15 0x3f00270217808bc011d201a8811280a901244112204d0c068243410a5a00ac20)), (0x0a5b184a4b8687a24353907597132860772619485631265021430, (packedPaletteRows 14 0x2b80154209a043d00ae600928079010c441a1807090682444091d810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x954238643b3749a7b506785b9280a972a39b165181245021340, exclude, exclude, color 0x415804176975a28339780283560687679281456931254024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48904a78056389b717568236177b9465a784956321235021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3638948287953425a19750871967048b5921a85641235021430, (packedPaletteRows 16 0xae005e00aa9015408ba0134a01a4047108b88114122e084f024b8095b102d8406c08)) [(0x692b431a92053a87948a50b98a62707653b8a9465813124061320, (packedPaletteRows 8 0x6c103d082681172404888143011840ec02)), (0x492325169a6350bb983709a457a8206758a467956513124041320, (packedPaletteRows 16 0x4c104600ae8413408a9201c80aa281712078485411220857024880943081d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x24a7652a307954a63bb546a67ba265145b3878b013124071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4373bb8678436a75128755b1a6a69485417a606201032521430, exclude, color 0x32483a07ab842576684b5948a357647648b21a9101032621730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0978a3b6b34354b091465269a169a285467428ab8712031512430, (packedPaletteRows 10 0x340159009a103cc01e500f240790154482a2087048)) [(0x0a98238774635b40a1465b69816a9b854674b69a8912031512430, (packedPaletteRows 14 0x340178102a803d200e881542029804ca00a220510828811c301e1207048)), (0x4b2930749486830a717ab856a1a362575b65a8470612031512430, (packedPaletteRows 9 0x9820ac044d202e810d2402901343026120d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b73372889a4a8106983660ab329b0457a4625985652156012430, (packedPaletteRows 12 0x1c100e00aea009440ba1055009e500924079011c42121813024)) [(0x93a5b67076b2046858795683a952a147643b79120b12013213450, (packedPaletteRows 14 0x2740098023a4045082a6009202b8a05c482e2217108b8823c2422048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2894a9843b30b56aa8676b098732059b9a27556151236021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02783694a63157208b787b9a94b5668b5438b2915912361013270, (packedPaletteRows 7 0x6042a900940279401c42120849012)) [(0x031775646a5461307b92839a945a858938379125a921462025160, (packedPaletteRows 12 0xc081d200e811140289013c481e220f10878822430120857024)), (0xa10b36b949623870a657948b987a45764876a192b021032421630, (packedPaletteRows 8 0xac081d40068111202388444409e120b044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02976718965b87597843064382401b138a245b9312625056170, exclude, color 0x04835965a765499a1704a64387a704837421679212851018250, exclude, color 0x048698742519031b975a434a87ba6463814a2a9721062328170, exclude, exclude, color 0x0294a987865a096518756965385674a7652198b312031712a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387990b42a850894837a427b679a41376b2735a80615012512340, (packedPaletteRows 13 0x15810bc01152012840d408b9014c4826220d10898824c40960a0b048)) [(0x78392065b56609a58a4a2b95459811a8691273460634012412350, (packedPaletteRows 10 0x1f200f8207c083e0222901140239405c301a0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a68301a7b094853686577ab96b63721837548b1250215213a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83647937a985a3651983a95b1356742671a9540021072521630, exclude, color 0x8344079ba7a3132809387a785b7b0a95ba28156212451014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07580359243b62759674a43b965674b72a451a4191032621530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28593091a70a843b37aa1b894827568b917b39240654021421350, (packedPaletteRows 14 0x2f04158109a40450822804b28079201c4106204f0c0782834111a0495012)) [(0x4a398029a107453576962479b81a6768391267a80635012512340, (packedPaletteRows 11 0x2608130115420ba0444c00e4051120b88434242e0903044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x39089a868273096523a5b79185576427b15a8b0161072521630, exclude, color 0x7346886954136981284b7a3569576414b598690021032752130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a473846380937612683b45b9656746b91457b9121052752130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0951784637443a20929858a76a3187964a2487515631265021430,
    share 0x3267554b0460982b75941756693a5a6719a7213b0b12034134250 (packedPaletteRows 16 0x8e0046402304118108c044600a2a0054208a044500a6405112088884442222091102),
    color 0x435a208369898475329a4839707a1620a68764a55611265021430,
    color 0x5489a12619520735839688497aa2579657631a456703124041320,
    color 0xa7429684437375a09839590754862036752a39816511265021340,
    color 0xa96148a042a30184757393898543a6754728916a0921062762130,
    color 0x3284027a9a705486245a63898769a54767a368156911023153420,
    color 0xa7217538349493589a6964826319a5764285417a4001052621730,
    color 0x39a74286274703596654709158581a2a048425a38611623031790,
    color 0x0439847169456a82a85973a012a97a047785a6915631265021430,
    color 0x6324507a5876094a9419a86573961423715874a20821035132460,
    color 0x3982568370478366a49107952718aa09879561285641235021430,
    color 0xa263074139a806527987554a892659378a6573464911024861720,
    color 0x0a42843798a375694a86569a70362708425491a85611235021430,
    color 0x04594391a673a76087618a4286354675472a48969521032821730,
    color 0x68041369946280a2a9579485851a4576447a1892a031032521630,
    color 0xa07385905685a14974a2476031a29067559264384612314832510,
    color 0x877394a3890527624a30a5733296a60474569a815611265021430,
    color 0xa729432789a6038957a8538071956a70849456a25612561012430,
    color 0xa306981248a257801579639a6454a75648a673956012013473810,
    color 0x199763748563a820424a9175a23864a7678415965601235021430,
    color 0x7697058a654204367a3389a15432984a94398752a912061218760,
    color 0x4378096a35679348594105869718aa78664821575621235021430,
    color 0x38561869749530194a38065a1569707657a42589a723214042310,
    color 0x734056987382a95874a0983725936a70562a91455614128021430,
    color 0xa7549086430486a937848a256187913767a362190625012512340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2180] treecertify1044_2180 (by decide +kernel)

private def treecertify1044_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09473429b183852b467ba1072578a897504a849b5612351031420, (packedPaletteRows 13 0x134806a104d022a804f280790134482e1087048382134092a0256c20)) [(0x08314246b9878b9543729603a578249750895b685612153031420, (packedPaletteRows 16 0xac0455020a6003280792054421e1817084782854121e084902498095310298414a40)), (0x014b38b2a682856ab372490775a6349750867a485612351031420, (packedPaletteRows 12 0xbd0045400690172029888444212109305028243404a18814c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4732586169601a7598a2a488795298313489656012534034120, exclude, exclude, exclude, color 0x013647a98584764725780856933904a8a985656212531031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a185808799275276a760a3b28954a38394a5b6412137531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8743145bab8092a346537b87128a5956427a41b55603127021430, (packedPaletteRows 12 0x8c20460823004f4806a10344826108105098124b10298052a40)) [(0x734b9610a83809a579a7457628a94492515268340b31021521370, (packedPaletteRows 17 0xfa002c0435400e8417300b94044902e404d12068842421220a110446610330209804ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x425799a84538458a916705134a3674a871294b7102132032950, color 0x75b294737b089634946ba95863524675284b765101231021430, exclude, color 0x192a8a665b30459a46856896b258ba2731485b5034124021360, exclude, color 0x23647216799832734857694167a346189635480051028541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5278aab776b0943584b8910a3569461bab3a42166012352132450, (packedPaletteRows 14 0x2340014408980049022404912078603c2102089701276203b081d8052a40)) [(0x5a68b24579604b385498b109356987b16b3249786012372132450, (packedPaletteRows 16 0xae002e082aa00f4800a2055082a81154028940049002088902418093300a94814a02)), (0x8b47ba2949653084a9a6b106357096b1426a38976012352132450, (packedPaletteRows 19 0x47001f400b8408c1046012e8817408ba013cc012500b140a888544116180301276102300ad4816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063a48761b848a15634b03951a779240a27854ba5612573032410, (packedPaletteRows 13 0x15a006a1035020a80552802901444422211110478424c12298806c02)) [(0x06394876b1a4891573410aa529679240627ab4395612573032410, (packedPaletteRows 18 0x2b01115006a403500a260132802901444422211110488815c302e1090c40b6045300a14816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x23759a09870132a619648529635487819634706745021415320, exclude, color 0x094327568986a4a376035189490756872693556112a82032410, exclude, exclude, exclude, exclude, exclude, color 0xb67027a8499b0a45694948611a4b86a32486108312032132b90, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26538710a8242798a76b9659a489486a31736a540631051451320, (packedPaletteRows 15 0x16080b010d40839403c441e210f10448605c14260497012b6104b022d8050a02)) [(0x2a538710872427a9486698ba92657469319368540631051451320, (packedPaletteRows 18 0xb0417808aa8055082e811540239403c481e220f10878812430221089048b6102b022d8052a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a6924a398857445297069185a578a064762568132132071430, color 0x7283158437b83519075ba641826b37ab7432656601425024310, exclude, color 0x4895193664287358a6727b9508579b126873556301241021340, exclude, exclude, exclude, color 0x257349138984693b567a6289943b688ab652408101025425310, color 0x46082475931431baa6869a878a962773861abb7102043236140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297ba03865a41a35b8546076396b718470a7129a5643215012430, (packedPaletteRows 11 0x56400b01135009a4045081a50151084860342129880ec20)) [(0x08749517265163a47649aa8053a29380a5774685b921236032710, (packedPaletteRows 15 0x452022840b408998024a006481311098824c4086091501256805b102d8414c08)), (0xb34a739b9a320b546875a6074561a0a5896176355621247021340, (packedPaletteRows 11 0x46082f01178043a100d00a6501112028244340218810c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x087b52636463a81458a076397448ab092a3b879912132012b60, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137684bb534a38276aa0b84b72395708928a1755651241021340, (packedPaletteRows 16 0x9a0134c026404d140688834421a208d10248605c2126084702498091b082d8106c02)) [(0x08469832b792653a326470759b8390578175b4965612154014320, (packedPaletteRows 15 0x56082290154208a0134a0262413110b8605c210a0915024a6805b08298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x423769b58aa5342b68b5854668ab7483761b207101072421350, exclude, color 0x0476852a383693674b01579839057887b345656212154014320, exclude, color 0x0425bb9418658a19a07725899b7a034967a2b56331256024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032a19b6748793567a570a95b8629780383156295641521021340, (packedPaletteRows 14 0xe90094408a0154a02240490c0b842241412090d02478094310298404c08)) [(0x42a835689b09465ab3970215673098b7692ba4865613152021430, (packedPaletteRows 16 0x4e00260813008542069405c902e2815120b8285c122a048f012a6203b0829810ec02)), (0x0a371b859489257274390b6589a397b05b2158375641281021340, (packedPaletteRows 15 0x57002f0055500aa4055081a8115402b90134421218070844828241226024ec20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8932a7564073ba52b3a0637152097b5464b956514127a021430, color 0x0a475639982a743798b06857939504421865956131852021430, exclude, color 0x413a827890a74587292b8956397a84754913856021531031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0658a52b18476423584b69102374b470a85b38a53912371071820, (packedPaletteRows 11 0x56402aa00d4806a0454c02a2413110a8844c141e0853012)) [(0x0b372654a7b653a78748a8b01368b580316953464912412012570, (packedPaletteRows 11 0x15402a901742069204c808a204d0c058424c10960491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x57a7623689306157839a1989457a8a412689749012352012650, exclude, exclude, exclude, color 0x08475601456ba8a358b14647a3583a727b45a39212061271560, exclude, exclude, color 0x6482059335601a549774b938a487649aa637809112032782150, exclude, exclude, exclude, color 0x9364710a690b6384b96577b9a4b2349a1785408231021421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4169587034b20a34783b996b7a9a73652b5371620621041521340, (packedPaletteRows 11 0x56012f005142029202c4816220b108b8815421220493012)) [(0x297315a9ab64a8503b8630768b760879a37186255641241021340, (packedPaletteRows 9 0x5a002c104d20268407402a9402450121817024)), (0x83056a29b43935708a4b554647b1b864326843177012012612350, (packedPaletteRows 14 0x2340138408c104d102a84172806890344226181305098244c11260855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0474783ba1a5386432ba80b2579704685b42a56113256021430, exclude, exclude, exclude, exclude, color 0x497837573425860b39640b3564a0189b6b97868121523021940, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28493870a681023597ab6a5742663b578953a4810614021514320, (packedPaletteRows 9 0x154808a044d008e2413102a8425c141a0493012)) [(0x2b89472067b30a78996156786a253984ba5963170614021415320, (packedPaletteRows 13 0x15802ba801d102e81174023920448092240910848811c30161095012)), (0x4210076a658863b1a95ab9598477384563876245b512032432610, (packedPaletteRows 7 0xca0022813120784244141e0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x54b8650a822036859a6498372aa9b5346591a09121034134520, exclude, color 0x3a9062813a7a9136458856945817062486a5969012432542130, exclude, exclude, exclude, exclude, exclude, color 0x017a6952683a075974225874435a973476159a9821031431620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a40376a238098a7a1b15685927b3975851864376b24021514320, (packedPaletteRows 12 0x9c10460227004f420aa0455008e600114038905c21060a17044)) [(0x07931837a6b8259275ab60459b739056862ba9355641241021340, (packedPaletteRows 13 0x35007a403d00a2480d20248840c40a2180708488284412220847024)), (0x81399052a9b2087b62a57671ab94b63a965873140a32015615320, (packedPaletteRows 14 0x2340118207c0426012e840f408a9404c4412209310248421412120889024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a99017680b5235783b8a48a6735784673584610614021451320, (packedPaletteRows 12 0xad0016022a601528079014c5026241311098844c4126204f012)) [(0xb830187a9429a056ab9576a924b946b382316a840851021421350, (packedPaletteRows 10 0x2f400d820bc013d201a841140839801ca012180f084)), (0x08321943b28750aa7b3679b598479a83293175b25641541021340, (packedPaletteRows 12 0xac105e020300854408a1045009a2217108784234140a090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x435700682453a649a65897a197828a69169781535712043132640,
    color 0x35476a38869279504a87407692a53409785984a56511231021430,
    color 0x063259433a6485a079785876a4762a59672198355611248021340,
    color 0xa32583702a7804a96768a681465916375479623a0519042142380,
    color 0x713284634a53086798a955927846598a3a9571265601241021340,
    color 0x3a77426989a904156685872a1730847a54935a866511236032410,
    color 0x013859a3647852a2796980a48567a0935326a1955641241021340,
    color 0x07351849a83495a36276590884a723a670821a755661241021340,
    color 0x045738a9a3538498a676079416519560372931655621248021340,
    color 0x0426687a579350454613968a94117268993875a2a521083132740,
    color 0x034385796697a452589a08471629a380682697355611245021340,
    color 0x0338a76289721540a648958949a1676318a564379a12415057320,
    color 0x394a508963728503aa24776454696a478872319a0411052621350,
    color 0x2763a4688377091355990a4a218087a6339845275611425024310,
    color 0x259074a134863098973567a798448972663275840a11025625310,
    color 0x0a75415262698745468a903986a6805379374a568712431031520,
    color 0x83359aa7820a7546793709945680a863512897655641241021340,
    color 0x28459347356873104a49506a7a68960a758782655612132012430,
    share 0x957918643782a3b948b4340767ba5ba87a2137655601261021340 (packedPaletteRows 0 0x0),
    color 0x348528a3486906143a79506a578790a56632a9785612142012340,
    color 0x436450299a50a978654a64798a3357816287a1598712032132540,
    color 0x2a059643a64390539585766795484a97673162844012012712350,
    color 0x172aa4938738954a2494706498a893a6738671255601261021340,
    color 0x731a4939a09a2872863604a786580563992137655641271021340,
    color 0x6210a345907458a2897759a97638497659a1742656312a1021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2192] treecertify1044_2192 (by decide +kernel)

private def treecertify1044_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01447982b7983a779b565410385b4230ab8a2b975612931031240, (packedPaletteRows 12 0xaa0124a022480d110988434241a0a1104228123404918414c08)) [(0x08425a2961a39b478a517840493bab308629b65a5612531031240, (packedPaletteRows 15 0x5e011a90114407a104502228045202789054411a121708438213c09260248c20))] [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6573015726474598286431437a93456786457a9021012832510, exclude, exclude, exclude, color 0xa3477296854045a99054673649096a31619a856121235032140, exclude, exclude, exclude, exclude, exclude, color 0x032a8a4949b56ba978053945ba87ab013b58a56121243032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0158b7a348a2460b92698b3aa3b193b8a6a349b25641612023410, (packedPaletteRows 14 0x3020f500798044809e280f12078883c421e205309026102b0215804ea02)) [(0x37b8712448b049ab96798b26a219729b464928375601316032410, (packedPaletteRows 12 0x3d001e080f010f480aa0444901a204105056102b0215804aa02)), (0x32a7417a496089ba8b465982b915a8a49924567a5601312023410, (packedPaletteRows 8 0x3d001e020f0045420794004142d8416a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a36514a952798039b780965b1a076845286953a5621213032410, (packedPaletteRows 16 0xae002680130409802aa403d102a840d24088884c211e0a0f04878215b08218056a02)) [(0x0a3246157494578b97a3708a189857a04986a4355621213032410, (packedPaletteRows 18 0x2b8017820ba10550226804d300294014809a280d1206888344126205102498091b082d8050a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a6b78203485816801561656a047b2458793b5421273032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3246716a4b905b98574a529b136b87a467295ba65601312023410, (packedPaletteRows 13 0x7a009c041e008a8409280889004111e085702478095308298108c02)) [(0x42a631b836b049a8b96982a9538b8496a72849b65601312023410, (packedPaletteRows 15 0x26081f00435002a103d009e4043108788104111e084f01276102b02298046a02)), (0x43a6516727ab94a9354897a812307546a724398a5601219032410, (packedPaletteRows 15 0x4e082e8805280b9203480ae2811090b8285c12020897042b61043022d8044a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4187b946520435856ba869321a7a8432b867556201316032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23455469a987978685679123039845687245956101236032410, exclude, color 0x4963175348a87998568727a50a4567756284956201319023410, exclude, exclude, color 0x8359957406817592463214876745983482657a6102213034510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4390b6459685b6015a5842b8273739286268719b8021034134650, (packedPaletteRows 18 0x2b020f8044c011d00a65005202a8885c4226120f084a8282c121e0883024a8094b0229804ea02)) [(0x4930664a78b57201587b46a86732b158735278b1b021034134260, (packedPaletteRows 16 0x9e0056021300535009a404d102684134089a012c9016280508458282c1229804aa02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39406b18a27250a1289466937a17ab9858937b0421034734120, color 0x73a096882649206528975948376987a34756150121045143620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x275a34866a84950182907592b94a78015a79178a5631342023140, (packedPaletteRows 10 0x2f010d480ba041c421a120d084b8245b4015840ac08)) [(0x0165658434bb7a09437a8b9323a14473a6b8ba977921218028610, (packedPaletteRows 13 0x18100c024d081a6007280592034481a204504898122b40198414c08)), (0x9a54761052606951a38243873b8a467238484931b321051742650, (packedPaletteRows 13 0x13c009c104e04270113804aa4055102a804f12078843c409a048ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073825a8b6459b59118093971b849750832b98a55641273032410, (packedPaletteRows 18 0x2f040f4806a203d00aa500d24068a014422a1209084682834121a088d04248121b08298116c02)) [(0x06281ba829730354929a75b715a4825b7739a84b5641319032410, (packedPaletteRows 17 0x1810bc0406011aa00d4806a2035081a810d40289203c809e204908428092b08098104c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0932584737a64589790a867a24890aa21879556141235032140, exclude, color 0x012abb49953835a79708791b480579738b9a556241312032410, color 0x0829537aa4785979a80271394809bab3a872556141325023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a865b1ba45873934747a6074682260841864a53921325026170, (packedPaletteRows 10 0x2b400b4409a103d022e5013120b8485c21260491012)) [(0x0687451a9855760b3972683a14b393897b5a964b7921012328510, (packedPaletteRows 16 0xd005e0812a00d4805a2035081a810930089012448122209104984814140e088b042)), (0x05a6359bba77b34943787160437a2280365698531921421028570, (packedPaletteRows 8 0xad002d202a4815202688144242e1093024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x049138735a53b0a6958269a86929a87373965651a4145021340, exclude, exclude, color 0x04a85205876913567684124798674358957a389312021317520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x019785a67383457a47b463b0b4a28046163ba9285921523028170, (packedPaletteRows 10 0x2b04035001a014ca026481110878485c122a0489012)) [(0x09a543596b38647741818690b152704953947b255621328023410, (packedPaletteRows 10 0x2b40114407a1054c01a5015240a90134212e0911042)), (0x051645a3b899607a496281433b48796b263728a57921075425610, (packedPaletteRows 12 0xc80560816901728048822440ae120505098244411260851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x092657345a6a08a41689339787a649536849a79121075425610, color 0x3a5953426b047245b80a967a90a7b68791b5376121123093520, color 0x016853058773349847695a182643a7836274a79921019526310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6b19359482846477803bb518934b70883b94525621612023410, (packedPaletteRows 12 0x7c085540269015440aa0455009a500d20298484c211e0a0f012)) [(0x0a731b499b826a845683a0ba8693406588936a725621912023410, (packedPaletteRows 7 0x3e8006a00f30079400c420e1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x04896a3a6537202574b399ab76579ba1297ba65131264024130, color 0x01938ba6372a8447890a7ab916780a7a8469256321612023410, exclude, color 0x0ba471563b8a74789801586b28076a4368a5256321513023410, color 0xa2457393980a78930ab62ba9804b2a796ab4856141723023410, color 0x734a819ba7425493a8515978245968a9b837280021013523410, exclude, color 0x09a187b8b46449670a9a913834a90b73486a256221816023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba3198a469b82567780629713a49670a3286a7b5641312023410, (packedPaletteRows 9 0x15a00ba4015082e811128088423412120889024)) [(0x06b219ab4895a753839680971264806ba237ab455641213032410, (packedPaletteRows 12 0xbd00552022880d4206a0144901e241509038284412220849024)), (0x03721586aa7604598b927327168987246632495a5641513032410, (packedPaletteRows 15 0x604030091480aa201d0822500f202a8a05c44221213084b828541226088d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0692689b437875b138760a75961907b6371a956241243032140, color 0x089266784570359778a93a76989a6823ab89656141243032140, color 0x0b92ba94876975383908a7ab48ab09238a64b56141213032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x012695764035a889273a721548629723785a656941513032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x014853893a729459a5679a80a26186705a4872635641213023410,
    color 0x025a7374843789064954895a9a68496273218a575611325023140,
    color 0x0926734a873a59624a578950a67450a8639857425611312023410,
    color 0x07389542425364794a8870a21692706856a879525611963032410,
    color 0x8369037aa98725045479566a15425478652876930911023423810,
    color 0x4128534a98479a9686097a789162a768437a65485601513023410,
    color 0x074338a5a59287492161a0796591a897405769525641382023410,
    color 0x02a815863675aa947629809713674058683954275641312023410,
    color 0x0639548649280875a167534871a7296513a95278a521043136240,
    color 0x23784948a06756a588907aa312970a53495a27465611236032410,
    color 0x287330186798a24a49507a5919576956407a6973564121a023410,
    color 0x029475834a82764a756831908953a05946935a875611627023410,
    color 0x8264307a4950895799318a2a586754a28a9386455611623023410,
    color 0x823a09646959715a8a7182731a6905a8724583a95641362023410,
    color 0x05a9867569a80546a1825737945731468628793a4a21032132650,
    color 0x0864537a924a88a6992a67a396547089539574685611312023410,
    color 0x284709a8345761565975426096548a06798793a88a12132014750,
    color 0x246318a539a4590a716793529a84797a5823176a5601642023140,
    color 0xa50720646984839943558a71275368a7183461a97912029136420,
    color 0x84a543177382a90697895812957976a543852a475601213023410,
    color 0x94a340153840276a81975a756a9689a5487593425621362023410,
    color 0x87731a634426598a4a278015638348a962a456735601512023410,
    color 0x1309a734a96587286a53806a91280564a27584a95641213023410,
    color 0x751394356082a92a8805a6a71656804952a687435641213023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2240] treecertify1044_2240 (by decide +kernel)

private def treecertify1044_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x21ba05b934737a8678480716b86327a860b4a2b55641231021430, (packedPaletteRows 13 0x138802c104d200e881328068904c3026121308488091b20258412c08)) [(0x013a3789867296365b47901bb25978b54094a6855641231021430, (packedPaletteRows 10 0x1f0209402a9804ca00e210504268123c04a19006c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41566a93ab37567894a0b592937b7486845a656021231021430, exclude, color 0x3b54a914387489a7859a5982b32045ab87ab256021137021430, exclude, color 0x0721a7346995a836970a26953a85970424a7656431152021430, color 0x02479b13b937459b5687560a93866504b268256421137021430, exclude, exclude, exclude, color 0x2890a7a3b137b667487068ab328a470b4629b56141236021430, color 0x02a7643486ba85951837065ba727b14687b2656431528021430, exclude, exclude, color 0x0895831b3b0965a91b86aa253879b4582986556441231021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58b945a14392405b7a9208677a32b0378a4a9b856821135031420, (packedPaletteRows 10 0x1704114207a045c480e0857024a809331019840cc08)) [(0x4b6a745173529045796208679b5260398a4634858921137031420, (packedPaletteRows 11 0x5d402e9017440ba105d00aa600d20238242c09218410c08)), (0xb89a754170825a45749208676a32b34089a4a9359521137031420, (packedPaletteRows 14 0x2f8017820bc0836020f00914206a0445009a210d04858123310198406c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6a81545689b527b5972768093481b938376ab7a021137036520, exclude, color 0x70566014943a8558240673687243a70689465a9221135731420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a64748156347596bb2833807289a295406972865631157021430, (packedPaletteRows 11 0x5e082aa015480aa104d0086500f12038282410ae0493012)) [(0x04273a553146570b9a4b7b892474a862a15958361921019362540, (packedPaletteRows 16 0xac105e041a8813402692014808e240711038841c412e121108468244411220497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x094736134a5637b4a7780543982648036582389a21125021670, exclude, exclude, exclude, color 0x0685731535970aa4794739bba45642139ba6219221019362570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0782385a71423597b6b1b690b53969a0647496875641231021430, (packedPaletteRows 10 0x234013804aa403d022250150c0a84814120a0853024)) [(0x0717345ab3823ba846a8a067b8a76946708486525621132021430, (packedPaletteRows 9 0x138047a010ca012404710898824c21260893024)), (0x0896574b36765403aab3768274a8148a1b5298741921012328560, (packedPaletteRows 11 0x5e2016a01748059804ca026481709048423412120487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5407768319609145a386234857168739268a379921052328150, color 0x460685175b357906b27947a1429b62175b7a3a923101323b640, color 0x017896b362540958a621724a5697a583873a569321091571320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0389a61479247524650a37953a47580aa429856831271021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0985347a9142a68678a1a850b25977806454a2575631231021430, (packedPaletteRows 8 0xbc0435082e811340289011c421e1097048)) [(0x081934ba3b728546b2872069b857394a807496b85671132021430, (packedPaletteRows 14 0x2b1007500aa40350806500920268904c412a1815090984214109a048f012)), (0x0874349a71b26b469b81a089b29659b56044a28b5631231021430, (packedPaletteRows 9 0xd4208a043cc02a500f24079011c422a1813084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x41354a93b7796a67a5813b937520954ba94b556021721021430, exclude, color 0x3269a41835879587728b5a75b38054ab4b72a56041132021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab4285173769488379690a5759b2487b0a956ab5621123031420, (packedPaletteRows 12 0xbd0055400e881540819405c901a220d09048421c140e0849024)) [(0x413895aab23470579a4b07196592807b4a5874ba5621321031420, (packedPaletteRows 9 0x178106a044500a6600720268844c411a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x87b0875a45a801a51654767b43346891a36b20b221032136870, color 0x3147aba848a98967b0617657830897ba7b36a56221321031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7942651a8076a5373906265389084735a834556421a81031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x48275a9134a30587698742a5896938a7945a94275601132021430,
    color 0x08245566a7916370573649874a7a9a98125398455421023138670,
    color 0x43265847341205936986579a197688a9574a97455601132021430,
    color 0x47a0556178953640291867416834a92857434792a021031238560,
    color 0x02387897415593a39a518a306a732a20974946875641521021430,
    color 0x3684048a796503a91967a1528772a364a62815468921035152430,
    color 0x08383479415578a69a517a302a693a2069772a685641521021430,
    color 0x065aa494373946849232706a3875292750a8a7595611156021430,
    color 0x83a751946049263752aa0378237959275a468a725641691021430,
    color 0x486754013a4a07839956772a853a9868697145460921032162430,
    color 0x08a59471476639405496827a98a52826a75752a65631139021430,
    color 0x0517963349a73a485a5a8760893a2624897278655641125021430,
    color 0x07a598374913748694a3805a1a375426a07854975621129021430,
    color 0x2a687543939450a946880976a5732076485492755611231021430,
    color 0x0a8439315357968673819560a86727204a52974a5641821021430,
    color 0x8a7943665189842033467139a6a258759a8294585601251021430,
    color 0x95a80838346401725543976a29768674132364a51921019276380,
    color 0x197a3464359253806a7687198275a6897459a2765601231021430,
    color 0x4567380832570a2647a96471a4678285634514930912081315270,
    color 0x8395a43341a647569a517083287697289a44982a5601521021430,
    color 0xa48547a263064199785290857319a08647a6598a5612312032410,
    color 0x176a9953a0267483a9570813a85398906a4248595641261021430,
    color 0x876a5931a0276983a9810763a82357904a62694a5641821021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2306] treecertify1044_2306 (by decide +kernel)

private def treecertify1044_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa965427b834127635375a045787549b62a92a6938b10123014650, (packedPaletteRows 15 0x4f002b1007820ac08560226901728048815c241a1081050182434090d900cc20)) [(0x2657839a7b24b15731a9409b4ab4a69356797a815630261012340, (packedPaletteRows 19 0xe080b01115006a4025101a8051300a940249022241111088845421020a0702486400b10158408c08)), (0x2798684b36241ba37145b08549ab47835679325b5670261012340, (packedPaletteRows 13 0x58081a10550222500d10868815c21020a0702496400b10158412c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14789a6753a09483487b239aa9685641928145675630517012430, (packedPaletteRows 17 0x178101c041500a66005202b88814409e1817090684204141a0497012b6405b082d8116c02)) [(0x183b946286709ba37ba6583779a56ab14421978b5640218012430, (packedPaletteRows 10 0x701114207a0414a00e2413110082834049d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4287b83751049b8935a2795b98986b517b32865130142021340, exclude, exclude, color 0x42186765833738aba04b57958a1a959745a8656023714014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a798342705918b2936818b696874835b4a756425153013420, color 0x7b84a93620746a91063589468aa768328a697b9110243723140, color 0x51a632849b46843748975194877b89679351206203012512340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4931783a2827965396b075642159a69b5b5461385680124041320, (packedPaletteRows 19 0x26082f00554809a013cc02e404f12028843c40aa121508408284412220887024b80953082d8114c02)) [(0x7298a6415427b3864b908749b1856365795378a25630152021340, (packedPaletteRows 14 0x1f01155004a2015082a6013202a89054442a210105048241c09118412c08))] [exclude, exclude, exclude, color 0x68549036295415a7b48577a3680718a94813698013234726150, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x614597857a62937aa034529841478578245b935012623064710, exclude, color 0x143524358934a5178a967948a62754697581470026031612530, exclude, exclude, color 0x2a493ba9610a53546707258564b79a3b29a7679160412542310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a1829383ba620b199a4806458b48a541a5365477910329563120, (packedPaletteRows 7 0x5e020aa00d440288424211a090d044)) [(0x4b8a724574b62a319239b05628196a791b436547a610315035420, (packedPaletteRows 11 0x46801ea00b480ba043cc022501120278903430020a0d044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x69877149822536a15328a6872a59170635647a8014543037120, exclude, color 0x275a296857782394a610429894a649a736745a6015681015720, exclude, color 0x5796939a346827a42828459834a116a33754640017015615720, exclude, exclude, exclude, color 0x8a44a87a4121503956591ba63897986a365470b127025328410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34872b67b35018b341457a9826659b85698624715620731012430, (packedPaletteRows 10 0x2b02034209a014c80aa2213102a84804142e0495012)) [(0x697a384b259093b2a53a92b586465a318142378a8710412014350, (packedPaletteRows 10 0x1b400d8805c103600ae901340279403c902e1081050)), (0x7481ab31a84257643935804768b6967ba38671a55620125021340, (packedPaletteRows 12 0x7c105540128407402a9804c482a2215108082814110a084d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b8274329570716b36a9184aa8754365715ab2875630251012340, (packedPaletteRows 9 0x9a00ac045d202e811128068904c44020a13012)) [(0x80a42a959b2b79083451578a9a835374672384196310231712450, (packedPaletteRows 11 0x5e1016900b280b9205480ae2805108b8285c122e0897042)), (0x690b3a9548aa70862451576b826b527467ab6218b810321713450, (packedPaletteRows 12 0x5a404d1026811340239802ca0122407108388154142a0915044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5189619a3b45a845a085989a1674069684b232a032123631450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x726083a5369380ab8a9a264919854981341932680654012412350, (packedPaletteRows 14 0x1f400f8807c103e041f010f8022a405d0806810b280b8902c242e0495012)) [(0x27153946827b38a93870a23987651a564415a6785640162012430, (packedPaletteRows 12 0x9c1016008ea017240b8a01c422e1801050b8245c112e0853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5a67683415804948b99659a85bb86a2193ba406123021421350, exclude, exclude, exclude, exclude, exclude, color 0x290864233a087835579a4194758579a57629806413012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x462b4337023a5489a7a7896a599875739568156110246021340,
    color 0x7698a7452b8693a27656a8635757041a92b5739013231021b60,
    color 0x6708435785042a45ba786236814b76378a591ab120325163420,
    color 0xb2403a36398486b99a1525946a1764a28145664015032521b30,
    color 0x9a6857340185267a94639a4256a958a64b6784b170123013790,
    color 0x27863a379a549347871561a287562aa68193445014029621370,
    color 0x6a5459370a24189a03658846797615923615759210243736140,
    color 0x29753610a8747648a8359857935763438962769014012325410,
    color 0x0689a4352b6a04a18359861865294736a3684b3125021915a20,
    color 0x5491608630785467349487a8967925a28379506213021521340,
    color 0x75a4b736958014b5b6a521479aa76962ab83709213012427310,
    color 0x4598b098075a785925ab8a7941179bb18324906323012412350,
    color 0x26703880354b798615b47482799764a4b312806513021421350,
    color 0x574498359a812487b3057632875bb76939a78a3120123015420,
    color 0x68724036063a8453aba835bba747189a1465270125012512630,
    color 0x6981a3352ab684b689b69a256747038b9245a59015241021860,
    color 0x78ba8036089a24394765126a4b97686419738b0123021417320,
    color 0x1402479836043a956b85ab9a655a98a5b391206823012512340,
    color 0x375b472a81038921b295698b4756476543897a4013042925310],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4235947376108a654865aa2897a79953771836256510142021340,
    color 0x418a79439568042372a7851663a7978a69268a575601235021430,
    color 0x2417a89a32407652945956186873a584636984178910321053420,
    color 0x2a17a5997320468438a04657867255a9639657a86518214042310,
    shareMany (0x83656b729a45196239a51043784278b76a838975b710123054620, (packedPaletteRows 5 0x11880ac1015200e8409408)) [(0x27b6327986461954ab5a684530a948b4589389275a101230136b0, (packedPaletteRows 8 0x7e0016200b01075007a403d101e840f408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x71294a8235a84966435053979187aa8598a756125630612012430,
    color 0x3286897730a65245176a549342a18967a69543187410123059620,
    color 0x1259a476504378a9875a29867a469895363981275630142021340,
    color 0x987a649219852a014a753032583628943794653785106453a6120,
    color 0x7359298418336a0198a67024684656a73a5263479810512452310,
    color 0x3597a28289a02a67545719646a4394786597361a8610321013520,
    color 0x297837287a44a6396840a958a3687495a5146a976510231012430,
    share 0x867948b36513264a243b47506a71937ab27b3a869b10214027310 (packedPaletteRows 5 0x11a005c204608230211808),
    color 0x3886291a7405a837935046572a691a89652793686517214042310,
    color 0x6a53824378a460172749a083652936aa493465379510128718420,
    color 0x876534853290891677639a9265654483524537a89a10142012360,
    color 0xa378354248689710347696a59127a674a154a8625602135012430,
    color 0x27548139a5605682445486196294778a63689a17a910321073520,
    color 0x69922363875a479451887061a32951269714a5825604537012430,
    share 0x87245a946789513a567364506218a47689a57628b910213024710 (packedPaletteRows 0 0x0),
    color 0x438936a2508a9473715a2786948a5231675682315610547012340,
    color 0x9236a673803a754a58974859497288a67285371a5610215012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2308] treecertify1044_2308 (by decide +kernel)

private def treecertify1044_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa9753471984241605b8a54086765805a794836a57621213023a10, (packedPaletteRows 14 0x2b10178209a804d081a8113402b8901c440a091702448095b202d880ec20)) [(0x438a047196383796b972b259806b4703a28b98565621145021340, (packedPaletteRows 12 0x4c401d080e8055300194044901e109104898125c04a98814c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x74653729a482631385346b9a718047566b8479b012123017820, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8656472574760174ba035699a44098a619b54a9321213032b70, color 0x085a3847895b0397a4b195729a3276484712a7a135021421850, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7259845b381037638ab62049465a0378619786255641172021340, (packedPaletteRows 15 0x5e202b00974802a104cc0265011110a8825c302e1215084a8222b20158412c02)) [(0x328b9b3175803768b46704b2465650387a2715965641152021340, (packedPaletteRows 16 0x3c101e00a6a005420aa014cc02a405112098884c412a2055042a8094b20258410c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2147896894a1953649758a7680a397375842a56031215024310, exclude, exclude, exclude, exclude, color 0x547469672823a93875a1748589351a93a187506102024514320, exclude, color 0x033a47875a5995737904869a48937a24a983556121215024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0378a2b16731a054a89b574954b94876528975436921013532810, (packedPaletteRows 14 0x2f02155003a104490122415110a8825440ae1213084782414049d8416c02)) [(0x015724a875a3901482937546ab8948a2563957b8b921013837210, (packedPaletteRows 10 0x1b00554086a0134808a204b0c098422c1229880cc20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3755971b4169968240b782476984578734625a8021213053910, exclude, exclude, color 0xb79a5440385125b91746262aa3b79134597b89a021034137520, exclude, exclude, exclude, color 0x03b849599a016b8a375464a575ba829ab7238a8221013537210, color 0x8707293b8504ba9493a565a924567849b86a2a5121013432710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0347548b35175b3a8846b986406a22607431b765a921125021b80, (packedPaletteRows 13 0x178803a803d1022840740849012c48262213090b8423c141e0913012)) [(0x0468ba5532a35906494b8863ba18b27481372985a912019312460, (packedPaletteRows 10 0x16901730069403c80ae208f10258421c120e084f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x02383143b55492548a76410a731708a39b573b9812524071820, exclude, color 0x03886a9384594664a5167a0a722701a84198559721429021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a8573846765b201b67693494327b59343958723921816028510, (packedPaletteRows 11 0x56800302018045a8054c02a501524049012c4812204d042)) [(0x6ab937084512038b67a584794651a9b74971354b0521062421360, (packedPaletteRows 10 0x2f4011480aa205502268047120388244210a0a05042)), (0x931a6b3867928940378a571b465509b73b3185a20421862521360, (packedPaletteRows 9 0x138109c0125022e404d140a888542416108b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8395b7349570a96276a620b5a97706a3913a65275641142021340, (packedPaletteRows 15 0x46802310118208c0846012300575003a4015082e6003202b8a05c482e2097102)) [(0x38a5b3794a109472958709854ba68053a17935b25621142021340, (packedPaletteRows 13 0x15a003c401e08128111402a9805480ae2417110688234211a088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47652471b09826438b983057b5a908657a7915365621143031240, (packedPaletteRows 12 0xac011d081e8115402a90114480a208510288484c212e0911012)) [(0x4a1584b7a39820498370759bb5a20987563972585621143031240, (packedPaletteRows 12 0xaa8055082e810d40289800ca006404d102382834108a048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x724845b730561a64389548699562b15391726a6012723037140, exclude, color 0x730a4782908496a5536a7465a089612875a3965112243932140, exclude, color 0x47508aa19348875630567546687502136725896221143031240, exclude, exclude, exclude, exclude, exclude, color 0x497b451602a5a517089716a92309b679ba26456321534034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x21897487b353496b865279154ba80597ba37162b5601642021340, (packedPaletteRows 6 0x2f1015802ba0455008e4813202)) [(0x215988a87433496756a2391a4ab709a85a3715285601642021340, (packedPaletteRows 12 0xbe005e802f1017820bc025e00ae9007440ba105d00a65013202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4895056981717340a6a73842645a275943a784650521013238910,
    color 0x4126537738a793189a5a06529783a86572854a675601412024310,
    color 0x023875aa4833a498782a6690524659736055796a5611172021340,
    color 0x0139487a47356918a93620979a83768a27826a345621514024310,
    color 0x027a7a64932470895836897a465835a97a9358625611142021340,
    color 0x728a5147530a789924309a84695850367a3697255641162021340,
    color 0x371a648a56902849384357804a45690385a93a755621162021340,
    color 0x0a87374938124936a653879048518570aa2569715641629021340,
    color 0x05a478998a1329647936a04846587a60513786a25621172021340,
    color 0x074883a3495397a6a25920757a6a59803295648a5611412024310,
    color 0x6a3049745276a03723aa856185953674895263870911092825310,
    color 0x67a3815362a905892834897656484793639a14727001152421350,
    color 0x6528839a347407658948607459713360917937a85912215012640,
    color 0x18a737694a8239547652a7981045853a98a319625601642021340,
    color 0x427997337152a346884a54a9a651386076591a725601562021340,
    color 0x2536548749a8065323a087646799703a84387615a912124017320,
    color 0x2493356a971a794729867a5246585063a1a357695601142021340,
    color 0x34a57516280746a6784480799a50985312396a155612237032140,
    color 0x7289713a930584697460854aa6969072325863795641125021340,
    color 0x82983135720795437a60879672aa908326531a825641145021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2312] treecertify1044_2312 (by decide +kernel)

private def treecertify1044_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x138624a845707183949a673ab3975a59647975615620251012430, (packedPaletteRows 15 0xe082f01158043a105d020a211109088425c12020893012b6405b10218410c08)) [(0x6785a671354023689b74527439b174b3658924a68410132021570, (packedPaletteRows 14 0x1b040d808aa804d00aa6015120a884544126204104498092b20298410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8964463427935a1b8a657a3b91b086492ab687a012132012430, color 0x1730294296b47a69a32b0a7b6980471b98b675634a612012430, color 0x4281b737023b583956657a79868596477649256910182021430, exclude, exclude, exclude, exclude, color 0x3957161a7407396248085983a447068585962a6214a32021730, color 0x8303874626a9436b45571756b8b765084715691120231527430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367948bb8250a34794a89715378a0975824b869a5612132012430, (packedPaletteRows 16 0x3c4056011a900d4406a10350212600114048825c302e121508408284b0815810ec02)) [(0x237a82579b809366547928135abb4657848a795b5610132012430, (packedPaletteRows 17 0x178042c0145400e900d420a9402480a2211710448813c24020889042b8125b201d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x427689391a0b48249ba8b937a8745b7354b9256110382023410, exclude, exclude, exclude, exclude, color 0x45837657930316a9622a5682a9769183375469a120415047320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72389ab3742653bb4986571987a054687a8b41925610132021430, (packedPaletteRows 14 0x2f040f8024a20150826601520298822430020897024680923080d8116c02)) [(0x92a418a89327954a84b63b71b9a054687b45176256b0152021430, (packedPaletteRows 17 0x78409c103e022700938023a2015080e480714088481c1202089502476201b080d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43a7722403964a76978865a1a86954528497a65110253032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79b9684823705a8264a671ab24793a83975365475610421019820, (packedPaletteRows 10 0x2f4005408b9805ca00e404d10868820c14020887012)) [(0x9658284847302b76a4a9715973a95b7398536547a510421013820, (packedPaletteRows 13 0x13a00bc0215401a900d4206a0414422e2097084182804112e0487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x58484712630729389b69b9b715a497183564773210316056420, color 0x97503724b8582768544361628987651b36547ab012013413520, exclude, color 0x47b692a854627b27a882ab28311a068b3745650015415614720, exclude, exclude, exclude, exclude, color 0x27408248b39a466b79870972b1107284a867256313916012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x39788b6273441ab361945b876a904958aa2894515650231012430 (packedPaletteRows 11 0x5600a69003420798014a01e405112088845c24020895012) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x5a387967543812793a18a465908371862a39724012652016350, exclude, color 0x6a85b92b53a378359817b465873a96937ba16700120a2612350, exclude, exclude, color 0x647862318a78503924399525710917a836547a5120413946820, exclude, color 0x2387498a7674399468a3b62a09648a41b2a6956130217012430, exclude, color 0x437b9a360ba832a8b61548a6b98173638a19756210624041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65b42783a92150a364574983a670745869285a41a810231612530, (packedPaletteRows 11 0x5e801b0047480b9805ca02e481320228844c409e120f012)) [(0x258947037a51023b8a9769b89a49384a6648a3710615021415320, (packedPaletteRows 10 0xb10058083a402d0216804d20248903440a6108d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x826081153969744576192675a94786347862957013023423810, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37548a92537b24ab2896ba35086ba58ab456156140361013420, exclude, color 0x1b7289b3039485a3912248ba35a7b848a917b56720451041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x471829732460b8597b4a8685631b967456124a755630132012430, (packedPaletteRows 7 0x5e011e8117104a8485c212a0a01044)) [(0x72a43a8923b03266b1918b496b5b36a9881b64a95680421014320, (packedPaletteRows 13 0xfa007c403e081f010f8047c014d200a811328038901c40860a01044)), (0x78a02935328370419746784256bb486a398357640615021415320, (packedPaletteRows 14 0x2b400f8087c024508228115300a9404c808a281710458424c10ae0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1394258a7386a29779a631950734959864a135624081a013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4629b43351287648731a759678b05763b73b89a15810241029340, (packedPaletteRows 9 0x98086a104d021a805730029015424020891024)) [(0x78255433663b784b27a17a94a750865934638125a910241021870, (packedPaletteRows 12 0xbc102d401a88114209a042c4826210709068283412020897024)), (0x892b436351267546ab1a797948b07a6355379ba1b610241028340, (packedPaletteRows 12 0x8d0046011700535009a102d008e50052027884542402088b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4395789215a034179a79658612aa854697264a836510283032410,
    color 0x231762949588a32a7689615a9768367491485a976005021415320,
    color 0x936528768940146324a298575374a745a9675684a210132015630,
    color 0x043885a392746787a9496056893a7049621746a86512132012430,
    color 0x237396745760a5348a38726a9180586475124a96a910192821530,
    color 0x472848152038927963a29a5a986a97458376a5486510153031420,
    color 0x854797a29a10638176a42542328497183a936547a410635065120,
    color 0x43518a9a763028731297169a56496785338245977a10482046310,
    color 0x759846a329651a03445a798649703758629358616a10231712540,
    color 0x860539694183705a735469597a47a438612a37686021021421350,
    color 0x490764a368235943a715712857a76350891a2876a510241826340,
    color 0x753a0421750368a987a68489642a49675138569a0621021451320,
    color 0xa234278935709614a4583685873627a9486465375610125017420,
    color 0x687a4a92593145638a9463709738a7a9881245765602152012430,
    color 0x92392484a36037a588567529564a8356967a59187610142012340,
    share 0x38b5267a6729b1a38544b673a958754066ab48715410231012830 (packedPaletteRows 0 0x0),
    color 0x1850726a36873049a348716759a34856741a73860625021415320,
    color 0x3a84785460267432916571a75394695a895721866810231025430,
    color 0x274857364023a798946a583519664a15798a71465610932021430,
    color 0x971863168053a47789a896a9572209a8462a45915643721021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2320] treecertify1044_2320 (by decide +kernel)

private def treecertify1044_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x079a539b316628b044538491176ba247856928768651023423510, (packedPaletteRows 13 0x178807a403d082a601528068a05c242e109304238095320258812c08)) [(0x3795264a61910a7354587049b83560a978668a459521231082a30, (packedPaletteRows 16 0x3c405e021ea0094207a043d00aa500510818285c1206084902468095b202d8808c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x82943965b87409a7708329465803a1693175956121547023140, exclude, exclude, exclude, exclude, exclude, color 0x965387683436092940518b54920a65488541914a21231025630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0628b85354b197a7b2801b9713849a805a37946556413a2023410, (packedPaletteRows 17 0x158026a8035201a840d408aa011ca0224053108b8825c408a0a0902428092b20298104c02)) [(0x06329787546b561a919530871a248097532854965641273023410, (packedPaletteRows 16 0xba2035081a8113300b8a04c420e20570c0b82844122e0897042481253202d8114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08476a897183645abb3017251ba495a0837642b85621253032410, (packedPaletteRows 13 0x178108a4045021e6003240688834421a20930c09848242112048ac08)) [(0xba7165941703648843a07b25671048b5793b42a65621253032410, (packedPaletteRows 14 0x2f0113802aa8055202284154089a013c901a208f04298094b1021810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6a955478a37197106a52568983796a3716289b8021231032750, color 0x28a375410b564a62b8072574981068755b81aa6731342023140, exclude, exclude, exclude, exclude, exclude, color 0x06428675a149941308769158a596088497a5658321253032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b77b6a3641539426a960b8349a6283904529a48912731017260, (packedPaletteRows 11 0x5e802b1015280b9202c809e210b102a8485421060a0b012)) [(0x09278b3735435794a6a18026a4852b6a803586b34912451018720, (packedPaletteRows 11 0x56022f00935009a401d101a841340878420c140e0917024)), (0x08689734317753a4639a608154a6227890a14a93b921421028760, (packedPaletteRows 8 0xac082d02266013110588454241e0847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0917859631aa57b087838691ba946372a24a67355921025326710, (packedPaletteRows 13 0x1a00ac2035202684134028980444212209110248425414120889024)) [(0x73a69601385051786458b7945492854b66478b25b921023423610, (packedPaletteRows 13 0x15a007c4006101f00875003a014cc0065015240a9014c41262043090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x06b85924ba54033a47a6296a1638b4a386b1559812015316820, exclude, exclude, exclude, exclude, exclude, exclude, color 0x90a3b98b347501b853798156284a97745b82aa5421023723410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x537905897166198468435a1874526a475a385649b021023423610, (packedPaletteRows 7 0x56008e901540209803c80822813084)) [(0x0a6295a357478b18918390b718a490a57238769a5641253023410, (packedPaletteRows 13 0x178083a4055082e8113300694034901e281310848823c140a0849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97583a498a92460647552731a801651356a4967201324153820, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x790b147b5653804462487a38a598a62b55386921a012031231640, (packedPaletteRows 11 0x36101f010f8047c014d0816804d0c0b848442122048b012)) [(0x05a79486536840b462574a84a5113687578b6251ba21032132640, (packedPaletteRows 15 0x68026a0074407a014cc02a501520298a04c4426211310498810c210e0907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x914248673768a68a91535871465a985839a4670021032532410, exclude, exclude, exclude, color 0x4860897158904ab625761a57ab683493a42b860121032532410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x286503773a68742453461a952a61a4856674a815a901023153720,
    color 0x0838a7514964217856a379809a546750a98963a55621243023140,
    color 0x027584a63899a6446a891072138940a783a987265611326023410,
    color 0x02a7345376498a546897a0a589178042592548765611326023410,
    color 0x06a5292471983753928a10a71867406a8837a6495641362032410,
    color 0x031559a391664a807458674992781784526a7653a721023423510,
    color 0x0395a676481762a054587391a5929478632768455811023423610,
    color 0x48a39a0159602487a5a8798764576381539715626021042523140,
    color 0xa34907a8517608494386a1126575749a874863596021023523410,
    color 0x351407889521a6446809a79a428a9410567853947621327053120,
    color 0x978355a26265a914615487329847864056417389a001321473620,
    color 0x8506318532470a14869486a294756a7913445a932912072375180,
    color 0x1308765357aa926084584a176794184565a873469621023423510,
    color 0x7527a845368402167840672395a68049794a63853912193015420,
    color 0x391868495a72456a1a7789721384753088a43972560165a023410,
    color 0x1287630938a75a1455a869289467954263569784a601023423710,
    color 0x23980179aa086524556a477564337854684756916a12031431820,
    color 0x723851358809a4696290a567a9108a475a5437285641372023410,
    color 0x0a859741668710546153a95794226794592876a4a931023423610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2336] treecertify1044_2336 (by decide +kernel)

private def treecertify1044_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x68a513623944b76347808453b74987b289696ba7a910123071640, (packedPaletteRows 11 0x16200a901140259802c900621050c098095320158404c08)) [(0x73452568274927569b30846a1b986467985a89b5b510123014720, (packedPaletteRows 15 0x1f001f04074803a2035080e8051280992014422a205305018245320298408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x49674323a88376a86b52a7b564b68517325a607110042512340, exclude, exclude, exclude, color 0x465718a4276967840963a7ab18a2874984a3793310123021460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x698013835a65459a7436718a1477296842476598b710023423510, (packedPaletteRows 15 0x2e081b01134809a041500aa4803120a86054142a0885042581243082d8116c02)) [(0xa795286b3427993b1653488259106485718647393b10123056720, (packedPaletteRows 16 0x7e0056082b0215808ac0256009e900944059015c301a121708448244c09118408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x36ab72296a9b8617ab8a872b59167a861473540015023531620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a089236a944672874a13589753685483a936457b910021513420, (packedPaletteRows 11 0x36200b01114207a044cc01e211310268482c21060a0b024)) [(0x54631628ba9978272b32a915a927bb4a539375460610041541320, (packedPaletteRows 14 0x23100b8205c044520268809408694034902e20910908842541226084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x29475938764a35a964058471786961398721656830215012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5378b1359b087a8549ba5849a22847a3a694106123021421350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a2745838499867849a02765b6a6a924775642185630135012430, (packedPaletteRows 10 0x74003820aa403d00ae21070c098284c1226084d024)) [(0x16b24a639748596a7890578125b94857678152465630231012430, (packedPaletteRows 11 0x5e80070409500b9805ca022480f20248901c30220915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2a832497b348729571b85b890495b7834571956150321013420, color 0x41a3a76294879846a3981726078a4189364a756210623013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x278952737854a3b6ba584198b42b3a674145a38b0610021415320, (packedPaletteRows 11 0x16202b02178043a403d021e804d12058842c412a1213048)) [(0x26b7483745a9a233a1a296892b7037658a5349175610451014320, (packedPaletteRows 14 0x2f40058808c0435401e90134406a043500ae5013240b9012442220913044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8aa3532b798146345ab29b7a972845b2498670b110023743810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6904578371254b354a23677b6184865b727869358510012326410, (packedPaletteRows 11 0x56042688134209a045c482a220b108a8481c212a0a15012)) [(0x2a04478351264b359783696a91559b73895476828610012327410, (packedPaletteRows 10 0xb040f810aa8055102a840d408aa014c80922409104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x62858937a48a94746524963595a631a23618903110032526140, color 0x4368617254189769258b28a9ab963493a8b1707210037436120, color 0x946737285478a4ba96182639638579a7b863404110024326710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x23656479324876a5a9807364718a9a82754459284910123013560,
    color 0x862923a9a73a2739505467a457947953a31476585610126014320,
    color 0x6912785348745275449a613a219a5372958a96320410086326510,
    color 0x837a29247256a14a603a5979651567849a1953766540123013420,
    color 0x420194839a42675679a583617a829a56781365478610023513420,
    color 0x5638275839763a4a95472a594654a961791263740710012412350,
    color 0x865a39173896a74454786121765924a86a9587230510023423910,
    color 0x17a901686a5017a9452a499458638794645389a66023012425310,
    color 0x760494736325452982a658615a985376449785a3a810012327410,
    color 0x89507a16872653a8465a784759a92834624736910613021421350,
    color 0xa4085277295273167584398a3a869951683364578910024134520,
    color 0x2a723499784156365170986aa39276a898165a425640731012430,
    color 0x920a653564887437389248796453879144937126a710052126350,
    color 0x9165a383487149247257687962a0849768a746535620513013420,
    color 0x4908536836a6a75543579124789a2918676291489710023123650,
    color 0x9a08a874572636973534714761a249681823469a3610023124870,
    color 0x938a739721658a84505267672397264a9215a9485640138012430,
    color 0x675a8493598067a54a528418965319a7684137a90623012412350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2368] treecertify1044_2368 (by decide +kernel)

private def treecertify1044_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43b03482784189753897b6b95072ba07b649b6475612215012430, (packedPaletteRows 8 0xac021d082a208d090a8420c11060851024)) [(0x09b4839278a137459654a8905a376742609a56875621135012430, (packedPaletteRows 9 0xd4209a015cc00a50172404881142406090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1809a53a625a696b5373b50a7320471a912b656424916012430, color 0xa4903547079683834a361546452876a97a62859121023821740, color 0x094bb7a5318a94a5b8785901a74902b78475b56232138012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236086943b5157b39ba9ab20ab9568046a5752465641132012430, (packedPaletteRows 9 0x138103a0424a01e20510841824441122048f012)) [(0x297b823478960a8533a890241564703659ba59b65641152012340, (packedPaletteRows 11 0x5e402ea013408798024a01a4817110b8843430060911012)), (0x2384a796b24158b09b309b5aa36879068457a2685641162012430, (packedPaletteRows 7 0x16040e900744048810c1226048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a32a68a93683b54194902a75641938506b9656241152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x792408983b438651b63a2790b852105b278625985641156012340, (packedPaletteRows 16 0x7c403e082b020f8089a104d020e4809120488824422a1215050b8241c110e084d012)) [(0x09a3726285b1703b56479568837b94297686b8525641135012430, (packedPaletteRows 15 0x5e080302018043a804d202684114089a0154c00a501524048420c122e048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa5b04b837907a548b2723168479a37835291a9b76912041321540 (packedPaletteRows 11 0x56082b02158045a102502168041300b9404c90261813050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09358b8a6804b4a9274631396aa8192364a9149512054321850, color 0x20877595260b57a48a197a68544968a31798660313021421350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b35a7b9243a7889a475910938b618049b678ba5612237021430, (packedPaletteRows 7 0x5620268109402688154210a090d012)) [(0x0a726825317984a914a38096b56934956086785a5634251012430, (packedPaletteRows 12 0xbc04452006881540829803ca00a210510248420c142e0903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08a7239a719535767954061a28180739968a156442285012340, exclude, exclude, exclude, exclude, color 0x0a982864148365177503b395278749056b59856432291012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x728825a39463a0814370a92656941906a75a63976541182012340,
    color 0x54908a745702a638a71234786789531569296315a612064324180,
    color 0x013a69854427a5356a484760a74197901832986a6531295021340,
    color 0x09a2486534787693a41a97a081367a59876055466512231012430,
    color 0x79a238984363068454a755609a8a9016a789a7186512215012430,
    color 0xa34749656878025312a250a9375860819a59a5786911732024130,
    color 0x1a80492327661355837798a0a726820a876965a26543145012340,
    color 0x26560784745901378a59a352398a78346a1a29860711042326150,
    color 0x4365728643a8501875970a59a2947092a619a6235611423034180,
    color 0x3792348648341570a89a518796759a86593a19355602241012340,
    color 0x5373945276404162365a8a06959a8460a92987a48a12713017250,
    share 0xb74325989a7784a63a534a29936b16485072975b5601162012430 (packedPaletteRows 0 0x0),
    color 0x8352716784945670154a0869367a80a9536695a49412231032570,
    color 0x714235a9748859319a464851a8964350678837a95602271012340,
    color 0x5704a384782690398a6735616981a24957132748a015023125460,
    color 0x856942439914738a967138763875a47650871a595602251012430,
    color 0x832952756603a48a187098a718a657a039597a155643142012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2562] treecertify1044_2562 (by decide +kernel)

private def treecertify1044_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x291634538b908967568a7051b952380b7594a7b65614236012430, (packedPaletteRows 8 0x2c4056042f01074807a1054442a1215050)) [(0x9ab24b7458214066a38085a78256930ab857a3525613641012340, (packedPaletteRows 12 0x9c804e202704138109c0215402a8815408b90114410e1083050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46890873926753bb5740257a1a6a7240128ab6915631935012430, (packedPaletteRows 13 0x17820ac0226009a841330089401480a62413108a8423c121e0855024)) [(0x1a620639548875249870793bb8a384a057351b985624129013420, (packedPaletteRows 7 0xe082aa013480aa1055009a500d202))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x06359724a947b92a7a2b0ab641038797ba65356132615013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x987683a24b63508b9a0492156270b5a9847a3b685621154014320, (packedPaletteRows 13 0x158109c044e00a28109402798014a01a240d11068821c302a0a07044)) [(0xa837b4998b62507ba406291572809856764985375621154014320, (packedPaletteRows 11 0x3e402b1015810ac0456012b004d40239801ca0121217024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb52176a37698443b9a4b6389a457635289a8b5710510051321740, (packedPaletteRows 10 0x2301178044a101480aa1215050682434109e0493012)) [(0x74a648b3792748a6512356b65a858963723a61580510042321740, (packedPaletteRows 9 0x178087c014d1012811528098604c14260913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a843769548ab9261589b53a53a6b41524639b0012031621480, color 0x56046937935481a34ab51a65822ba68498276b8120021416350, exclude, exclude, exclude, color 0x82453768349b5716957427655786937593128a9010241621340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0973b2358a78b1945817a068ba245069ab7a64155624321013420 (packedPaletteRows 12 0xbc014d2006840d4089a011cc01e5007108388124211a0911012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x380b98769365ba4075812567795b08a76385956241124014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5780a573492454968213768716a34968a629a138a610052321450,
    color 0x0213789351407a48578a2996a253a946757968a36542518013420,
    color 0x4990283316aa269763a581742a597857439374566710021451320,
    color 0x285379a892306259674705a8a67a4079143578a66511328013420,
    color 0x6573a495374a219459786589a7642087628936410110321623450,
    color 0x837296a97a502659430867a28390a548714587695641126013420,
    color 0x7940653372a1458249a768813a9348567624a973a510012623410,
    color 0x8970a93a434684a7502867a763965470914867a55621132012430,
    color 0x594046a6728a79482a725813368217a1983473569810095156720,
    color 0x618249532871a74a973750a8485a66598973a8515603241012340,
    color 0x243065a79a64938a389821576459a8317683572a5710042126340,
    color 0x912674aa2384706846937539a811854977a542865603216012430,
    color 0x64906258274391654497585789a73a1562536871a810032132640,
    color 0x2540736478793348a78561a691292854159a84636310023125470,
    color 0x8335a2947913861791573aa892747860572a54695604281012430,
    color 0xa72954927240a146a053869a58160459881a96575638123013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2624] treecertify1044_2624 (by decide +kernel)

private def treecertify1044_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x08b657a7636574a94a248b105341b170483a83262912256081750 (packedPaletteRows 10 0xe88114208a041c902e404d12038601c14260489012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x546a65a0b5438362785a6347b1173b2a2a783b9012016317250, exclude, exclude, exclude, color 0x860361328a474975107862739574a106a489556915238021430, color 0x056416658a29b4589713083b542805737ba3549312461071260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb74658a9b083275829337019a9b104867296714b5613265021430, (packedPaletteRows 7 0x5e402f04178047a403442261095048)) [(0x3651486a50937a185b94039b7242b085ab7945829a12713072510, (packedPaletteRows 9 0x78203c0135201a880d4206a015c80ae2049090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x67544614069a83b63b27597820ab745724836b8012813532410, exclude, exclude, exclude, exclude, color 0x177529405b26a548096b86b998057384b693756323124041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6528479703561a75a065b45b98370b961694a788912231032750, (packedPaletteRows 11 0x5e402b0209808bc0135201a810510828814c24120903012)) [(0x96503a7b334ba694520871a589778240617284598612531912430, (packedPaletteRows 11 0x56022700815006a4035021a8041300b8485c210e090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x219579a35a8348ab10486773ab26507b9b9824154801234725130, (packedPaletteRows 15 0x16081b00978023a402cc0264817202588434412a1815050682254109a0497012)) [(0x6b94358371a24894a0875651398a506b22a816947402134615230, (packedPaletteRows 10 0x1b040d808ba805d202e84174082a011c302a1091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29478a703562bb9656705a182978014973517649564132b031420, (packedPaletteRows 9 0x178209a405d080e405712068484421220891024)) [(0x29a163407594a492880956b5873640785786452a5631132021430, (packedPaletteRows 14 0xb02178089a404d021e805530079010c4206205109068425c121a048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7507455618a64810429681a48b5a072384675ba321632032710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x31714a808a95242679a076562977089458957a316524381031420,
    color 0x084276952327a097594a9345914a8648713375468a16015316720,
    color 0x486094835501a64169a9a173759723685a3697248521024327610,
    color 0x06537566a4a39085498a41a3297842756219a8677912031412530,
    color 0x439864a37283425a76705919857a0965878941625a01132621430,
    color 0xa35206a0978149624457637198a84956a37a65296812013435210,
    color 0x246378909756475a4408215a693a7038638245a696115320a2710,
    color 0x7a6406535253a748492a6970538a107368a278949812134016250,
    color 0x499a385351237042a67579686874a1769751a6938601243025140,
    color 0x8679736612045a845980a273249a9041653741683812513057620,
    share 0xb79639535261b7412a8a757541a5406874a62b93a901243023610 (packedPaletteRows 0 0x0),
    color 0x437267536548609546095a95a8308a476a7943188a12231012450,
    color 0x6182390348a759876a4571573a649862515274967602031514230,
    color 0x79537923a461724a886542a359865480717642594201132069730,
    color 0x9834536253a7442a1a6950795686807151782a945401234726130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2688] treecertify1044_2688 (by decide +kernel)

private def treecertify1044_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x695248a540ba632b567139b8a2b8974b358375464810021361520, (packedPaletteRows 11 0x36021b00855008a404d08225003110a8840c241e108f044)) [(0x2a518b52409562783697831b96ba364b985375464b10021361520, (packedPaletteRows 8 0x7c0816022a9015440aa104d022e500f110))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67ba98a3528b34697a31279a465341b78532ab940510062421360, (packedPaletteRows 10 0x27040f4805a0144a02a211510458810c24260483012)) [(0x76854153b02763896b72a89b465349615b3291a5ab10012524380, (packedPaletteRows 9 0xf8809c103e041f008f8029a103500ae2047024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x084789b49705735aa95381739a4628254b8a756321125021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a96245615893b45ba2876897a52874687ab4610610031412530, (packedPaletteRows 10 0xf10178103c0415200a501120298904c44262093102)) [(0x9ab3953621736a945624787426b2b7456857a2410610031412530, (packedPaletteRows 12 0x9c084e022700918025a40550222804b28089011c4222204d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x16371bb27986a9981245497a75693b49a3b5606230051451320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09832754aab56b17a290b767ab848790512b794a5634132012430 (packedPaletteRows 10 0x2f04134206a0444a006404710828485411060849024) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x6498a3450156b85a3ab8921b48546ba9573468b120023613520, exclude, exclude, color 0x403837526429657605a6a49895761a8296a73a8101243523140, color 0x439235578678a385a496785aa398461a7643206210012412350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x678b837075964436a1276a5a932284537a5241839410051321860 (packedPaletteRows 14 0x1b01175004a103d021e8051280a9015c502e241711058845c412e2045024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x4217378354825ab765a75a465386796a35b21ab010241621340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x2547b9a76619b28538a893b53b29aa76349475360610015317420 (packedPaletteRows 4 0x2c4016080b0217808),
    color 0x2398aa527018a743a6448569465593867679823a7610012512340,
    share 0x63842389551473a4595a262a789a297b6795a6810710031612430 (packedPaletteRows 4 0x6c405e041b0117802),
    color 0x322837a96180368a990587a57690972541789a625644631012430,
    share 0x2a98337358b64ab94b715968b9a7956285146a780610031521430 (packedPaletteRows 5 0x58202c081602130085802),
    color 0x087436535a2082947a76196a23782976a91765425614531021430,
    color 0x27458a24304962786a17895a936a16a7184574363910025165420,
    color 0x89743976a3a4805615715986a3187641828a15975602235012430,
    color 0x4a8235293057a86a359986a165434179669847327610072142350,
    color 0x32a9749a3286745834531a7a9631486076514a925601562021430,
    color 0x27a766a8503985454492178641a35871652379689810032132540,
    color 0x726a8236859241947389a797a6845076881375a65604153013420,
    color 0x89593470274a373a46785125679481659a4296833a10023126470,
    color 0x8352394a0358761797908195a760865941789a455642231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 2816] treecertify1044_2816 (by decide +kernel)

private def treecertify1044_3074 (α : Type) (reject color : Nat → α)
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
    color 0x75490a2a56848396263450239aa7119840a374568621713017420,
    color 0x842078629a31358944a9048a7a456a537096a2755631271012340,
    color 0x24a63a99426632a156770851a975858037a374568701421514320,
    color 0x046243a8571a96387699a02553918658a0437546a912712072410,
    color 0x8404329a5156827a7566398a723895a7309365479601421713520,
    share 0x5481263273683a291a987758a0642a7b863374569601415054320 (packedPaletteRows 0 0x0),
    color 0x50a783967a249680196128413a8a3a56824364572012057457610,
    color 0x712694846a78a93022581235382a7a47819563479701645056120,
    color 0xa962570536260438a3437981749a548672a8739a0912051817250,
    color 0x5756789849a6423a923230581275996a715364574801418017620,
    color 0x940291a6963870a5674a582987a3174685a365470a12012372610,
    color 0xa85212a64725089678416a839346a54316a365474801027371520,
    color 0x4285993a5097348678a8a026a46757036a5386155612142012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3074] treecertify1044_3074 (by decide +kernel)

private def treecertify1044_3080 (α : Type) (reject color : Nat → α)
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
    color 0xa3998a7437802845a7665029826104678745a3185621315013420,
    color 0x83603952a797a86543a92730763a0481719a42586541512012430,
    color 0xa79619035508a34956486a7237624567847528910812031421930,
    color 0x081466754328759a5987908629a48a1079a627415613235021430,
    color 0x84630587362054978647aa895394a276413a72645912015312780,
    share 0xb614352a934359a6b74a9278501a8b2459a457165602139012430 (packedPaletteRows 0 0x0),
    color 0xa7532844962174803981a67a2956a7895847a5615603231012430,
    color 0xa386572834620958a54460237910735499461a75591217a016820,
    color 0x62347a8897a5463a5397835932814067892475165601215012430,
    color 0x850936746a624033794685717a942857124791830915023125460,
    color 0x861343945735a9814a527860a7695a24748796155602138012430,
    color 0x3a052837467483945860972578a249a07986741a5612135012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3080] treecertify1044_3080 (by decide +kernel)

private def treecertify1044_3104 (α : Type) (reject color : Nat → α)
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
    color 0x4388256a7845902670a957297a870396591654385613421014320,
    color 0x698a06537059a1478243574179889762a37a24685a12013423610,
    color 0x09825692743817a18270357a196a148078574a9156349a2012430,
    color 0x64725405392705968a83876184a9396a723763a90912051314250,
    color 0x79345a23a656937048714978a248569a3279a3155601261012340,
    color 0x9860573741a30a7164a27839394a86957638942a5912012428610,
    share 0x21a73b4973b61935a3a257a956b450687b26594a5604192012430 (packedPaletteRows 0 0x0),
    color 0x983a4722954495876128673a69245076868a73195601351013420,
    color 0x5a48036672640139a7854a3a84969758145a89710712032125630,
    color 0x21789695884907a4572a413a71558473693a5268a501032432910,
    color 0x8024568277092a4a91975827635948a67457961a5631361013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3104] treecertify1044_3104 (by decide +kernel)

private def treecertify1044_3136 (α : Type) (reject color : Nat → α)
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
    color 0x792613a36359485a4048575a671a6078929435a64810214726310,
    color 0x130578275a806576498647749856a934849863120623012412350,
    color 0x805526123766895a497470837928a38a975573469610124341520,
    color 0xa1a725643283705819a27869956389a6768794155604132012430,
    color 0x80359a13856a76964327a842645470a3926783499210152471350,
    color 0xa87348a2945140778169859a52642569a659278a5603731012430,
    color 0x2376280839596525404761a879459a48645a93787610321413520,
    color 0x60549865472135a9393a682417a86075432a8597a810213726510,
    color 0x6508643983705973589764a5749143786782396a0621012412350,
    color 0x76397253a08a79864802933a589a9045742865175614152012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3136] treecertify1044_3136 (by decide +kernel)

private def treecertify1044_3200 (α : Type) (reject color : Nat → α)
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
    color 0x42083376378545a879615aa794285a60912356987901241621340,
    color 0x45605343793a184285a709626a875a76504682758912132016430,
    share 0x878b9733563928456b495a602761a6753a23651b1b01214027380 (packedPaletteRows 0 0x0),
    color 0x86720a4a875936454380637a692487906937a1853912125051820,
    color 0x97a487336250964523917aa94586305781782a358601241521340,
    color 0x7850359379830248a47651269855476a96913478a012021416320,
    color 0x65776803698a49471159732835749352aa2534168301021426a70,
    color 0x27896458a50739768a31745273639562a1584a966401021321870,
    color 0x26a594714850339a496752837197536a8a2648735701012326410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3200] treecertify1044_3200 (by decide +kernel)

private def treecertify1044_3328 (α : Type) (reject color : Nat → α)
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
    color 0xa0785945872619a358748360269a5536789764356a10124314720,
    color 0xa492367523a7804719885931983567894128765a5604261012430,
    color 0x7034752a6352189849a2a9706546934a79638274a710152416350,
    color 0x897346a32a9415743a6796187a3248507716a9825602156012430,
    color 0x57539a823469a256467a9023a670476859a765148910321413520,
    color 0x2308748655809647552976a594779634897162340613012412350,
    color 0x6053174864753725424850538699876a34798a23a910162321750,
    color 0x205324990516a15676985787a9378a649a1964825643132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 3328] treecertify1044_3328 (by decide +kernel)

private def treecertify1044_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6146] treecertify1044_6146 (by decide +kernel)

private def treecertify1044_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6148] treecertify1044_6148 (by decide +kernel)

private def treecertify1044_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6152] treecertify1044_6152 (by decide +kernel)

private def treecertify1044_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6160] treecertify1044_6160 (by decide +kernel)

private def treecertify1044_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9a64803973450678595438a144286a257816596a127a71023123540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6176] treecertify1044_6176 (by decide +kernel)

private def treecertify1044_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8923542a3867549aa2177169296a874705861a79368650351013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6208] treecertify1044_6208 (by decide +kernel)

private def treecertify1044_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9264053a47a75093837476851586724a16852985643301023126470 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6272] treecertify1044_6272 (by decide +kernel)

private def treecertify1044_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x483968723a8314a9a679173869a52754760821a6459650251012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6400] treecertify1044_6400 (by decide +kernel)

private def treecertify1044_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x89923737650374a95416a80267a25820481746a2851651536012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 6656] treecertify1044_6656 (by decide +kernel)

private def treecertify1044_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x18768543a93047969a64072855173aa402858952a16652136012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1044, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1044, 7168] treecertify1044_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044 : Classical.choose (branch_form_goal 0 4 [524, 560, 1044]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1044] [1090, 1096, 1216, 1282, 1288, 1312, 1344, 2066, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1044] [1090, 1096, 1216, 1282, 1288, 1312, 1344, 2066, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1090])).mp certify1044_1090 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1096])).mp certify1044_1096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1216])).mp certify1044_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1282])).mp certify1044_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1288])).mp certify1044_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1312])).mp certify1044_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 1344])).mp certify1044_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2066])).mp certify1044_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2084])).mp certify1044_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2114])).mp certify1044_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2116])).mp certify1044_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2120])).mp certify1044_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2128])).mp certify1044_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2180])).mp certify1044_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2192])).mp certify1044_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2240])).mp certify1044_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2306])).mp certify1044_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2308])).mp certify1044_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2312])).mp certify1044_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2320])).mp certify1044_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2336])).mp certify1044_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2368])).mp certify1044_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2562])).mp certify1044_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2624])).mp certify1044_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2688])).mp certify1044_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 2816])).mp certify1044_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3074])).mp certify1044_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3080])).mp certify1044_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3104])).mp certify1044_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3136])).mp certify1044_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3200])).mp certify1044_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 3328])).mp certify1044_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6146])).mp certify1044_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6148])).mp certify1044_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6152])).mp certify1044_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6160])).mp certify1044_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6176])).mp certify1044_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6208])).mp certify1044_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6272])).mp certify1044_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6400])).mp certify1044_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 6656])).mp certify1044_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1044, 7168])).mp certify1044_7168 ht

private def treecertify2192_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013762aa959b762745ba90856b248507396376a55641231031420, (packedPaletteRows 13 0x34801a0845021a241110848822421220913042b80a5c048d8110c04)) [(0x0342b76619a24587ba19079562b4859703a7ab635631251031420, (packedPaletteRows 13 0x138088a101d021e4051120b8885c412a180908498242409118410c04)), (0x034b2a9a17725997b61706856ba4857603969ab35631251031420, (packedPaletteRows 15 0x4e080e8105300b94034808a2405108488224211e090904478212409118410c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x012485796b2345b8670287645940386b63754a6931521041320, exclude, exclude, exclude, color 0x48a398957637a7a452608837a25604892764507102131261430, exclude, exclude, exclude, exclude, color 0x08b84661928a529170626ab9936ab048498755b341231031420, exclude, color 0x0474b296954978a2607a536148576039876b356132152032410, exclude, exclude, exclude, exclude],
    shareMany (0x0183256b7998b2454728a37035897708639694385641251031420, (packedPaletteRows 11 0x4e100690034106a015ca02a2205108b84254142a028d012)) [(0x7240b48651390a67146509a8a68745081748a9579a31232732160, (packedPaletteRows 14 0xaa0034202a015cc0125009202b8a05c482e2217108b8821c120e084b014)), (0xb95a24861930546a146508ab76b98408175a2b948931232032160, (packedPaletteRows 13 0xba00bc103e022684134107a04550096500b202788424210e0907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x051729538675a934a4164680b488670a159928676831232072530, (packedPaletteRows 11 0x56081690094105a010ca02a241710878244409120289012)) [(0x03877591856593a4a4b34108b472648705997b255821321021630, (packedPaletteRows 14 0x2b040d440aa10349022404d14078903c442e210d0c0b8243410aa0489012)), (0x084774b6b2357961b4a3a9505a426107a94936821821313092650, (packedPaletteRows 14 0x2f04115006a404508228211404494024809e240f110788414412e0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b002538624a73a955680a490549a387618544b183126a61320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0457923819157283b77604245a636847059694a5a831281059320, (packedPaletteRows 7 0x25201a405712098840c142e048f012)) [(0x0387ab526b95162879b8605498a16405789679454821343073120, (packedPaletteRows 16 0x9c201d40168107402a98014a0224055120a8885441261803084b8280c092e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8496353789135582567a5b781384b6a06ab28ba021412024350, exclude, color 0x0a7975591583bb231a0142868650a97b6b8a978231263061520, exclude, exclude, exclude, color 0x629890b45951a4615367054a67721865a263870031243832140, exclude, color 0x7942784813042598907a5268085476a9697a856131263031420, color 0x8467913489586561342978a12065974865a47a4013503203612, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa34901628773b56495b6799752458493a70175648523121041320, (packedPaletteRows 9 0x15a006c1056020e841741008a03409160297012)) [(0x64a702581952872b6917609a576309a547878695b931231031420, (packedPaletteRows 8 0x6c0225401290094204a0144a02a4815202)), (0x07248a794ab647a7863190659ba1850694a469585631253031420, (packedPaletteRows 15 0x56081e820f4087a023d008a600524088a044422e1803084b8285c112e0847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9268458746352075a20149379684039578667948a811231036520,
    color 0x4936559762208a1919a88745a8176728369348765602134034210,
    color 0x9068057574374502a3947386a2924169850689a44812123a31570,
    color 0x453192694730825665a8792617478645a91a95768701243031520,
    color 0x43160082490867515982745384a79a65340a71959712632532180,
    color 0x073945742a845667192a09a5863396450a7896755612132032410,
    color 0xa38976864184150a93a5094345729102986755785621263032140,
    color 0x0134427a75958437a668078569378956043943655621291031420,
    color 0x86352a844926753a8507937496857146098957a6a611243031520,
    color 0x87439a24401759176a250395a180938564a389a65662182032410,
    color 0x0447a8565821639a8973920835a675894706a6457612312015430,
    color 0x058742594aa4397139a87806687a539805a293855611242032140,
    color 0x0324a5861778264a97a617055293947805a46a385681231031420,
    color 0x842378495740296aa769086532709758346396575611251031420,
    color 0x07a878629441a506646598856a294238750347915912321013460,
    color 0xa4561243788374759886a949a65675901a4237659300202152781,
    color 0x054a265663289458a794a0a694539805746839a57411231031820,
    color 0x02396287543829479596a77859aa6475038675148513121046320,
    color 0x700624965787316a14659a8048975108475a25975931232832160,
    color 0x458753a61570836434a7190568a06247958a79269821321021730,
    color 0x3794842a53258607a97651682a90a978364417a95613281014320,
    color 0x355681a7987945a469047647a5869204358184a59823121021370,
    color 0x1324698580a9577529a706376a20857634969a455641231031420,
    color 0x3a9a457814872a87316470769850965234841965a823121069370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2306] treecertify2192_2306 (by decide +kernel)

private def treecertify2192_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa34b291527860a3497a8650778142073948167544935126861320, (packedPaletteRows 10 0x2b0107420b9802ca02e48110c0882103102d8416c08)) [(0x2a64b1a58669283a739504679a574372548134b58570121091360, (packedPaletteRows 16 0x2c045d402a8415410aa025500ae6009280b8905c442e21070840828341219840cc08)), (0x247876aab70a3b4998a3b2866b9183167ba18b275630142021340, (packedPaletteRows 13 0x9c002c10252012811128078903c420e108105098122b1015840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a367572839648a279458a098537816257456b512013a091230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428b1377a85924ab4805679ab48379b5867159a48930121051320, (packedPaletteRows 17 0x5c006c0115200a810d402b9805ca01a40551203842041416090d04238123308198110c02)) [(0xa7268b3b47562a3b94056724179136478958b1344780125051320, (packedPaletteRows 14 0x2b8007820ac044e009e804d202889044422620570c0b8420414260252c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x32195a697087a873249a87927a5698496835756140261041320, exclude, color 0x6825144a83973490586947583654871893754b9270121061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6075598436a34275845bb74017ba8387196236ba9810214a16350, (packedPaletteRows 10 0x2b080d80879012c44162105102a86054110e0497014)) [(0x759538243763a095b4261078867a2a96b54265490810231417530, (packedPaletteRows 11 0x4e802f040d440ba104ca02e2407108a8420c142a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x36202a43674b5b49310b99574a5b732aa392678016271516340, exclude, color 0x584b52437364538a904a96a28b296a519568ba9110263012540, exclude, color 0x6537437b04925749a9a63176baa061272537438015214216590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a695b83535680968a40467184514ab8ba8321549b32120a2360, (packedPaletteRows 13 0xfa007c103e00a6a01330098904c44062113102b8212c09020297012)) [(0xb1573b923649a027839708657a696b8a7687b134a620121481320, (packedPaletteRows 13 0xba004c205e0802820730059402c809228090c098422412120893014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x513ab928b4025374807567499347b8b8a71344b820121571320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4272619986084a7382b6a2a79853a59b819583675630141041320, (packedPaletteRows 11 0x2602130045480ba0815021e500d120b8883442020a17012)) [(0x91b64657b38574396804762b59aa942b834291b55730121021360, (packedPaletteRows 16 0x8c201602228815404b9803ca0224809120488444301e108105088244410aa0495014)), (0x389b2677350a741b45a586659381b45695821a9bb410232092130, (packedPaletteRows 10 0x2740078406c0445202a821140448900c21020a15014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6087822baba64459670784b553876a1374a25a43201315612b0, color 0x597356b3403451a6a2b8646a98a16b5986b2a84120132029530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a5124b37390598a5047679581519a482a9368561732120a2370, (packedPaletteRows 9 0x98084c0145202e501312018815c302e1081014)) [(0xb7971948b325a4a967046754ab9329648421a3b56a30121021370, (packedPaletteRows 12 0xbd005e0817010f4805a0444a026404b108886004140a0907024)), (0x327ba14963692887530765428ba5347681598734b940121051320, (packedPaletteRows 13 0x11820aa8015202a600f280692044482a2215102984204141a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa2647a83b34b7840467795b141a05831972859b563212012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x367a52144692869437085a4159389576456a78497a10212035610,
    color 0x32a743956a0648799274a58287953417589985a76510132021430,
    color 0x9364029748a5810363185076a9407925828a75948214126567310,
    color 0x493a5261a430728569548a281797684a987419635601273031420,
    color 0x742308587994310a656075a81960a42982a986745913127628310,
    color 0x837051492a38947a48507642967657a3816a7354a420121651320,
    color 0x46871933a50358498a76a28792456738256917a55620141021340,
    color 0x318473947696836a450a45a5264958a3282931765620181021340,
    color 0x6917426503758628a5749a34879a6419559341288510232034170,
    color 0x402a997627548383415670768216a497815386a4a830125156320,
    color 0x6883561274074526749aa5989237a4a5987574363a10126081420,
    color 0x93158532a4340a276a4906754291839585817a64a770126861320,
    color 0x4a6936873a0827152389572965494635a82937a6a510142046310,
    color 0x93a718052828743936a5657542a6530878a139644004121671320,
    color 0x2457638a760184595496a7485768a126536291a87910323023140,
    color 0xa48348923a246897a106577592a5793683857a946910121075320,
    color 0x732497860857244685561a352498a5674a1456376a10231031820,
    color 0x27563428340a79895a068598a42635847a3895647a10121461320,
    color 0x65a42a7346061895832593674798a587294794387810213014560,
    color 0x76a99255174a801384a360759473546782736a940510212462310,
    color 0x835762147a089475457a963968aa183652456a189510232032170,
    color 0x834a1a5597293865790476a652436254824136a59270121041370,
    color 0x3412a4a60564978976a9829a57878935668194a75620131031420,
    share 0xa72134299a74b8b59406757ba92547638195ba346430121051320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2308] treecertify2192_2308 (by decide +kernel)

private def treecertify2192_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09667a851a158b47a47b4306b5237259068842a52831214063710, (packedPaletteRows 15 0x4f002b04135009a204d082682134089a013cc016500710478811c212a0496c04)) [(0x50432879a84b7a56a734b6097581ab640988291a6061252132450, (packedPaletteRows 11 0x4d20265007240a8905c4406108904218120c052e0246c20))] [exclude, exclude, color 0x514738b568057376968019a606248917a963b2041235371b450, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x035a6274676b5869a7198573b9805a362a89b9b131252032a10, exclude, exclude, exclude, exclude, color 0xb7243b64786a357b82875a54801457391a52495036162021360, exclude, exclude, exclude, exclude, color 0x5728949877a305449673b0615846b1a7b419a60062153132450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8395a279b10158748314b7456b079a45827ab8956b31292042310, (packedPaletteRows 14 0xe90074043a0154c0165001140a8905444020a17044b812330819808cc02)) [(0xa26869a7b5408694ab3501b850845193715392785031262132460, (packedPaletteRows 10 0x270415804ac013d201e500914048605c1212084ec20)), (0xa98b3a61b9215865380297456594b60a8826a4957631412024310, (packedPaletteRows 10 0x268413408890104440e208710258423b081d808ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x059748283a3524ab64b51709b9876495028a5b742813231071530, (packedPaletteRows 8 0x9d00350822501320268900c441e0495012)) [(0x0b6795249535890a846b1486a2b263a84505842978132310615b0, (packedPaletteRows 11 0x5d202e821540849403480a6240311098821c300e0845024)), (0x03675b482125491ab45a1608986a6985017483757812323063420, (packedPaletteRows 7 0x5e082b009540459803480ae0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6507a27b82083493478a307b4a850721b445b48123156156230, exclude, exclude, exclude, exclude, exclude, color 0x02737aba45842a4b949b0857564079189b8a778112323013a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5674a35307154846a280b7a80648ba574876a98123132062510, exclude, exclude, exclude, exclude],
    shareMany (0x805b186a78759046364ab60265347ba2827195839032171231460, (packedPaletteRows 9 0x11820aa405d0416501711048425c141e0917012)) [(0x509a28bb487b904a647aa6013584916b7192463b80312321324a0, (packedPaletteRows 12 0x5d002e1017040b802ba40550426500f24078a03c301e090f042)), (0x46b83152965a230b85790476958145968a981645763212a081320, (packedPaletteRows 10 0x1340098206a045500ae601720238901c40820295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa6b458189951a3b3874047659840588623a4549231216062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0437295956658247a7168072a867049535438619b813241013520, (packedPaletteRows 6 0x128107280289044211a0911024)) [(0x0b762a387119347a96510b4653a896074a32546764512a2052310, (packedPaletteRows 11 0x3e802ea0174804a045d012e805128088601c210e048b014)), (0x8b6a1a9278302b7a980958465793056baa615b975452121061320, (packedPaletteRows 12 0x3c203e01230057480ba0825020e4807140386024120e084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x067879a2523a4079883a535b471598b0a83675614212a031420, color 0x0797ab39a15348769840628a6280a7a468791b8413231012930, color 0x7136a887a28b935952a564603497a5a38516445042171061320, exclude, exclude, color 0x83604545725746369a87079850186a7476a9294123132021530, exclude, exclude, color 0x08723a445791694160864a763890542458637a8513232072510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0395a4361718098375b927465785936a0298673a5721412084310, (packedPaletteRows 8 0xaa805d042a6015140b8885c142e0297012)) [(0x036a843b1719087395289746595a736b05974a36a621412024310, (packedPaletteRows 12 0x7c105d2016804d30069402c80a2241110488815c30261085012)), (0x3b50704813172aa64305869a4243950876a785344781216265310, (packedPaletteRows 11 0x2e802ea017480ba105d042681174046a013c48260905024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x416875a2467289a3502ba9750b9a68574198690032173835420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x920076984658a48637a6504533870569153a92787a11242132940,
    color 0x736905882524760963a4087354a4806719559784a912123135620,
    color 0x43773a992628146a5a846580a4996451785917341602128057320,
    color 0x51389a59743a26787853944652684a0976743198a402121061350,
    color 0x75a3507629231058490684a79408657a396384a78912121436520,
    color 0x9a78630267023a35940586489540938a77319a546a12121457320,
    color 0x308641aa542a395884979706567794860a27a9486012153231450,
    color 0x38947484578619a71953021a72605a487957a6386002163235410,
    color 0x84975688a309243a19750193706a79823257a4686011265235410,
    color 0x32456a59160a7279386803879079a684558a69479042123135420,
    color 0x0a83386234982a1675694507a456974a038475365612121074320,
    color 0x397a85454645a078a83216032797a164894816276001253231450,
    color 0xa649615528039a4778599a065240a683515468238032121731490,
    color 0xa4066a481913987a485905972578240a6296a8477031213236410,
    color 0x7358286a4960945164057847a3460875985279349a11232032610,
    color 0xa4462959a81376538615897343961584a6827a548500202142601,
    color 0x9a3552460357844769a87979a684051a32438a658611212032490,
    color 0x053a442927a86379635780a95983074a663857948612121051320,
    color 0x7567964835304a795412a8014a806284579985272813231016530,
    color 0x8750a4672424930a9638057661801954815693744932127a51320,
    color 0x8037590a6965a4324a71404380657492a24756199812361217530,
    color 0x40695241931096758a058786a24305896a8723549631217a72310,
    color 0x072651a73a1045758993085978357492a6943827a041216236410,
    color 0x631575620518493829270aa838906a74397348267042151936450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2312] treecertify2192_2312 (by decide +kernel)

private def treecertify2192_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x081a294b361725897a350645763684a7029967a15623481014230, (packedPaletteRows 10 0x2290114088a0154a02e181708468125b102d8116c04)) [(0x0a1469b8261735899b2506b56423847b059785a15632481014320, (packedPaletteRows 16 0xae005e022aa015480aa1055042a81154047a011c411a2047084b8241c091e024ec40)), (0x729848b97265470aba036834519a0158397167255632146031240, (packedPaletteRows 12 0x7c0456012e8405404994054411a1817024a80a5b102d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0b1827479348a0695a951645783459a02a978571532420a2310, color 0x6742a41b5972b5a49105a62409374658a5917b5331261063920, exclude, exclude, exclude, color 0x0148925275908ab73ba85a7338754b90b914556432181031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064a4569ab281719870637189b527608978329545632154034210, (packedPaletteRows 15 0x5e011a840d408ba023500aa601328079015c410a1817044b8125c052d8116c02)) [(0x0723148835950a29b1a6a58674869735067a45285613472024310, (packedPaletteRows 15 0x56021ea01741039015c440621110c098284c12260857014b8095b022d8094c02)), (0x0a2386791a230767159a45918784a3950b7894525613482024310, (packedPaletteRows 13 0x15c00bc0155082a811540239015c40ae084d024780a5c04a58116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa237145984248608585a679460b85718795b40b302131579230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b873a565b254369781208a49875671804949ba79812362071530, (packedPaletteRows 15 0x56020ea00d480ba205d082e8217408ba0224808e210910228601410960489012)) [(0x0747b285a925630798346a14378a65941708a4976813212014530, (packedPaletteRows 13 0x15804ba804d082e600b280b8a05c442e2115104b8811410aa0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a424765148a309377891b568786759097285635631252032410, (packedPaletteRows 15 0x56802f01138021a044d00aa600d28099015c42121811084b8242411120851024)) [(0x8ba99a629b10423731420b678b90746587b648a15432671018320, (packedPaletteRows 8 0x8d000e102e840f402a9402444262093102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa847187ab8ba99724906b947074658b463a1719332161064320, exclude, color 0x0776249513987abb30648a9515a067356b71a56241253034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83b00591a52a0813527b89465649ab7809284b6aab13612624310, (packedPaletteRows 10 0x27004f4103a021d00ae480f1104884141416048f012)) [(0x02a7b988b665a9274731089ab7653a08954836171831251053620, (packedPaletteRows 9 0x15a006a2015082e6015202b8883c412e2049024)), (0x0a875196931542379528604783670598a74658a3b832141046520, (packedPaletteRows 8 0xaa8055202a840541069400c108e048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x325a7194606288907a9a2794305a78698753447156231035620, exclude, exclude, exclude, exclude, color 0x48653b178759b799186a71206598b738b792556021323023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a42169b73578b756804759678903b5a16385a76523121041320, (packedPaletteRows 9 0x15a008a1025022a601328039201442261809048)) [(0x713425aa8907866a9401b894540693a58813569a5623521014320, (packedPaletteRows 10 0x1f010f8047c010d082e810724089011442121097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x072856827a105613a82958475147a980a948bb9132453034120, color 0x6795403672b58455983a21948247608b31694b4103123821750, exclude, color 0x2137568257a299a96486a55037684aa67413565043121041320, color 0x01b49626837a497a04782938a096b4563914865823121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x053254874682407aa6956792a9a76534034185978911231036420,
    color 0x0677658425953a07a9517439846234698504a9268a12831031270,
    color 0x326a4866970945784597a285a96735a605a184367812132031490,
    color 0x0354963276681a098a9284645538947607298436a417152052310,
    color 0x314275a9a8807365a8927829449687a3565341975602161041320,
    color 0x0a2541a957879379860a478963945a06716387596523121041320,
    color 0x813449896130a674a56701752a90942786a786535621293032410,
    color 0x5376627a94410698059a79a43804a197613685744a21235035120,
    color 0x8937576a40258774a106368a109546a8725649386411232039510,
    color 0x89375472204675366a097528a0914a875a4859375612183031420,
    color 0x623828775a05a41249a4098a697907436a8465375913121068320,
    color 0x06271847a9a9465845690253297475068851a6379832131031420,
    color 0x847928697330a175a345096540593a84653249676711282042310,
    color 0x8394758496308165a4096572a0924876527659485611273032410,
    color 0x81340a7459907628a9817589a6934758017485365623251014320,
    color 0x57643259a81387a579148a67910395a782987a534306202102561,
    color 0x09352796573a1464a60881a49948650737328a694a18212032710,
    color 0x3986a284a0427546950857a6904389657687953a7a12131031420,
    color 0x4007538754652371a9980a34a19867a9054654822812362164530,
    color 0x2463a544611837659a719035789879a4587952435601282032410,
    color 0x358972159397160a4a68a44650a641879267a931a413252082350,
    color 0x379409a6475389a11a604825780673a5471854695623521014320,
    color 0xa302895110794a76689387156384a7590259378a5641252032410,
    color 0x45168379094a287895a668a578a306594a4169385623121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2336] treecertify2192_2336 (by decide +kernel)

private def treecertify2192_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x32651967b443729745b7868a57909825b6461459a520131031270, (packedPaletteRows 10 0xf01078042a105c44120901014b8092308198110c04)) [(0x834a2176b49ab24b630587b5894592473a619b547630121051380, (packedPaletteRows 14 0x230407480a98034a026480510828813430260a0b024080a3b081d8104c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x63577a9a5428754168b59b398a746580a89141822013104b230, exclude, exclude, color 0x3245989b4417abaa8b5785a90a3578498743265190132032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a2459a4378b96157b6041b68320346579a387a99810231614720, (packedPaletteRows 14 0x2f010b500aa4055082a810530058882c421620510c0882844110e084d012)) [(0x82a7513b64490a34597a066948b0b7493a5156749032121b71320, (packedPaletteRows 10 0x2340118206c0446010a90054080a0254c02a404b108)), (0xa069318827283bb75959767562998743560156744630121a51320, (packedPaletteRows 8 0xac1056022b009742069401c48261097024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x56a0284361495278a3970947583a725882b7a78016241513640, exclude, exclude, exclude, exclude, color 0x02b87a437967a855490a85b3376058919837ab5114232012740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa95b1b9278437a7953047684259309548631a485b562121061320, (packedPaletteRows 13 0xf8208c044d04228113402594024901a405110848601c21020a0f024)) [(0x24699243871a32583a0675a79847390688375194ba56121057320, (packedPaletteRows 9 0x58084a400d1012840d28069014c48022211042)), (0x4159b3a243794a93a406756728b3096788a7b934ab52121051320, (packedPaletteRows 13 0x98088c010d4006804f24059015c482e220d108b8823c30020a11042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87438995b248337a40b35a53b7b54987497b856120121021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a072765b81359b86979484568903647a34298769b10212412350, (packedPaletteRows 12 0x3c015540169015440aa1045012a8047202b8900c11060857024)) [(0xb19a2933546a52734a06578694570936856371b4a924121071320, (packedPaletteRows 9 0x17a007c105e011a481320288843430020a11048)), (0x3a7817b953235789450b844a95483ab79b7149a56520121041320, (packedPaletteRows 8 0x3c101e00a69015420aa084ca00a1801014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348708362a135996a79025647709a3856b8a47615612421014320, (packedPaletteRows 11 0x1e0092809740269405c80ae204f084a8285c109e0497012)) [(0x0a5b138859284b397b60982b6467039b8b9175346547121041320, (packedPaletteRows 9 0x15500aa4055102a8213408aa0255009648050c0)), (0x7a4912397b235a3b5b89829ab0b5938a4b31854a6540121041320, (packedPaletteRows 7 0x3e801f010f8047c0145020a1801014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x83a654138768a35804672697470253948147a93597521210a1360,
    color 0x0296887a497a329a5687a0326984310897673469561412a031420,
    color 0x610898023aa9344a750576542977a906893671847832121461320,
    color 0x32157a8476783a869396745460a368145645a298a810212052370,
    color 0x32a7418a8353a7876596985744076593819463856502121041320,
    color 0x91485372a3a7043950867a2480859634736891544062121651320,
    color 0xa54723676449536574015893a81318796a4829768910232012750,
    color 0x297862978a4954a30578a91461308479686371544a30125651320,
    color 0x94271a563564847269725a869053497a87314985a820131031420,
    color 0x46a072938147a93650867859a9542a0873625a940213126845310,
    color 0x59344279a527867a4103656259aa7684359365478610121039420,
    color 0x986514342a5948a37805672469a70564876185348a32121071320,
    color 0x8346781673248991635291546079583463259678a910472025310,
    color 0x1743065a828375691a909548670946a35385671a5622481014320,
    color 0x5698297436724546853a32a59038476596945187a710121083620,
    color 0x83a94172a3547a4307586529a348097561758a345692121081320,
    color 0x344a6956562485a27089963a70827534a2957481a710231831560,
    color 0x2449389a38629375068758a297659304aa738649651a121041320,
    color 0x299a47534761357453089457a688532679a62a97a610261012340,
    color 0x5986139a677a434a780476678422640582813a959435121021370,
    color 0x9a63217a39478174535086869396485a786259340710212452310,
    color 0xa38464996737a52a0871259867853a96447135865610251014320,
    color 0xa276939691386831284a157a60348a597875a3295640152024310,
    color 0xa8564786197536180476675984530a27884731a59a23121024360]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2368] treecertify2192_2368 (by decide +kernel)

private def treecertify2192_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x041748a85365293a38a52690b7914a09827916785632145021340, (packedPaletteRows 13 0x178087a8025202e810f300894034901e2417108686034121a0895014)) [(0x017a5b8934348576487384602754b60895bb61255623121021340, (packedPaletteRows 14 0x2b20155009a4054c01e5015140a89054442a2115104a8811c111a0491012)), (0x24937257b81034a9a5780a68b864580ab3968b725613417012340, (packedPaletteRows 6 0x2b04058084a104cc0060903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83592078164371ab6a3ab802a5794ab81745605102356462130, exclude, color 0x78093b694308a4792a789a86122516804265756141369021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02ba3187b94537b8387595066791789302a896ab5642145021340, (packedPaletteRows 10 0x2b20155002a2015042a6009140a8905442121811012)) [(0x087260a1a635741ba497b39068957b4963a925a64813212532710, (packedPaletteRows 15 0x56080300914808a2045082282114048a013ca02e220b08438242c09160297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04889aa643a256892a4780927b6475908254656139131021430, color 0x0386092a77590245467ab4898378ba95415b9b8123124531720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x061258743b81a935b67504a89463719805692ab156432a2012340, (packedPaletteRows 11 0x56021a900f4106a0124a0224817120782844108e048f012)) [(0x03296458b745963aa8160764278b782906a75b185813241012b40, (packedPaletteRows 16 0x9c805e010e90074103a041d011e805330089404c48262213108988124302e0897024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x52a6ab93840962b89365164b3a741368b518a18013245045920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2753a4b395a27199361b4a7663145ba2568474b071040210592, exclude, exclude, exclude, exclude],
    shareMany (0x79406352671623a41754a08529730a8596765148ba83121045320, (packedPaletteRows 6 0x2690134209a084d008e048d012)) [(0x035194726496b774a6ab804b92868705394b8a498523121031620, (packedPaletteRows 12 0x7c10360106a0074203a081d0216600b24018814c302a0a15014)), (0x972409a5433628b5a305678627a13657098a38546a17214014320, (packedPaletteRows 9 0x9900bc1046021e841140859405c482e0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x265548b9a7938873b0265654347061984896798103142172350, color 0x6343958671643942187794822876405951794a7052131028530, exclude, color 0x6a554626475871b7528487a239287460187b4b403213103a650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x614b625738b5068594049a9b652a038496b581467923121031820, (packedPaletteRows 11 0x56012a8097300b89054412e205508438281c122a048b012)) [(0x08479b47672a052436a983957283865947015a975613251031420, (packedPaletteRows 15 0x4e02229011420aa084500926017280692034302e108d05068243410aa0283012)), (0x03b85ab947a6359274720965972284a70b5159b656143a1021430, (packedPaletteRows 12 0x9c101d080e811130088a0444822220d10888812430260483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x925747a24643503a160896a69578061597a678a55811243032140,
    color 0x43003957a98a7623268a5470a5689672051985469812134145230,
    color 0x645179496a3015a424a8576273218832759a85948902136036a10,
    color 0x375a98364840a765873509a24282810a967967355612145021340,
    color 0x638437685710254357914aa568929a5476871a659a02131028730,
    color 0x27398274563061486a09a75916a8740a956a89526514132032410,
    color 0x41273566797923598426849847aa03958278a1693605131021540,
    color 0x7344016985295685636a80297a808273a95a59745613124024310,
    color 0x0149306528a7548271a679498a157346098728636a35142923510,
    color 0x53685a74804936142720977396a678192a49a4154902135125830,
    color 0x84090a7268617a39a53248503a9685908a2674567612314514230,
    color 0x6712594965504a18748a02674318980725985734a932136036510,
    color 0x455807979462873538a424a065407316958926a5a913162021340,
    color 0x6350a8634710743698a7458759a7592a86046198a422131052630,
    color 0x986263aa6430a85754740947986045791685294a8a11232012530,
    color 0x08645979286487547a260583a1937426089a56377912135032410,
    color 0xa5846a96690a54538779039742820615798378250811243231640,
    color 0x19a4364882341a385958674368527a53961927637605020120a81,
    color 0x356247898a41a703781384a9176959576a1a26875603252012340,
    color 0x762308491805971a64a94368453872a3459a52675813216072a10,
    color 0x0494630a85391684a976506792a205a9738827515a13241712340,
    color 0x19586343677614275a42597a8936840529a9a758a402131028630,
    color 0x91a244762345a86589167079a56345697a8831955607231031420,
    color 0x823873950976a41a356a01976487016a389a29575641242012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2562] treecertify2192_2562 (by decide +kernel)

private def treecertify2192_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5697a5b437348514790861b6927870362a928497a910251216450, (packedPaletteRows 10 0x170111804ba0424a002220908438281c120e0851024)) [(0x803a54b4371675b678789a5a928275069a19a6246910254214b80, (packedPaletteRows 9 0x17820aa805d0802820730039010c120a048f012)), (0x568295b4377485947a18093796bab046287b47a60810251216450, (packedPaletteRows 14 0xf0115804aa0244a022404512028841440aa108305038244c092a0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a97624974a137b480134689270958438237908610261512760, exclude, color 0x96875643774351b740891569b24069373a8b6a3210251216450, exclude, exclude, exclude, color 0x80a563437561378789137948694057235973496210261214580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a0b355a418168a7586251678407625a6745398420123623410, color 0x8904a862465769356176a879397548a047938a7120321321460, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079153684a2809379846bab8a476a73b0a3187655624121021340, (packedPaletteRows 10 0x2f01158027a085d02266013202684214120a084d024)) [(0x028a57b6593b97478374801894690386bb3672195614212012340, (packedPaletteRows 15 0x56402f00555003a2054c01a5011202a8a054482a2215108a8825440a6048f014)), (0x0981857b644b08a73464a524a96369a50751b3295623121021340, (packedPaletteRows 8 0xac104d1026840f40289011c211e084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07624398ab48b2b8159570187a5b079613794a585621323013420, (packedPaletteRows 12 0xbc10560112880f420698034a01a40490c0884224112a0495014)) [(0x0186579b4a4a15785a2830a8934608729972b4655632165023410, (packedPaletteRows 8 0x9c015d20068413402890134422e1807084)), (0x097143984648a1b875a5702676520794837a48595612313023410, (packedPaletteRows 9 0x178209a404d081a8091280b89034111a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x047a84a96367894568a0525a652b408787a4256132131021430, color 0x3844091a37918a863075698aa47398693872457210216264310, exclude, exclude, exclude, color 0x8690b3a5b38369804a54561489305b532841975217212014360, exclude, exclude, exclude, exclude, exclude, color 0x0b3785a64640548a1988ab24568a90953a42b56121323023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x038284379bb20396ab91427566b5a89301389ba55615421014320, (packedPaletteRows 7 0x55041a808f280786034212e090d014)) [(0x09a273946b12576b8b09b476a385490767546ab15613251014320, (packedPaletteRows 14 0x2f01114109a044d008a600928079011448222205108384244140e048f012)), (0x6471359a948327570865347ba2a0459179865a14b520138184230, (packedPaletteRows 10 0x1b010d8049c0155202a500f20208880c420a1093012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x049b7a318230673685ba56878726b9102b687561a1424024130, color 0xb4537469b9327a90865385a140268729685b476120139184230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1807b99366165a5804891b30645987254738956723412024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a79b46a2b17179362708516a3870592ab239a545643154024310, (packedPaletteRows 11 0x5e00aa841140879014c44222107084682814121a028d012)) [(0x817baab943029b560879274563098574a697b1855625121041320, (packedPaletteRows 18 0x2304118083c0255201a804f28069015c50262417110b8841c412a1807084482824108e048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0ba972b4758276b98038392b3857904a5a89b56142151031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72ab604616a5391584ba75346a5780853b2a656183242042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x59a70872466527363849a42184109578a8654a316910253134720,
    color 0x0297a58a84546297348790326784810576a4a6936513129031420,
    color 0x07387964a5320965832458a9147863a7092538675614192021340,
    color 0x8764a23597357863a99084546a980314727384960410152162350,
    color 0x123887a957319a7986a56a918406387a9a7432685604212042310,
    color 0x0639957a4841094837a82598a782465a087a43625612153023410,
    color 0x0a4985767a19132979468561a2930576a4786a525632154024310,
    color 0x07487354a93597692a2640a89149310867a58627561a182021340,
    color 0x9a65a0742346789645388321a127859a0658a9170430124125630,
    color 0x01485a97780363714a7985691293a658097284a65632154024310,
    color 0x75452a96952418937830478926aa6804359473560810121376520,
    color 0x0a9734a47339086529258aa786595a63082351795614172021340,
    color 0x4279368a893917893720a454657a0384668532a90610152452310,
    color 0x078149a3692107a9287a92a686583a9727a325695643164024310,
    color 0x3a95607752471654629a87429a23895602895a310110431632540,
    color 0x04678313a769958a47508269a29506738a7294865613124024310,
    color 0x5897a046231436984a56a146989625740635a9870410213235810,
    color 0x4280a7a60175a9812469175866a754830956742a5633152024310,
    color 0x07645683472375961a789183a295490682359364a910251214670,
    color 0x312a84989472056a72156949a5667385494853175603281014320,
    color 0x744302693a25a765988670a9808146935a7895145613217014320,
    color 0x54238156a8a27992760486395950631784789a350a10234746120,
    color 0x41a89364725a6892174925a688457903a9736a185603251014320,
    color 0x820964a972a89a756570a16850584716a18453695634213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2624] treecertify2192_2624 (by decide +kernel)

private def treecertify2192_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3052b4371940658579987a679387b286340b2576a014231612490, (packedPaletteRows 8 0x8c10360202a01720228840c142e0857012)) [(0x6a23243719468593b6087ab76938b54607353b767415241012590, (packedPaletteRows 12 0x8c0255402a9013420aa0455010a404111088420c142e0911024)), (0x62b8b4377a03653b79094818479a983614b982465410212612370, (packedPaletteRows 13 0xf8403c1036022a8089280b9204c80a22415104a8423c142a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x482a5468054359b9b837ba190129578a57261b9130243132540, color 0x3a9b89aba856767592480547a9490561876450b120132142630, exclude, exclude, exclude, exclude, color 0x3582437762525ba6849a49b11045689a758a398016213013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086427a93854062736918ab5972195780a3685975641253031420, (packedPaletteRows 12 0xbc0456009e90114087940548092241710848810c210e0a17048)) [(0x21749826364a2994580765ba65851a06868a5374a530124871320, (packedPaletteRows 11 0x4e080b01014101a040d008e481710838602c212e0913024)), (0x03672457a8794627988a50b519210a3599384a515641238031420, (packedPaletteRows 12 0xac205e02270047408a92034809e220f10878823c40861095048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41b2a49094237a505862974a90b3476a371548b763121061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09686459347a0228b77256a9b158ba940b718a595632137031420, (packedPaletteRows 12 0xbc0125202684092806901445022221110818821c110e0857012)) [(0x0b72496837149aa37818506784830765a842a6535651262032410, (packedPaletteRows 15 0x56082ea013480ba2055082e8217404ba014ca00e480f202a89024210e0909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa7909644368b7143a60627402a7569234a59756151253032410, color 0x036529a48a3278b46768097ba3804695ab79356124121031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31848a36275a3b9b70686879454627089b5927640620131451230, (packedPaletteRows 13 0x7808bc010d402a9003402894044809224050c0a8422c09160297012)) [(0x014ba3652456798667207845aa530789497ba13556231b1041320, (packedPaletteRows 16 0xac024e00a6804524049015c50222417108b8824c408a1815084282454091a028d012)), (0x1378a918b78506a50b7248691604ba38925746a85623412024310, (packedPaletteRows 11 0x5e100e900740279405c901221130c0b8245c109a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x317889a2073966a2597a6448635a97a53618456042181041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6719384a57b7928506284a934786059156793a5623141041320, (packedPaletteRows 13 0x17820aa40550822821540499405c481e220f108882824108e0491012)) [(0x124a98693817947608b565189784036b9b93724656b3212042310, (packedPaletteRows 11 0x3e012aa017202a8a054482a221510878825440820a0f014)), (0x513294a67a3893680765a84796a503478b7851648624121051320, (packedPaletteRows 13 0xb8205c045e00ae804f240390114422e204f0c008285c10a60497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x50627546325a68328910a176847a85916398746a9410243137520,
    shareMany (0x8473b96b7026a5a489b5092537809a574b339ab65612171031420, (packedPaletteRows 5 0x158208c022520265007240)) [(0x89237ab940ab657349b302275a9096b43a768a796514161031420, (packedPaletteRows 5 0x118408c10460223008b408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x735a829643289a697450769a1674670a886a13540810125451320,
    color 0x0184972832764a9637658054989a065475769184a423121051320,
    color 0x32478a769065386719511897a49a65738853a2495601242042310,
    color 0x379632a79458a354a2608a69747028169528a4670610135152430,
    color 0x97281386a054a647058665a4754609837183a6944023121951320,
    color 0x0136976a48527392a3820aa5486297a5086781955634171021340,
    color 0x09231a78860567392487758694957638083a75265614152024310,
    color 0x935a7874653a674540981328982a65017589621a0620134142530,
    color 0x5242485a78a9646197083139682a3796045475369610721315420,
    color 0x2314a92834892a7658076558916a950488916574a560127471320,
    color 0x958a95692a371834a842706546304a598728369a0710152426310,
    color 0x03879459156407941a6aa871939a428506a475395622136032410,
    color 0x3298974651a439466827a93782764805a48725610610531512430,
    color 0x521846370419a6950876941652960437538569244773128028310,
    color 0x48356605397426548916794286309528a91758a3a710271231540,
    color 0x25a47838492a6a3506855429796a430878395a647917121061320,
    color 0x249733570563946a95a7015984a401a6873a42758316282012690,
    color 0x3261895883475a786a479025976a36958a7196255604121021340,
    color 0x356074a3901a282398a8562a77846931087693515614275014320,
    color 0x592783a7a50638464619683970a72915896285478710234142530,
    color 0x32a417985683186927a19186a8540673967a45285603452024310,
    color 0x4298a91087a679486104986750a567938a42853956312a2042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 2816] treecertify2192_2816 (by decide +kernel)

private def treecertify2192_3074 (α : Type) (reject color : Nat → α)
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
    color 0x052815764a694043a28347a429897635a8073a566931291081520,
    color 0x538a0439140689a724967582a1693487561a05466912312025430,
    color 0x057863416545a209839794133425878365063978a921261081740,
    color 0x075873429386190593a5a827564645a8370378a54912162062310,
    color 0x5978673a45106258348939632a487a29354298a74901261017560,
    color 0x7243958837607145580a69a2138386042a7967a35614125023410,
    color 0xa2595834678543947a84676794110375689762933601212012540,
    color 0x753609a437268415a9689a303574a0815694773884121520276a0,
    color 0x0684529943670853a883a9a48733796a410263a47911272012680,
    color 0x6283082695a46884950543734924731906853a79a911275071620,
    color 0x02865371956318148943076398487439051542a8a971262042560,
    color 0x068254aa897651845391963084a63703984439a83912172072560,
    color 0x048765983764718a9a6158305a227a0498636457a912123023410,
    color 0x06826898751597044367a3a435837a49680943a77951212012650,
    color 0x79643615a42958064a0387a597160497a85375468a12123023410,
    color 0x0a82593754716813a896405437a3680a54186a936941272012870,
    color 0x54a36896176054987a094aa2479793052686328580213215136a0,
    color 0x4095324aa0942838a975069268757049368657148a13121765320,
    color 0x5732978436874a0518936041968526a7923a96373501251216a80,
    color 0x8471538a45305679647a560aa94069472587a6849821321021730,
    color 0x3a78596549407832a4620a146290687a19474a599821313016720,
    color 0xa09782438a139446516705859a65a436098156749023121658320,
    color 0x908135243a0629178a7508296858045376965714a543121764320,
    color 0x5784a4371768058596679a9a823230569a8a53243601214214570]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3074] treecertify2192_3074 (by decide +kernel)

private def treecertify2192_3076 (α : Type) (reject color : Nat → α)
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
    color 0x925886974636a0648107a571a593458714a39278a710232132460,
    color 0x3847053796026894a874536a29a839a875062a586514121021430,
    color 0x28434395a67a2803a648076565124463837615949810127571320,
    color 0x079495784348a2392768a2405966057a932816575613158021340,
    color 0x2749a6192587a324684356148595460973618754a50312a081320,
    color 0xa7053983a64867594568a089462925a6452347192710123143580,
    color 0x849a0133a53974745807566729a5470381936754a526121061320,
    color 0x6570815a2440962729767845354a8976a40469328213132031650,
    color 0xa1640389455918586a056787a9265709823897a47932124024310,
    color 0x317807990285a729a46529a8263958670753a1485644131031420,
    color 0x0172468929381a74a857604a296a03498839a5749635121075320,
    color 0x273075839591a0265a34a698482656a8395563478910421417320,
    color 0x89605134387465a963585760a783462781287934a720121421350,
    color 0x872301998a09387247a8a665924a6359813645a95624151041320,
    color 0x671039886559206a543a57925a4a298614a367192810423413650,
    color 0x573689185a4509368a075642a78247358a7683249a10126427310,
    color 0x438a54055986247a68671083a97976a5321576380610241231540,
    color 0x4950185362843a79a4076518459a94058361a8745a23126071320,
    color 0x4855a67356791a04279403969683262785a73854a410214213790,
    color 0xa673a8491524901a594676057964563288659274051021a278310,
    color 0x268067a5674735985484507391a38916aa5892619a10232132640,
    color 0x134563948668a3a59464072758407a538837a1257a92121021360,
    color 0x2431985790382aa9730476629a43095481a864757456121061320,
    color 0x71068837285a36379404a96587495a087a3159785642121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3076] treecertify2192_3076 (by decide +kernel)

private def treecertify2192_3080 (α : Type) (reject color : Nat → α)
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
    color 0x0a247168467254589245a0698367059488a175369513231036720,
    color 0x0472964a963829a79a5887062756785402a5a8425613131021430,
    color 0x98704231a4384915a398576065a759648263a9744a01212672310,
    color 0x845703667826849aa46705a357a18405635a14789312123051420,
    color 0x8279348a5160a359329787564463178a91a749269701452021350,
    color 0x920508367878162445549046a370495688a64793a613121953720,
    color 0x198a986615543947535017356203748697469a28a802321721450,
    color 0x0a72965974649835834a154047a7830615a528795631262012340,
    color 0x84a049178901a667359a671852367a890a9763285632124024310,
    color 0x906274a6809134a539658745673a0958118256a95a31242812340,
    color 0x418789a5039264895aa40764520693a7875391825632161021340,
    color 0x624a379946405817798686093560598a247874a25712151023460,
    color 0x2874019756036a89a97368549a7578260182365a5634121021340,
    color 0x734138296a2a98038547a746558a97436a9175646002191541320,
    color 0x68905a3a8520749331764846537486a90983671a1452121026350,
    color 0x7492a533686a92a374580718484a1539698356146002127175320,
    color 0x6a53a7860759145184946879a48a05267293456a8412323023510,
    color 0x03974a5764780383a9948246575839a20283a5975612151021340,
    color 0xa573018964057368649a759485a26847950467284812321021630,
    color 0x34987036a8746a29a54957602a524513818925349601216518370,
    color 0x7574081a69051a28266a948a63647598024965379813232037510,
    color 0xa752896369385a945718045466a7341898321a7647012a2012350,
    color 0x2571387a1a6953783a489097839a85467a3942756504212042310,
    color 0x20593386106a75a34887a46487836a95097a52365641212012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3080] treecertify2192_3080 (by decide +kernel)

private def treecertify2192_3104 (α : Type) (reject color : Nat → α)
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
    color 0x458aa06946327492781025a8606375849387459a6711231035420,
    color 0x7343a42956a4690887098226753508647a39a7566512151031420,
    color 0x3909736a856a0783451a04746a507496556284178521231412930,
    color 0x4850a46a973209787802565649870516a26583a76713142125340,
    color 0x62983a434a503716458aa56891709846574912868901232572430,
    color 0xa95483227886a9030475395677064925845879166712131054230,
    color 0x328603457aa40967085645a93a906184798612547411232982130,
    color 0x39678354576074232a0a4559468a7608149429a68511232019730,
    color 0x48660a9a6275235420787315a1a73546998371643502138481620,
    color 0x3279046704658a85597178513468a59706534278a911232032610,
    color 0x9375987670483546160a6358904279658a6854175a21231012430,
    color 0x7482543836306a19590a68647a29650478339854a912171074520,
    color 0x07a37a66944860935480529381a4085672541879a912132521430,
    color 0x06a41a0a6756798135893079a2547936a79846259812418524610,
    color 0x7a542873960128a5960728a966043a978896453a5613421014320,
    share 0x0b567a9356830995ab81824b749637580138a4695621421014320 (packedPaletteRows 2 0x2f400f900),
    color 0x679014862760549a506aa573880395147348a7924a12312523960,
    color 0x09a687458534294526706879a3450a7695397468a912131031420,
    color 0x62780a441695413279082754978a6518049386a43812353056120,
    color 0x437841996572580aa529a66527486732518a63975603141021340,
    color 0x458063187620139a78a5766459a8537603594a826912492024310,
    color 0x985273468a63a276175942a983840579aa3598165601421014320,
    color 0x17872829328a57932690695a44736a958a493165560a141041320,
    color 0x40a29268179a8573a87669752853670a998a74315631421014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3104] treecertify2192_3104 (by decide +kernel)

private def treecertify2192_3136 (α : Type) (reject color : Nat → α)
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
    color 0xa793546846a9859a6173483273680527929a71580110241236540,
    color 0x94240a938a86477268a9706853907264a98a78265613131021430,
    color 0x6178420483298a59a70756a269570946885961749033121461320,
    color 0x374525a2a889479a380271645a790361861879a55910462162340,
    color 0x2179385853382796a77a582a94a396085a7941586504121041320,
    color 0x285435a976796464037869a85472081593897425a510123123460,
    color 0x7396317823a559a80567a2659459073681a859646824121041320,
    color 0x43703a56547683a8792869891455a9170645674a9612132021730,
    color 0x2a4305684985751a96704981a0724a938687a9245613125024310,
    color 0x647301585697982407a8a968484a2907612947a57523131061230,
    color 0x5a4278972614438906857a24896403a17175a6346930125157320,
    color 0x4062968724851a3a479a03528a7a3549687573466810121359420,
    color 0x63012a98472a397834580694275583467a3156844a07121651320,
    color 0x2539876a983a1467a385275467460395a4937a560610192452310,
    color 0x837206497578a265a970a25890943657a418a5695613421014320,
    color 0x865902aa692367750578724894973508613874595631421014320,
    color 0x7a104956392443816a819876a264758908964a735a10273236410,
    color 0x2397675a682998430a544a985a480375985749a65613121041320,
    color 0x4a8837035775462485039a579619a12486564a286510213213470,
    color 0x2a61397579852639a805674285a30a9489518a346a74121041320,
    color 0x604a32837a49789841795a5465630917825a79318710262162340,
    color 0x3a4592075885a4649471439860a719358258967a6810232132540,
    color 0x24916978872a57a8057662859a690534818639547534121041320,
    color 0x6048649a9153157a8a70a751670396a8528453795632124024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3136] treecertify2192_3136 (by decide +kernel)

private def treecertify2192_3328 (α : Type) (reject color : Nat → α)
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
    color 0x543724568605a1388a79639a77a86439094781a60610252132450,
    color 0x07a869a242398685676205298573759804a397a85614131031420,
    color 0xa186924a437589395a567095a4243567867935a47802121061320,
    color 0x36975824013a7678a4a4296545a937810247395149105621a2360,
    color 0x316a896320a568784379879a4498753a6a4391785602121041320,
    color 0x21954a974783626a57807829a0a473986693a1548430121651320,
    color 0xa983463a06524613058727a6838409a7679865345412121079320,
    color 0x27339457072589a8658a0665914901a8375986a25614142021340,
    color 0x0227aa368635671847908596739507a2893875265614154024310,
    color 0x617a66409587854775023984a0475836a53a41689822131031620,
    color 0x385638a647121469578028a597904538697163844a02121975320,
    color 0xa03628a59528473759798a297a656479083475364810141631520,
    color 0x8a7307932a391445a758606954749a53713758649002121458320,
    color 0x8a5347932079165437086598a9350846767189341642121058320,
    color 0x0671397a2a8403793659856a734a76580a3159675642121041320,
    color 0x0a7437a468791269587029465835094761a68534943212108a320,
    color 0x46a345493502a7980857297647039a84685671949812121076320,
    color 0x438956567024673aa91879a8383675a20218a6930510241231640,
    color 0x5084a3672513848a95679a9742679865023a5798a610241217540,
    color 0x78935184a4539663a804679a24162a0982796a854651217072310,
    color 0xa38279765369187638649a5644795301889243710510252142360,
    color 0xa246a8599076232701487569a3840759647835195613251014320,
    color 0x95a178a36932a685479827465785a643039148756502121041320,
    color 0x97815a2037496582870aa325608a645793749a855641231031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 3328] treecertify2192_3328 (by decide +kernel)

private def treecertify2192_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x521a97865460942965a084383a156730584934789654a1212037610, (packedPaletteRows 6 0xa840540279801c809e220f108)) [(0x3514526984602749a85067a79a15673058498473a95a81212036410, (packedPaletteRows 4 0x3c101e020a2405102)), (0x35648a09246a25421870a189576367385049841a596791231036420, (packedPaletteRows 6 0xf004b4205a0854482a2115104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4288 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4288] treecertify2192_4288 (by decide +kernel)

private def treecertify2192_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x02378496a84594a2696a88750325a74a10537676389651129031420, (packedPaletteRows 3 0x15201e500b240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4354 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4354] treecertify2192_4354 (by decide +kernel)

private def treecertify2192_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x426383098a6529047a73805766912807439895876a47a1125451320, (packedPaletteRows 5 0x98204c0415200e5007202)) [(0xa823631474998702357a860752495a9654381538964400121561320, (packedPaletteRows 5 0x15a00ac01452022810f280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4356 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4356] treecertify2192_4356 (by decide +kernel)

private def treecertify2192_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7243985a8a60635979a16670a564a09358414387215511282042360, (packedPaletteRows 4 0x7c103e010e5009202)) [(0x32498a95783563a09a97805785648016a73447a6219611212042350, (packedPaletteRows 3 0x1e009e5009202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4360 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4360] treecertify2192_4360 (by decide +kernel)

private def treecertify2192_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x412a534695380649a387a8769a757a3582692798135560121021340, (packedPaletteRows 4 0x4c102602265015202)) [(0x21467398782406a2538a629a95789a356748857913a560151041320, (packedPaletteRows 4 0x2c10160212480d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4368 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4368] treecertify2192_4368 (by decide +kernel)

private def treecertify2192_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2143539aa87472809a306859672a80a456976859134597121061320, (packedPaletteRows 3 0x1ca012480d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4384 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4384] treecertify2192_4384 (by decide +kernel)

private def treecertify2192_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4128739a9460a435a670568687493680a5977935164a52121081320, (packedPaletteRows 4 0x4c102601265011202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4416 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4416] treecertify2192_4416 (by decide +kernel)

private def treecertify2192_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0843a83779a29564867a942079516a3a7150892653a561152021340 (packedPaletteRows 2 0x228211408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4610 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4610] treecertify2192_4610 (by decide +kernel)

private def treecertify2192_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8343a0186a92653957679402a87907298a36495638a561124024310 (packedPaletteRows 1 0x11820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4672 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4672]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4672] treecertify2192_4672 (by decide +kernel)

private def treecertify2192_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x032774566a8951756194780854a6938042a669a42351a2131034270 (packedPaletteRows 1 0x7408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4736 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4736] treecertify2192_4736 (by decide +kernel)

private def treecertify2192_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x21397a4679a7623389460857529454839067a653184800121451320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4864 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 4864] treecertify2192_4864 (by decide +kernel)

private def treecertify2192_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x036428953484782a69a677530a926151a0794857436861213015420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5122 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5122] treecertify2192_5122 (by decide +kernel)

private def treecertify2192_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0738a381436852a499a6729066459795803772a9638561152021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5124 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5124] treecertify2192_5124 (by decide +kernel)

private def treecertify2192_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x53a9062474691a7836a8386704563709845a2873a54401212512360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5128 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5128] treecertify2192_5128 (by decide +kernel)

private def treecertify2192_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0378126a98239547a8579084a95267a35049a413867562161041320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5136 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5136] treecertify2192_5136 (by decide +kernel)

private def treecertify2192_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0374897135a98a3565a6407429612a634098a789425561125024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5152] treecertify2192_5152 (by decide +kernel)

private def treecertify2192_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x829a1397478042954a806572684aa94036786713a84753121061320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5184 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5184] treecertify2192_5184 (by decide +kernel)

private def treecertify2192_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a74057268930145689a0466148a206a57484728653981213532710 (packedPaletteRows 1 0x7820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5248 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5248] treecertify2192_5248 (by decide +kernel)

private def treecertify2192_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x06892434a25a698739657806a274475093869835a74a41121051320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5376 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 5376] treecertify2192_5376 (by decide +kernel)

private def treecertify2192_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27435a963577615049483634889a730548697a682a9a81212012530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6146] treecertify2192_6146 (by decide +kernel)

private def treecertify2192_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x26a893158a3408729345807655294a4053981539a64697121071320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6148] treecertify2192_6148 (by decide +kernel)

private def treecertify2192_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94a608275a480394747537856695397a618023186a9651212012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6152] treecertify2192_6152 (by decide +kernel)

private def treecertify2192_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x369aa8276a88056144541095794309735a68238567a751232092610 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6176] treecertify2192_6176 (by decide +kernel)

private def treecertify2192_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2783023a96596823916a8706549a705483a948a9571561421014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6208] treecertify2192_6208 (by decide +kernel)

private def treecertify2192_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2847103a9729a349675608559428836950a7153876404a121561320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6400] treecertify2192_6400 (by decide +kernel)

private def treecertify2192_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x17098339782651a753aa2606a45790a783642356497564192024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 6656] treecertify2192_6656 (by decide +kernel)

private def treecertify2192_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x86134993470a32548575806647a8096584373517894a72121061320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 2192, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2192, 7168] treecertify2192_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192 : Classical.choose (branch_form_goal 0 4 [524, 560, 2192]) := by
  apply from_cover_form_goal 0 3 [524, 560, 2192] [2306, 2308, 2312, 2336, 2368, 2562, 2624, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6208, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 2192] [2306, 2308, 2312, 2336, 2368, 2562, 2624, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6208, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2306])).mp certify2192_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2308])).mp certify2192_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2312])).mp certify2192_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2336])).mp certify2192_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2368])).mp certify2192_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2562])).mp certify2192_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2624])).mp certify2192_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 2816])).mp certify2192_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3074])).mp certify2192_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3076])).mp certify2192_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3080])).mp certify2192_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3104])).mp certify2192_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3136])).mp certify2192_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 3328])).mp certify2192_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4288])).mp certify2192_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4354])).mp certify2192_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4356])).mp certify2192_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4360])).mp certify2192_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4368])).mp certify2192_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4384])).mp certify2192_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4416])).mp certify2192_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4610])).mp certify2192_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4672])).mp certify2192_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4736])).mp certify2192_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 4864])).mp certify2192_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5122])).mp certify2192_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5124])).mp certify2192_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5128])).mp certify2192_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5136])).mp certify2192_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5152])).mp certify2192_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5184])).mp certify2192_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5248])).mp certify2192_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 5376])).mp certify2192_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6146])).mp certify2192_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6148])).mp certify2192_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6152])).mp certify2192_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6176])).mp certify2192_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6208])).mp certify2192_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6400])).mp certify2192_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 6656])).mp certify2192_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2192, 7168])).mp certify2192_7168 ht

private def tree2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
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
    color 0x4a6882a6239175173959437098726519a68375467a01024548120,
    color 0x6a745a3889750645890893727a110689a74376459421213013620,
    color 0x2584735417a692a96783a595824367a8054475366a01021318720,
    color 0x6a8415347068a94907938249815987061a4376455a21213073620,
    color 0x25a315766872786543819a69a248456a930374569a01021481520,
    color 0x6a843490687547a9087391748a229058a64376455a12123923610,
    color 0x35697427401584a9a683299827a1a943870476357001216386420,
    color 0x647858931326a727498953209436871698437546a601215045720,
    color 0x5a9783620815a979482783a6a4764927350376454612018352910,
    color 0x94782536162508685943978476959617a4837546a701213043520,
    color 0x8549a5169601273708a143297a864582a97376457a12023435610,
    color 0x85637596a41894582369a71a479497015a837564a701213043520,
    color 0xa4676a0895175683270a938314a7a593648375469412012382510],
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
    color 0x96a952a92a60873785437085842797641a9574360810123534120,
    color 0x2592457a3a098679530486256546491a78163a79a713012412350,
    color 0x786a394694670548950783a5381047a65125a9865621312012430,
    color 0x7368592a41a95854965a308a932024768a2489612813021713450,
    color 0x08472356a58715a6674a80a863170a285948a5615631234014230,
    color 0x4874572174535398a936403689a0a687567a31989a12021526740,
    color 0x869167409583a7830947a625761798a623429a785613214042310,
    color 0x79566a84074a9224933520788317548317957436a810216316420,
    color 0x8a5447a569270326910a671856439817575368a29810342125340,
    color 0x2a86357143870a9743318268a757549861258a675601452021430,
    color 0x869a2695026a78544910357a2893574685438617a810321413620,
    color 0x79643857829aa5984a3796876512065781926a755601314014230,
    color 0x25365772a0536749098a46a69148769a195768124a10432128530],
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
    color 0x08475836245a379645356890798a9804671346976712123021450,
    color 0x7801687a30928492a621679aa579a15801a279685643436021430,
    color 0x0848687534a769a72990a22757a9540869156a875613231031420,
    color 0xa846743508593a98637081596208794a5364752a9512123027410,
    color 0x38051967a61562972573a0a977026495897358265641413023410,
    color 0x3a478706593a9a4569805789470629831573682a2512125061340,
    color 0x0185627916a49a8168a015a983248a06947586325623435032410,
    color 0x6594847a2758a34897390861a3975819034376450312026156720,
    color 0x4923a37837910685a761892578a154897185264a5602436012430,
    color 0x6a28941783594a18a79657751357960424732a685602138032410,
    color 0x5a317482659143798602179784738a05923685a40812036462510,
    color 0x9a8678398451471a1359676793974a26024a73685602128023410,
    color 0x6974840517a384952673a9318a752943053a29644812016362510],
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
    color 0x796a4536a19842396203752a796564790a8475368312013517420,
    color 0x3847683920a537a46905a997568a046577596a415612132021430,
    color 0x2907483a53968764a3a4925643a59108686235a17910152821340,
    color 0x350a9a56697a386587417829425867049a1678524710231912630,
    color 0x180a98137915659875a049876a056483923759a45632412024310,
    color 0x543947215a8368759a608964703475698a7856937612012324510,
    color 0x8a7568603189148a40259751a09a73458329457a5621372042310,
    color 0x360956249a487147617582237a684a6709157436a910235135420,
    color 0x7285934831890a486a175667395962758a5162495602431012430,
    color 0x8a644a9672580395a1298165409371a86362789a5810342126340,
    color 0x4703a6893516846469572a759942a705858947a28710231512430,
    color 0x4a269a58815268a9307682739139a647879368a55601725013420,
    color 0x406757278613a9383a647695a5829407182a53979a10423125860],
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
    color 0x6957435aa0934836280a6774a8507839651a89258512142621340,
    color 0x792584a5408762a9086a916574aa06985129a8535631341013240,
    color 0x5748364a205361698a70949380867594397365a2a412152027610,
    color 0x0293a3476179254790287856a856a9017378154a5612453013420,
    color 0x09426752a1892772a940a87521590a7368946a515631354014320,
    color 0x586a4a4063983528706a9a34707839561a3568297612142021540,
    color 0x039178258963684250a7a8671734a609887253a6561a412024310,
    color 0x49817394657a28a9573410348792605a48962a380812061561270,
    color 0x3849956a2157086a74a5261872a467938a7168395602315014320,
    color 0x56099a1783091636a8734248a20a4875949327567612513824510,
    color 0x39278a97682503a6654175a894389675a19483a75601421014320,
    color 0x194834266a75862579a8a89527150839667a53145603214014320,
    color 0x5746a3251a389736017964387a78560348375a420812082426510],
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
    color 0x309364238547289a76a892a957141758930576345710216416320,
    color 0x38256a87097397a8107a95a2938902a58782a9465641431012430,
    color 0x6058317581797a2929518a5644890a63794a7236a710342645310,
    color 0x84239365760a659a0879a47580956837a318a4565612721014320,
    color 0x4576a9562a9154063148682a43290856781a75699a10321823540,
    color 0x7093576483247a5280618957a36a547894a25697a310132625410,
    color 0x0387391a02659a491857a26957345a980915863a5628421014320,
    color 0x3a7a2916891345685829749a76267958a30473560610214547320,
    color 0x19633524275a4978746089a15949761a587a52635608a13013240,
    color 0x9702687aa563398742a891654843917a02a481975710362142360,
    color 0x6872a7832a959156a54142986354097a81a753895603421014320,
    color 0x780829455728563694714829695376a406719548a410321613520,
    color 0x80934753a62971482059a45786794318a36a48217a10562124350],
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
    color 0x569a370a63547948230769a69374876513a4a2858712012512490,
    color 0x59133778a3648725297a506a879486531a3619284601062521370,
    color 0x5960370a85748745435169983709a5268127896aa821421621740,
    color 0x458a37975814a279536a192462697508473695286801013423710,
    color 0x689837705314a3a470521894a034a685952a47984921512026310,
    color 0x26493751741a765943689428a78a15290a3685978701023523140,
    color 0x764758a0938a73934761249863084529a1254a78a901521324560,
    color 0x64a337078394741658a4619642a239856a0567298a12521015340,
    color 0x2413378963747694a286506359a7a618457a68299a01512025730,
    color 0x6504379078a4a7381986535964897625084291577521321021430,
    color 0x2568471864039a345a628591a36a95784a2465987901312025310,
    color 0x4698371093a436845062a961703a45679572438a7621512025310,
    color 0x2176377496598a683041a791882435a7996a38574a01526023510],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x52a36285397068a71a90984714a972647a938537546861021415320 (packedPaletteRows 1 0xb808),
    share 0x38a768239417506975a0a92486548a03a98729a7536561412012340 (packedPaletteRows 1 0x7820),
    share 0x3665a7a89a1983629749208575648459306a483a726071012425310 (packedPaletteRows 1 0x7820),
    share 0x02878974a416928a416905a2a95758a430971674a58653321013420 (packedPaletteRows 0 0x0),
    share 0x377a45a69489a174695034689a5221398057628375a061026523140 (packedPaletteRows 2 0xf1007808),
    share 0x31a06968779a31a35807945524784893a07679a5861652421014320 (packedPaletteRows 1 0x7802),
    share 0x2667547517493832498a6503981a054368974a95823a71012326410 (packedPaletteRows 1 0x5810),
    share 0x023735a4735a998a7819046a64982976803a5a89327651421021340 (packedPaletteRows 0 0x0),
    share 0x86472674a230819a9543a981552a9794768a1037546081023136420 (packedPaletteRows 0 0x0),
    share 0x47a89783913586469a3318720956a724597a24175a9560251012430 (packedPaletteRows 0 0x0),
    share 0xa87522356693a189a63469a704653408a7518273945051082142360 (packedPaletteRows 0 0x0),
    share 0x7164a975aa264783489316589253259840a7184769a560321021430 (packedPaletteRows 0 0x0),
    share 0xa5796273a487935458421603a9865207816969852a7061034142530 (packedPaletteRows 0 0x0),
    share 0x34498291625a885a60762495a716765034986297435a81312057310 (packedPaletteRows 0 0x0),
    share 0x76a63475492a3892792086148a5723895017375918a051046126340 (packedPaletteRows 0 0x0),
    share 0x3914178134506a78680625a753a80a58294768a2573562416032410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2816 : Classical.choose (branch_form_goal 0 4 [524, 560, 2816]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 2816] tree2816 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1044, 2192, 2816])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1044])).mp certify1044 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2192])).mp certify2192 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2816])).mp certify2816 ht
