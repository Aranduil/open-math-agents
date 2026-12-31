import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1042_1060 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 9,
    reject 17,
    reject 25,
    reject 25,
    shareMany (0x24597632434760135ab8a77b2818b57b984a9b865606132012430, (packedPaletteRows 14 0xb00532809920548082280d11068842b20218102a4075011a422d1812842)) [(0x2a537b432436801849a6a79876781538627196a55604219012430, (packedPaletteRows 22 0x2f2005808ba803d022e6001140b8905c442e2117104b8814c24159016c40b6045aa02d480ea0244815a302d0916842)), (0x2a547036b347a9143868a465877819bb75a196a55603212012340, (packedPaletteRows 16 0x2c8016202688154089920045026181708498284c112d900ac08b5803a808d2056848))] [exclude, reject 25, exclude, exclude, reject 25, color 0x395780848ba6192ba75b754a47952b984295667104323023810, color 0x214674ba38947685b36086a89a7b9574a5b9156018252012430, exclude, exclude, exclude, exclude, reject 25, reject 25, reject 25, reject 25, color 0x8374902632687398a45a8a7356154779a646595104212012830, exclude, reject 25, reject 25, exclude, reject 25, exclude, exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, exclude, exclude, exclude, reject 25, reject 25, reject 25, reject 25, exclude, reject 25, exclude, exclude, exclude, exclude, exclude, reject 25],
    shareMany (0x2a30916088a5178b39b546b970376a59076a54655811232726130, (packedPaletteRows 12 0x2c102480ae241109088421b20118108a8044905a44111208884)) [(0x034526789236ba943789b1a08b76b28b849074659b1a231012430, (packedPaletteRows 19 0x2e800e810b280592034501a240d110688254300a10950487680232015810eb007490524415120a884)), (0x0b725923434985a78b89a18750638b97a0249465ab15231012430, (packedPaletteRows 17 0xd8086a044cc01a211310238603c2116090cd0046403b0219240c9102484324119120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x9b6a820736294396a75834a7813a4779864655a014212012930, exclude, color 0x4176920b3324a65a9814b967a95ba56b719b756033272012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43921ab73574a39a69705862b96787062156469014235125430, color 0x3a7420b9230984ba758ba96981671978a04b856614212012430, color 0x27308789649a8357a11b6705349665417a465a6018252124830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b3977462a27829a546ab05836495388a57385975602141013240, (packedPaletteRows 17 0x17c001c1055202e880940899401c809e2401110788454240a0848d00b5405a80ad2416890)) [(0x2a9670374384971852ba9418a91456a9a5785a265606353013240, (packedPaletteRows 20 0x2e0016800b040d280b89004441e180905078243c10ada010c8096045ac01d500ea02b4885a422d2056890)), (0xa3b792465b2a36413913b058674127b897297ba55605146012340, (packedPaletteRows 16 0xad0056082b0215808298004440a205709088423410a19010c0825404280a1220a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 26, exclude, exclude, exclude, exclude, exclude, color 0x1377846a8342421955270a59896587a7a953665209143013240, exclude, exclude, exclude, color 0x1a93b74a7369561b4105647562b460582a43b4892312102a370, exclude, color 0x78ba389293a82ab62501469a4673267a496b85610173b014230, exclude, exclude, exclude, exclude, exclude, color 0x4a190627937b54aab7835b0917b6096765ba95632514a013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    reject 25,
    shareMany (0x4327a137886b9086432650b67258ba760a8a749bb914132021430, (packedPaletteRows 16 0x5c044d100e810330099200c4226181305058244c1115880aa4055012a482d2206908)) [(0x023b449187899845736751a0b2357baa608821ab5619532021430, (packedPaletteRows 15 0x5e801e50091203884244112204f09098284c12260846d0045014a44252112902)), (0x4b2791378685509643265056923b59780a7974aba814132021430, (packedPaletteRows 13 0x175006a401d0206600f28018842c11160851014368053022d2114902))] [exclude, exclude, exclude, exclude, color 0x71aa45b34578723b34058643241a279368ba19b018215025740, exclude, exclude, color 0x238919847450a3b6a57685253a79ba80a984707017132521430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x215304b784649a5127896539765856076398bab013242836140, exclude, color 0x731238454769b4396a80957ab92813a4ba87164028217012390, color 0x42831038346075469ba462a78a56738ba095256717152021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    shareMany (0x07593149a48b2b68b253865a6a3b48b0359a75395611242023140, (packedPaletteRows 13 0x13a000c083d4012900f4406a040cc026500310246802b021d404e902)) [(0x09473198b4752596b25387606534b8b0375a71385611242023140, (packedPaletteRows 15 0x5600a6900d408a9015440a21095042a680530229601292094884a42252092902))] [exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, reject 25, reject 25, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0748253736aa8942a99708649a65870a635a756115243023140, reject 25, reject 25, color 0x182a35486a94971439a86980627a94812763a56006525123401, color 0x4721538993a48a9630a4687a4b2a75986821756011973023140, exclude, color 0x217a043969367a85806759351a798a03356a956414212023410, exclude, exclude, reject 25, reject 25, reject 25, reject 25, exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, reject 25],
    shareMany (0x0655b3844317243a79a95176808a795720a8998bb814231021430, (packedPaletteRows 14 0x1b800d4806a203502165005240590154480e21050485640530219500ca40)) [(0x4a3927b43a16096b34265106755b9a7670528b5a8514231021430, (packedPaletteRows 11 0x3d4016810f30099404c809e2410c8086201b02215010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x283197a941830a5476b87a968a86397a6147b56014232021430, exclude, color 0x39572841435407a3bb9579828ab58a9725a8956014231021430, exclude, color 0x7293665957b85716285043bb31741a386749284014812023650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x16853b4aab540729534569a37879a8b28643687484031210215a0 (packedPaletteRows 19 0xe202ea00d4806a045cc016405712098885c40aa181309008284c052d9004c4096045aa01d480ca02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 26, exclude, exclude, color 0xa394709217352096ba50746b264a06487456396135121a57320, exclude, color 0xb98a3a95236302887605746716b96a4826b57a9102135715230, color 0x3026439452a8b538ba95860a89166712b926471104135a29430, exclude, exclude, color 0x2a1445658b76b89a730b761796ba93588139765301252012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    reject 25,
    shareSome 0x71a6487395ba2081544ab016382a7024897b976a5616525023410 (packedPaletteRows 14 0x1f10078089a400d0222600d280b9014444222053090282154050d9008a02) [exclude, color 0x046ab7363b925045186577ba49375ab089ba69a121346013240, color 0x4b3105668386a497a09b12598b972508894a756214253032410, reject 25, reject 25, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x798825a59a30751623074ba392057468ab78916312191028530, exclude, color 0x32798477ba45b06460518a8169029847945b756115323023410, exclude, exclude, exclude, reject 25, exclude, reject 25, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2847339a59b44a531b80a47b975b1b17895a81576503292012340, (packedPaletteRows 10 0xb10114408a041c4092090101466402302195006a02)) [(0x2768935b549241531b7b19879784a082b95a378b6503241012340, (packedPaletteRows 13 0x5808ac013d2012880730089205480aa204101446403302295006a02))] [exclude, exclude, reject 25, reject 25, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x58389b44775634a61675967921023648b195839201235012470, exclude, reject 25, reject 25, reject 25, reject 25, exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, reject 25],
    shareMany (0x218a67493a5603a45884ab90474578690b71873b5613252012340, (packedPaletteRows 15 0x16400b10178106a800d020e500d120688834411a205709098424c112d9016c08)) [(0x0a78248a32699156347a6487a0194576507a9b985631252012340, (packedPaletteRows 12 0x3a404d102a8111280b8811c212e084d014b6805b202d8812c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x81703283a950652294a47697149a9267105a765465313013240, exclude, color 0x05743394b918a65b69420ab8a27478520918765231656012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238b074849737a529a314ab065928a09537837b95611524014320, (packedPaletteRows 7 0x17001a810d108a8423412219016c08)) [(0x26184873a9560952b599704a7346130a7851a5275642319013240, (packedPaletteRows 10 0x2f04154806a2044a0224049120384243402d9016c08))] [reject 25, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4187b29a504838a5a2087b579a90ab5173a2b563139b2012340, reject 26, exclude, exclude, color 0x19a0265a802697248374a4a19827831098ba756345616013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0455867036620a349a528457a981513978074ba9b712164921360 (packedPaletteRows 10 0xe901540889802c80a2241110268245b402d8816c08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 26, exclude, color 0x355984724a753b2390a61874197a650316a78ab011242326540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x25303789676845024567495aa6b53108a969a627b712134941230 (packedPaletteRows 10 0x22901540889405442221203084780a1b20218816c08) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 26, exclude, color 0x287a72601b9231659405aba69559b47635b7660433121514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x3a75038154782694a3a25497606719880617a6459814232021530,
    color 0x8a364375a7981437059185296879426a3972896a6505141012340,
    reject 25,
    reject 25,
    color 0x6947328a73a9502618584067985740a62952589aa614323043170,
    color 0x8465a15317a93725729397462a748930842562894806181061570,
    color 0x6a5239745708461374820567873a9a6045843862951213102a470,
    color 0x692753934aa178251897a48046a798567495298334021510162a0,
    color 0x9154a8a389067a347a61095837625480296895716525231012430,
    reject 25]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1060 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1060]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1060] treecertify1042_1060 (by decide +kernel)

private def treecertify1042_1092 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 61,
    shareMany (0x39b02a04864921587456792a7a15614756859864b820313713420, (packedPaletteRows 13 0x79003c404520268115300a88254408a090cc80a60432a0012202842)) [(0x276943868b9319502b150746658470326984a893a754121018350, (packedPaletteRows 17 0x5c002c0416009e900b090b8125b202d5014a02a4815a302d121688494284a12290846824)), (0x36b200a4985a129874579b2ab7164517468a489b8620313713520, (packedPaletteRows 12 0x3c801e201a900111058824c21060850c80a4845241090912814))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a4308526b99b37805647b967443b768574966a230121715320, exclude, color 0x3a920b5685b187457062b924a6517468b764586a20313713520, exclude, color 0x3b74a598a12983619574a78ab52496588a24606020131514230, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3429ab8a4a578016546b93896774829169a293785603515012340, (packedPaletteRows 21 0x78807c045d40128417300290104502e2217108b8825c40aa181509026405b08294814a0284903a40850902842)) [(0x13a670273284ab48a79b548b53a3865456775b865601212012430, (packedPaletteRows 24 0x9c100e020700474803a1004502624170c0b8244c0925a012c80a6104b02256012a8045202a80a5281290894814a30250908842)), (0x26943075aa476b894375ab965a81b9638961b5375601212012340, (packedPaletteRows 17 0x59002c4045022e4801140b86054212e0a0702446404b081d6010a40b5013a42211810842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x16a27037b7839486a49b88a6b92847a2b7ba956301216012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x874631b83565904ab3456732a6574768924a8b9102123021450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2851807a4a93740a357b86498bba95796ba319b85631252012340, (packedPaletteRows 18 0xb2005880bc043d082281072020888044112180d090682824121da00e91074814a30111200850)) [(0x074954823236b8910435662a7b1a897b7a9a72565613146012340, (packedPaletteRows 24 0xc083d08265011240990124422e20910c028424414220856d00460442c015500aa40750142442d211090294605a14290912842)), (0x7659240382485083b6b7a8a9b419425a69031659563121b012340, (packedPaletteRows 20 0x7d003e401f100f8407c083e021f004d4206a0424c0122405084880a4b02115016940a4485214210910842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x924887b03656134b810b45274369697812758a0150632527130, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2680703831a5832a9459a5647967547469465591a0231421830, exclude, exclude, exclude, exclude, color 0x46578930329516818450647a628995688a97407230121415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67b25178034a75836ba5690417836a2a2b5164650910234124530, (packedPaletteRows 17 0x118083a403d081e811311018844c24260a13014868023200d810e92074843a41211210884)) [(0x015a882433a649607b37647b852489b7952866ba5613291012340, (packedPaletteRows 18 0x2f04018100c020d082a481114078824440a61809050b8122b2015840ac0825803a44291212884)), (0x0562583901938374574a19a678687a2a27681465b710234126530, (packedPaletteRows 20 0xc084540168411102a8424c140e0913014b6805b20118410c08b5804aa02d241691034845a41291212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a613b73875ab0446075a1591a8706b58ba445162323023610, exclude, color 0x0b68328549737ab69a46a47b087145130a79a65212316013240, exclude, color 0x725b0984346857a61780a5394632321684496b8110727324150, color 0x63783a19642365a28774938854179a486146550010252124630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073a2482537648602259ab96a76a71a9580947355614813013420, (packedPaletteRows 22 0x2f020f42089204c8092241711088601c242e0a13042b80a5b402d900ac2085805aa02d4056920b4825a40a5120e884)) [(0x052ba8743347596b2a38976290465190875259a76b13142015340, (packedPaletteRows 17 0x11900aa1044c02e501720288a04444222111102181213081d6014a8085013244191210884)), (0x6879a1047a4932b3772b6098ba465b398173b8a45810242129360, (packedPaletteRows 19 0x36801b100d810aa40450822811320218885c4106205508456402b0801600aa8055015a40951208884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8435282976a795965a571a046570618913a746a013242142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2476a38929384b8a7a56b75a19a76046578817495601313013420, (packedPaletteRows 23 0x17000b10058202c0425081a5017240690104412e181309098425c122e0855024b6402b082d8116a80a5014248212116884)) [(0xb93354279a72678a46a45239815b9046578194855601612012430, (packedPaletteRows 22 0x2f8017a00bc405e08230117804bc01552026841140839401c90022095090a8423c121e0846c8036101b021d5004902))] [exclude, exclude, color 0x3122489b95a67864a9430474a8596872b892556013651012340, exclude, exclude, exclude, exclude, color 0x2498b634a776a89a3468517293087269a15245630171a012430, exclude, exclude, exclude, color 0x9a482972361348b18356486472038547345a96b506121015320, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435a60748695821349a812058a13a975647784a6b910132725430, (packedPaletteRows 17 0x7480098054a01a121104898125b402d840ac08b5805a902d405694074905a442d2116902)) [(0x73683408a975b26132a970598414537564769758a810212425630, (packedPaletteRows 20 0xbc201d08068113280b9205c501220530c0b8285c122e0856d0066105b02016012a02b4905a442d2116902)), (0x4b8831097736079386a243289695a6bab7029b545615152021430, (packedPaletteRows 16 0x4e0026801e900d42019804480862115104784814109a0495014861043022d4054920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x41a3624926a657347895b9aa978156478741990010212572630, color 0x392695b0564a752945706b42a74b4a69b679108110323173520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b732028ba483689a7309454a9875647b7a4108110212452630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x493b580a17831965aa8730676259b3a795827ab35612424024310, (packedPaletteRows 18 0x2f40099009a10350222600f28088a04442222041050182404052d8412a4055010250012096902)) [(0x39467701846a29548a8b309ab28568a692b159a75613241021340, (packedPaletteRows 23 0x1e802f01078027a804d0826810524069013c481e220f108788204142e0901014b61023022d6016a40b5010250012096902))] [exclude, exclude, color 0x8a70325a9474589a7b341035973681a7ba47160120652132450, color 0x09445672b5928701827a9a3896594a7b3785416123131035420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3897106242b375a578056b85294a68b77659450410321631420, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a430867564879b73140363ba22b45a77982501120161234560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75380419710426637a56942675a6894089637ba213421058320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a240b51978869b794a0764498a7758a19127655612353023140, (packedPaletteRows 17 0x79006a10250226500114008824414220857024b6805308218116b00b4885a42212096902)) [(0x04718a43539496bba87859b072b68690a17237155612623023140, (packedPaletteRows 23 0x5e082aa0094204a0454c0264815140888854422a204709068423c1226084d024880a53082d8110b0085012248112208908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x278967356b44804603b975914bb097583a76985112523023610, exclude, color 0x7693307984b4a8a48b28a5795a460a137b26556112368023140, exclude, exclude, exclude, exclude, exclude, color 0x9663759848705a860825417ab3301697b25a6ab215312032680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x764893844a1523709b87610586a53780296479645615231021430, (packedPaletteRows 14 0x1f1017820ba1035020a4811202b89054420a0917024a6405b02295016a40)) [(0x0a53b6b4149a792032835b395a9a83b82a6904565614261021430, (packedPaletteRows 20 0x7c20354006901542079203c501a211110478600c2422108f05078243c10a2028ec8076102b021d5012a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3724568143980b35679b869298569a7852b6256014531021430, exclude, exclude, exclude, exclude, color 0xa530067871743a76986541932b96892b1a4659b210235152730, color 0x81a2ba3753760429489061b7b392047b6867856419231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26b9673519585a48b437a05647b7a46376884ab9a802121021350, (packedPaletteRows 15 0xe200b01058026a4025081e600f1023842041416090902496405b0819500ca02)) [(0x24b7669b17395843b935805746a47593678b93478a02121021350, (packedPaletteRows 18 0x710058082c013540128415408592034481a210d102586004142a0913024b6105b0221480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x21950a68ab3348919637546b168a4657a89b56b030212452310, exclude, color 0x8a2434b36891051493056476a5949258b95a65b203121618340, color 0xa9750b88136b27a52b5150746796533ba883963161232028150, exclude, color 0x746557b35a2094249391863683a7b75a3a61b09101272826540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2689543a14b7a73083a258095bb76036987796825615142021340, (packedPaletteRows 16 0x2c0825401a900d42019404c9012280f102a8600c212a0a15048a821232029840aa02)) [(0x2731058639586b347a629b704a4659a7136847320810152421350, (packedPaletteRows 12 0x2c083d081e8115120b88834302e120d042980a2b20255016a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3645076198320784972572b69456b89765a3556813142021340, exclude, exclude, color 0x325731b9574903a9b70a84264b80973192b6556416762021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87b62963435b31957143b296b798a052687a94785604151012430, (packedPaletteRows 16 0x8e0046802310158027a103480a62413104a88114240e0a07048a6405308095004a02)) [(0x1346b978a587035a478544b72ab56b7369a82a6b5602121021340, (packedPaletteRows 16 0x1c404d400e900742099804c5026211710498814410ae0492c8046044aa00d4812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x169a37878a52a92746a68938270493878574656401316013420, color 0x639491635283547a24a71b1a3747a69b5287b05100652726430, exclude, color 0x6b0198b893a2734652a34b9465b3a4913a918a8100262421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2187535693b850984466401ba69b10b4659b74968912323023510 (packedPaletteRows 17 0x58082c0125082a810f30079403c902e405510858605412160854c8086042aa029480aa02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x27569a8a387615461749a5a13730765898a6484012324023610, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa5375743b04587466904128436b096587286b86112321023540, color 0x28569935a7416846b54701a789607458897a5a7012323423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318904baa67524862930564779456b493a85ab898b10212625310, (packedPaletteRows 20 0x3e001e801f01078021a400d0226500912008883c421220550c0a8485c211a04970147640430821810ea02)) [(0xab2482356b79132315905647574b99375a8896a57606121018320, (packedPaletteRows 14 0x2b8009a00ac4056042b01174204980249012404510888810405098110a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x890752659148618b5064795286437b987a843a4320121615320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x875b42ba3728a0495948321046194680a56186815633952012340, (packedPaletteRows 12 0x7a803d08068117280b92054302a0a15048a8214c092da00ac08)) [(0x1957a264372860a85b4132804b4ab970956a18b15633a52012340, (packedPaletteRows 14 0x2f04038089a404d0812810f3006920341412090d042b8123b2011840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13892496826b0a9b5a8a0b367ab38670a4849a5b5631212012430, (packedPaletteRows 14 0x2f04038081c011d081e811128049013c421e090904268122340158416c08)) [(0x073b4795a428986358a6809a195378a2567217655621414014230, (packedPaletteRows 11 0x6011e900f420b98054a02e4053042b6801b202d8416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x168ba39a5258a218083465739a73025a9a62165449591013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb790641336a2674253940853134a556b7a19a45b8710272521630, (packedPaletteRows 16 0xbe005e082f02178087a0404c02a481320268903440aa181505098212405218410c08)) [(0x982010973657364a47b734526ab5845379a2b4a9b810162521960, (packedPaletteRows 9 0xd8088a801d2022840310818822c10898414c08))] [exclude, exclude, color 0x895766a05798b75aa08b23961a1a05962345646213132031570, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a382532b991a471b4a05746796b2573698ba5986060121715320 (packedPaletteRows 16 0x4c042601130045500aa4055020e501720208881c30161093050b82113200d8410c08) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x49a0b8167284132850647365496b35a8731a6ba150232825140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x37170538a942684b59ab421780b93406b8984b295621535012430 (packedPaletteRows 13 0x78807a403d082a500d240190134302a1215084682834121a0845014) [exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x1482b2987703455b7806948a598703959357665341212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3285094a486274985631b5a0a2576b069579a6215613841012340 (packedPaletteRows 12 0x3d001e201f0807802aa043c902e208f0c0b84254121e0857024) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x0a315a917625349b460875724a2b76357ab69b9340121621340, color 0x0357a43591260a639a56779645849750ab76956213421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa948807b36153646289b7a5273a195637a9297580410312527610 (packedPaletteRows 14 0x2b4015840bc0856009a840930049014444222111104b8485c14160497014) [exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x2463a37793b46ab414950b745a50763895b16ab012721521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa36827b294019377b5840b681986493086787b96564b212012340 (packedPaletteRows 13 0x15a00ac4056102b0415810ac0456012b00474803a100d02260493014) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6970053843a538219568aa49178276a2a78166459710234124530,
    color 0x29a8678342591450673a5854a991428a8923a2975603616012340,
    color 0x43897053648728a9332760a891645571a94954a7a610252124380,
    color 0x367942a5849213807a8169a5572392a7596914866504731012430,
    color 0x27493a6053469487154a089565812825761785960610323123740,
    color 0x874132a9253834aa847135799a567740658697855601262012430,
    color 0x27043095565a783738a486719647282146965849a910323124570,
    color 0x1854a62368793246a49863714528697458aa19783200521715960,
    color 0x470259243a8143765879a460781a9a089371976a5636212012340,
    color 0x872479429509a831a8570681a1635680795954a75634232012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1092 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1092]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1092] treecertify1042_1092 (by decide +kernel)

private def treecertify1042_1096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 29,
    reject 57,
    reject 57,
    shareMany (0x19748024324abb3687a9378b3a3567ba8946a7945601212012430, (packedPaletteRows 8 0xbc200e00a69001140b8215aa021404a908)) [(0x247653b28a3b7014968457b62518a98547b7ab485603132012430, (packedPaletteRows 19 0x1600aa9013404a94034808228150c0a8484c212e0a1302496404b08155002a4055014a502d2114842)), (0xa98b364a5356801497197883257b225796a42ab85603161012430, (packedPaletteRows 14 0x2b10158407c0415012e501724008a034421a2048d007610128091240e8c0))] [exclude, exclude, color 0x47335b4a691407b538b96a3869a7189b4727a56102526021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247803735230698a597689bb969826741875456411235012430, exclude, exclude, exclude, exclude, exclude, color 0x24714903278b63785b59487963a65b4769ba456011238012430, exclude, exclude, exclude, exclude, exclude, color 0x1374289a7b860453a9a575647654a59ba3b5886201217012340, exclude, color 0x1799438ba8b2807933a545bb526479582785456026161012430, color 0x24a7398a5879014ba45a5b83b78234769784665109325023410, exclude, exclude, exclude, exclude, color 0x15a427239809a84974a8457465739a58a896365301212012340, exclude, color 0x1975237942b304a65a89b736baa659748764956301212012430, exclude, color 0x0b18a2798464983a796802a237479a0892a4756311636012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3871b64a97a9420871465098baa5b52086792a1bb814323023140, (packedPaletteRows 18 0xf20078808a102d011a600f280688834421a204b08458224c1096028ca8065012244191212850)) [(0x08768324923a541a08b9775a699a5ab6970197865643232012430, (packedPaletteRows 21 0x114208a02249006405712048603c2412084ec80b5805aa0054816a02b4a05a442d2116902b4605a24050a16842))] [exclude, reject 57, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a324975b490856b7867093897092a7b287b456341515012430, reject 0, exclude, exclude, reject 58, exclude, exclude, exclude, exclude, color 0x69217486394550826465731898a9a24628437a5011523073490, exclude, exclude, exclude, color 0x8509464a6527308398790b4a27065478ba69517211323836520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x741a320639850174655096aa97074568687a996213132582430, color 0x76858463a730179a76420851b3085467546a2ba214132018630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    shareMany (0x327b142936584a87b896508a757ab946371147865601325013420, (packedPaletteRows 18 0x2f40078082a4034a02a481720248a024480222150c068484c212a0851024980a2b202d8404908)) [(0x21b7a3475b9a29b63476a0186783b642785a56915605231012430, (packedPaletteRows 18 0xb01075001a104c901e4041110b8485c21260a1504286405b08116010a8085014244112052890))] [exclude, exclude, exclude, exclude, reject 57, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 0, reject 0, reject 0, reject 57, exclude, exclude, reject 57, color 0x371270865a68a0b465a40951886745a786456b8123231421a30, color 0x174a379b563739526b5a05647b9419384a63b92206215014370, color 0x24359a68719a8673a8190648153756299723464102574025310, exclude, reject 57, reject 57, exclude, exclude, exclude, color 0x92341516794a3ba79b05647b893405688ab496b726121028370, reject 57, reject 57, reject 57, reject 57, exclude, exclude, exclude, reject 57, exclude, exclude, exclude, reject 57],
    reject 57,
    shareMany (0x30790164aba4245078a5b728566b75b987048759a513132821430, (packedPaletteRows 13 0x13a003c800cc0265003108b8605c240a084cd00961032c019240c902)) [(0x057abb391384248076847728561a546a9508974a9513132021430, (packedPaletteRows 16 0x6c105d402a501714068905c442e2117104b88114109e028cb00b520328099210c902)), (0x0ba14371848b8279626755b6a069a760548a894b9513232021730, (packedPaletteRows 13 0x7900ba8025202e841740419012430121215042a61022902d220e902))] [exclude, exclude, exclude, exclude, color 0x375a82179b445759a36483a869065847ba64117013212062530, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x340a19847a97b468252ba89a4656084792b7a86013132721530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a5120a7839529368b7659b07816013b5288379b5614249021340, (packedPaletteRows 14 0x1320178203a4055082a808320268423405296014940a4905242292094902)) [(0x4933810ba87b0725979a367a2a8b286a359a579b5614241021340, (packedPaletteRows 15 0x26402f008350039401c808620510c0082804111e0497014b6804290154040904)), (0x412a50a8735b6013a83799b7781293675bab73525619424024310, (packedPaletteRows 15 0x26402f004342069205480822201104686034141a0851024a6805248292114902))] [exclude, exclude, exclude, reject 57, reject 57, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 57, exclude, exclude, color 0x8a04b741b62930641679057a3290a8467468b69211237832410, exclude, reject 57, reject 57, exclude, exclude, exclude, color 0x56a42428a93604a879067875309768454698a79111232032410, reject 57, reject 57, reject 57, reject 57, exclude, exclude, exclude, reject 57, reject 57, exclude, exclude, reject 57],
    reject 57,
    shareMany (0x41b80374a395752b49a56b7a106252960ba755780613231a21430, (packedPaletteRows 12 0x4e004680130409804898044a026240f0c028124320218410c04)) [(0x7841a35093a720876526a68419a9b06198475465b513232921730, (packedPaletteRows 12 0x7e00454022840140449013444020288c8046105b012d5014a40)), (0x3198a6b4b86706284528775019a45204957ba4659713231521830, (packedPaletteRows 15 0x1e202e5001240890134481a220d10868825c302e1212c8096100301295014a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37428b715a4a1bb79550a799b8a214978b46589013235024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3594698b7092a3823470398a752870549646556116251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65889293b73a43072a2780564894a145637317497b01212615380, (packedPaletteRows 15 0x36201b040d8086c012d402e9015420894024902e1817090b8425409219012a80)) [(0x27a37984a836048358965b367a6571597a8415a65601212012430, (packedPaletteRows 18 0xb10178109a803d0826601528098a04c44262113102b84804142e0296c8096105aa02d480ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 58, exclude, color 0x96545762387325918b934a160a72b1584768778104323046b20, exclude, exclude, exclude, color 0x27499a5b493137657a5b06478ab76a9551b3965304212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4b0879807a1315a39683ba256b5236a5098392680612414524310 (packedPaletteRows 16 0xbe00262026a00f480ba024cc022501311078603c241e1085024a6405aa01d480ea02) [exclude, exclude, exclude, reject 57, reject 57, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 57, reject 57, color 0x490967aa31b1603872a90a869537809b628ba8b212414624310, color 0x4a03796378a806891592a15525789a306a23706112474524310, exclude, exclude, exclude, reject 57, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a893591714a076481ab7b524563658ba47894a36401682025310 (packedPaletteRows 18 0xb80058202c013d200e808b30079404c900e208b10238425c14020887024b6101aa01d4816a02) [exclude, exclude, exclude, reject 57, exclude, reject 57, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 57, reject 57, color 0x27384b78a4504b393759ab5b56916538b798756101242012340, exclude, exclude, exclude, exclude, reject 57, exclude, reject 57, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    reject 57,
    shareMany (0x0a867342923b45308896a379a6ba621b86a401b75641219012430, (packedPaletteRows 10 0x2f010f5009a403cc01e240f10878822430258416c04)) [(0x047b9365329aa514819ba280576ab8127405b7295643139012430, (packedPaletteRows 12 0x4a1045012e5017240988844412a0a15044a82144091d900ec20))] [exclude, exclude, exclude, color 0x26987497607a43b4a5a80263561049a56b72b56311932012430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b83603a84264592594932b07a807493b86a98b65621515013420, (packedPaletteRows 12 0xbe000e0107004d500ba101c809a240d1088860442412084ec04)) [(0x24893796893a04514a8b306a7a5605a4b98a54b85612123013420, (packedPaletteRows 13 0x59002c405e041a809128099011c40ae120d04418123b402d9016c20))] [exclude, reject 57, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1392828a5809975a0594aa4b704531b86a83556432129014320, exclude, reject 58, color 0x479359837216568768a548a4726048a9a16b709105213423750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x754a45373706495b38a2806319b8061472992b6a6a12153021450, (packedPaletteRows 14 0x1f040f8107c043e00ae84132024890444112205108488225c09118416c04)) [(0x4a95b0683776045874308563159230148976247b9a12126321450, (packedPaletteRows 13 0x17900aa805520228415404b9803c902e2417110b8845c412d8416c04))] [reject 57, reject 57, color 0x5a46b3702a549ab47b86989118495670249abb6013132521430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 58, reject 58, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x294a1a815408593398bb05a67a847309b586584a5631212024310 (packedPaletteRows 10 0xb0805820bc0834809e210d102b84824052d900ec04) [exclude, reject 57, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 58, reject 58, reject 58, color 0x107a45907548439865b798b59270365828b7359362121821340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    reject 57,
    reject 57,
    reject 57,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x57923895236776a04a5170469189a60a259476454a13231012530,
    color 0x8a37526a285913607a19776938948736485658494902121015a20,
    color 0x2439879a72a44086593840836155a608719a61296513752012430,
    color 0xa9152348827664a73986a5a9376415098767a4955601232012430,
    reject 57,
    reject 57,
    color 0x8a4853477592603275609a68349a061478576a856511212024730,
    color 0x8265522368389644a9356970a74194a57829148a7401313015860,
    color 0x34289389240267a4675a70695a6906a7413739456511828013420,
    reject 57]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1096 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1096]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1096] treecertify1042_1096 (by decide +kernel)

private def treecertify1042_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 13,
    reject 21,
    reject 29,
    shareMany (0x167a503489433294ab48b72685893b7796aba6585605191021430, (packedPaletteRows 18 0x72003880bc0135081a8115280b90104500e0a0902426204308094806920b4845a30090904842)) [(0x26547034274931b8a619a8b6a58a397a59b98ab45602131012430, (packedPaletteRows 14 0xb01058026a1035020228070c078485b1015840ac0875805aa01d4056902))] [exclude, exclude, exclude, reject 29, reject 29, reject 29, color 0x465830b6975204332845746184597386a6987b9101212725340, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 29, exclude, color 0x9564702b92a308a3738a4a7b6b31a586b746565114252012430, color 0x23418406a7ab3169487b3a568697b5769538b56018242012340, color 0x2938609473a50a45847135849456ab35783a6651162a2012340, exclude, reject 29, exclude, reject 29, reject 29, reject 29, reject 29, reject 29, exclude, exclude, color 0x83b20493738185b597ba2471a47998a327ba365402515012340, exclude, color 0x049a8563784726a253a918071249a0371789556321646021340, reject 29, reject 29, reject 29, reject 29, exclude, reject 29, exclude, exclude, reject 29, reject 29, exclude, reject 29],
    shareMany (0x243b880923a61469abab565380795480657965b25b12143a13240, (packedPaletteRows 20 0x7c0445401e810324088903c42222091102182403401d8800b0075403a901d404e9407481223015120e842)) [(0x19437a234b59608a738b6280744968b09567a2595632151012340, (packedPaletteRows 21 0x178801c20554026841728069201c80aa2415110a88454411a181709068215ac02d405691024845a40a11216848)), (0x52784128aa6b9031684656a09b7349a0b4839547b815132032560, (packedPaletteRows 13 0xb8409a204c9022404310898223b402d8108a8095011244092056850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0xa49762468b8573209579036651740567921ab8b11254301a240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x361858975469b4393520375427b114787b268a7062413012650, exclude, exclude, exclude, color 0x764a094358259479a705386a678156073965ab8212143013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31729054a8436578aba89a835992a737b24504565616261012430, (packedPaletteRows 16 0x3e0006400f04034209a0414a0124041140b89034121e048f014761022a0152116904)) [(0x31589b4922870a4756a8370a9397386a208764655614215012430, (packedPaletteRows 20 0x3d005e400f10175006a100d022e6011202b8a034482e2217108b8825c40a6090ac2076045aa0112410890)), (0x25b150478b349873a789aa018b39ab58790544656a11232024730, (packedPaletteRows 16 0x2c101d022e501324098604c142a0288d006610330215500c9206488224219208c890))] [reject 29, exclude, exclude, exclude, exclude, exclude, color 0x39570668aa783b19b880756278b5b2507a45a56414236012430, exclude, exclude, exclude, reject 0, reject 0, color 0xa147825836b2b5744379b608a379a6268756489015214012530, exclude, exclude, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23583a90964783a7b11b6746547a704b9a46584018232126930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5299b64a08371352b317806547425797348b8394a706121416320, (packedPaletteRows 14 0x17100b8205c0134c022500d1086881443029a012c20b58052a0214054890)) [(0x1277094b6a9830a8b4ba306547ba974506883ba96823121421370, (packedPaletteRows 18 0x720038802a044cc01e500724098904c4426209509048122b0815810aa8035012a4411204c890)), (0x96447730a52bba25636b8056472a8911258a13488b03216514370, (packedPaletteRows 16 0x9e004e802710138209c084e009ea01714078903c422e0a17048b82123021d5010920))] [reject 29, exclude, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 30, exclude, exclude, exclude, reject 30, exclude, exclude, exclude, color 0x42a30547926789343719a8271617a5865998a56103642012340, exclude, exclude, exclude, exclude, color 0x6ba9936134b29546784509aba4270756526ab78112323053140, color 0x180376a55b8a962948650478a64143789741ba4301212725360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457920893267348657a8460547a67192058b35a9851321b012340, (packedPaletteRows 15 0x26802f004b40899405c40ae084f024680a5b4029840ca80b4905a44212056890)) [(0x217850489a9bb5a386a3798a50465301796734b95b142120243a0, (packedPaletteRows 12 0x2c105d101e404d120b8285c1129840cb0065401a8091220c902)), (0x034b913a7ab328a0672b66a49b4655687a08749398112120243b0, (packedPaletteRows 14 0x170087420b980448086204b04458122c0515840aa8055011a480d208a890))] [reject 29, exclude, exclude, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 30, color 0x0647553a679780ba5438746a1b218560863144b123214023570, exclude, color 0x5188427326730945435a6054774876b8ab568ba013212612340, reject 30, reject 30, exclude, color 0x2396784b9b479583b11476846550634b7613ba5011252026380, exclude, color 0x0983324b2a77a9b467170656b875961a8916356413292012340, exclude, exclude, exclude, exclude, exclude, color 0x25607374539846b9a15691a4651a607ba37b59b0132421a2340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35182740a97b6a9381b86b2aa839b0657482a6814902931712630, (packedPaletteRows 20 0x5e001e2016880b4205a043c481e220f108788134302e0288d00b61022c015500aa02b4902242152088902)) [(0x39a72490a589b68341675627a4b75056748274898b02131512930, (packedPaletteRows 18 0xf80078801c101e0212a013420b9205c501222170c0584854122e0897042a6102302252412904))] [reject 29, exclude, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, exclude, reject 30, color 0x84a2468b3781753961b4795936745674b265859002131012830, reject 30, reject 30, exclude, exclude, color 0x1a45320883949a679a65275765930745869a858602131712430, exclude, color 0x0b89835a494b05a52447671a98561780275ba3a123132721540, color 0x70941b43b9a03626751053586b6075485b197a8821632521730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 29,
    shareMany (0x3742718b4469580b986062545269b605a788a573a512131032740, (packedPaletteRows 18 0xf80178203c041e011e881324029010c48260a0d04498215c092da008c2046045280a12114902)) [(0x0629476ba45352925715706883956194062ab637ba13437024150, (packedPaletteRows 14 0x23011140899404c80a2211504286804308098110b0085014248212090902))] [reject 29, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, reject 30, reject 30, reject 30, exclude, color 0x85213648458667953b76429635901b85a579274013124023860, exclude, exclude, exclude, color 0x86a9494635725341b6850158799064b1724b827012323136450, exclude, color 0x398517bab40ab448a80579216540927b7a25656218313023410, exclude, color 0x0325784985a46ab592053749a6a960183812956112643032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    shareSome 0x65a9b341a3723497865149674176a057648b96a58701232021530 (packedPaletteRows 8 0xa9401c422e2055090b8210405218416a80) [color 0xb588679a371439329896357243b807426845679101245b25130, exclude, reject 29, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, color 0x96a474a457b2533b750136426b19526798796a3101523021740, color 0x6372809a87b471652a4604986705764894628b0532131412530, exclude, color 0x1b6733a694b778ab634ba849230576482946842a02121081730, reject 29, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x479502472b437a698186b8a170961aba08146634b313232062470 (packedPaletteRows 11 0x3d081e810b30059402c900e091502456802b1015840ac08) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2a83b2a945017817560852b56b4a7105b6a8665433142012340, color 0x0986451665b03434754b79ab24899702652977a133621521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b4423899a737081765026497894b607548892a4ab62131012530, (packedPaletteRows 12 0x5e002e2007040b802ba801d102e841120228841c300e0906d00)) [(0x3456a905b89193751b7278509a72b704896827ba0b42131a12430, (packedPaletteRows 15 0x1f000f10078084a1034c01a500d202a89054442a20970905812334019840ac08))] [reject 29, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3544ab896207a3586b40754678a1b120978ba3749513125021360 (packedPaletteRows 11 0x1e080a880b420b90154482a221510428241410998408c08) [exclude, exclude, color 0x67a8394b3905958a0754628a67102478593784a123215012360, reject 29, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, color 0x26a141948a057b32076b383597507648a875245362151081230, reject 30, exclude, exclude, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0782a1916425b0834a787946ba647658920197635633251021340 (packedPaletteRows 13 0x178084a205d02265009240a8a054442e2115104a8813409118410c08) [exclude, exclude, color 0x6ab0b17689a53968507464a76b25907898a577b233121521360, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 30, exclude, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x7452051939720a4389a8667819836a7a876206454615231021530,
    share 0x4ab324673969715388b3912870659a45b76719b65602541012340 (packedPaletteRows 0 0x0),
    reject 29,
    reject 29,
    color 0x244953683a7867a095407a61a2814907268681957511323023940,
    color 0x6248718313a3529279435974a45675906a8962a88a04161051230,
    reject 29,
    reject 29,
    color 0x36409aa7462473928a6718509351a047596196588a51232021430,
    reject 29]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1156 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1156] treecertify1042_1156 (by decide +kernel)

private def treecertify1042_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39a4b0282731674784a895a0a4698b08a5651a636535212012340, (packedPaletteRows 19 0x1e081e840928059013c482e108304818223c092e0290c20b5805aa0194816a0274483a21250a12814)) [(0x3769b258b8a0143179450647824a66459a84a395a9021215183b0, (packedPaletteRows 18 0xf80078803c101e011e811328009201440ae120d084681233082d6016a4054902a4229084e824))] [exclude, exclude, exclude, color 0x194a087438723052690564769b1545b8b38547a631212528310, color 0x754a93272a698613740894746565ba8186315b0103252182340, exclude, exclude, exclude, color 0x48a52371b6270b987ab097aa3b8679a8b668906103231421530, exclude, color 0x28a691b714043a3b674b7a8796b762a99376556039121021340, exclude, color 0x846a4b95371331750574697b2572a49829ba76a032121018350, exclude, exclude, exclude, exclude, color 0x2b309861580451534a792b84568697b4ab43967103512942310, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 61,
    reject 65,
    shareMany (0x19b74384a435056769abb6788a51b289645a78595601313023410, (packedPaletteRows 15 0x350826810540408a05c240a089504228121308098104a4025014248090904842)) [(0x194283a7b43605a46785b67989a1776958aa24865601313023410, (packedPaletteRows 13 0x13420292004502e1209084b82823082d8116b0085402a90150904842)), (0x19274384a4350a676b89b67289a1525b64aa725b5601313023410, (packedPaletteRows 14 0x1a841340408a05c242209050242610130221600aa804501425015204a848))] [exclude, exclude, exclude, color 0x9351729b7240683a8b4b784465648b73846595b101292062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18270942ab36839a76a95786199726a8a586456401313032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x251789b48730a234b3a38b7a37569a75b246565104251021430, color 0x286787b543604b9512634769b785952ba913865101593023140, color 0x6a2585b38790379b974275a46574a36831a289a101912062350, color 0x23591946435047a6895787a2868a7624a743956101623023410, color 0x25891374b4607b55669783ab8982b5497986246101327023510, exclude, color 0xb975135484b428028a758966139778a359ab9a9301212023410, exclude, color 0x85a6276949340b534a865621a84815673185779102923031420, color 0x2079b5b565086a68470898ab94468a7b64ba398111252472650, exclude, exclude, exclude, color 0x326a171597805a649567427a46863a974938294003121821350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26849107837654a38a406547a3498796508957a6ba11232529130, (packedPaletteRows 21 0x58406a10350206600920218812c1201a006c0805804aa02d4816a02b4a05a442d2116902b4485a142d0908842)) [(0x31498a02782475a9465278b0598310745b96a1b8b613532012430, (packedPaletteRows 15 0x554026500d202a89054442a2115104688144211e090d04296042a902d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x19634204a49b87b8b97a384a73868639b387a65022161013240, exclude, color 0x92514328a8a589b695b72b37465604784789576013132012530, exclude, color 0x53218048ba7839a46509bab715b4790a79a2497211532032480, exclude, exclude, exclude, exclude, exclude, color 0x84014386a5860b295702439a41065478629759a213132518630, exclude, color 0x697a32677b8304ba2085984396085476a864bb9112132018730, exclude, exclude, color 0x5b9416a772620b4b62075466a7b305784359aa9311232035160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23476905ab89148619305647478265964a0b8a878a32121015320, (packedPaletteRows 17 0x178803a023ca026281311098844c40ae120b084b68023081d8116b0065405a442d210a890)) [(0x46997104351aa5b76a805647ba2542357904834a8b23121021360, (packedPaletteRows 12 0x7a103502266013240990154142a0892d00961043021d5010920)), (0x2a6849045b73167315805648687244a93506757b793212101a320, (packedPaletteRows 20 0xbc4055400e8415408998044a022405314098904c44262113102b8485c21120496c2086045b01292094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x79552b467ab8606ab18094798a0843752a34513213231024590, exclude, exclude, exclude, exclude, color 0x5143a2749868b94791798102b836367485a96b6012321053420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb734132b85871546a9705638295ab849b5794b57a702123013420, (packedPaletteRows 17 0xd820bc0835081e811140449404c8082220710218244c109a0494c20660432a019404c910)) [(0x12573048967a46aa895b268939a7887351a9a8125601342023140, (packedPaletteRows 21 0x3a00bc0815081e480f20208885c241a109705048245c0511a016c2056045ac00d5016a02b49022422d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6a7385308a60a99468506471287609a8439a879212125415360, color 0x2a3967988a33766953b50944655b46a8415a878101212052390, exclude, color 0x29153589b8487445a607b6743a32716479b614a106328023150, color 0x465392a081a87a395064728946047658a743996132121754320, exclude, exclude, exclude, color 0x19396a5477652a6340738b57133b96756b349a7021214524610, exclude, exclude, exclude, color 0x9663202b50b578b350647b517930a6981a796a7813212912350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x498561309378075b95260758ab4257a168472a848a12313463290, (packedPaletteRows 18 0x1310098201a804d0202480b202b8900c40820897024b5805aa0094056910b4825a40ad1216884)) [(0x290b63a688350757584472b85b91470a6b568a74ab12313413620, (packedPaletteRows 20 0x9e0016800b04134205a040d012e6001240b9012424221081050a6802b08195012a02a49052441d1208884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x51a70b736258022a59968b5465368ab7738a6b8013212417350, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x97a6031a368075b248a70b6469b0a8695826484212313973210, color 0x438a736575904bb6745903752047695b6ab959b121213023410, color 0xa583601914807549b8598b438394a650625749b212312063a10, exclude, color 0x014a53798a649258674504653680957a5936a78213212016340, exclude, exclude, color 0x6a572034808594b639b4749a7b4196a0b35945a112123073620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2637b34a097a1958159564ba724069853474957ba502121416320, (packedPaletteRows 17 0x118208a10350202808730079201c482e210710298481b08218116b0085404280a1208c884)) [(0x2187407b539ab63a5386974a7259054b76a83b6a5612421014320, (packedPaletteRows 22 0x6841340439403c80822815120088834240e109704898224410a60496d0086044301115006a02749052421d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x137642ab78a983a3875642a6875b3a678b34646002121015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28737989b0a2b613a079a2b830a8479b148ab65413921014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4176a20438478b1965a398505369a085647ab964b513212072430, (packedPaletteRows 12 0x2c804d0806810d28079202c121e085302476103b02214816902)) [(0x368152b1846a047b79409658827565b096776b919412323035120, (packedPaletteRows 21 0x78403c102d012a480f202a8a024242a0a15048a8225410a9a010c20a60452c0154056940a4905244292114902)), (0xa17458243267490965a306955361a0856476ba91b913212072430, (packedPaletteRows 21 0x15c008c80560426841130049403c901240511408890444422211110278243c10a6048ec2076044290154056902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6a3b295a4637065472207588a9b469a47b94595012137431620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x541609a582477a5b68420b361908564797a8549213132061530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128368397bb96047622b8948723a756480a57135615451041320, (packedPaletteRows 17 0x178409a0444a022404d110688434408e1097048b82254108e0496c20b6045301292090902)) [(0x3829710a8732943a89705a645284a768039b56975616421041320, (packedPaletteRows 19 0x1f000f004350099405c8086205704248125b402d8416c08b6025ac02d480aa02b4a05a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1b573924a540b5874a9783a9178743b5248ba56021312032410, exclude, exclude, color 0x072394b7569a86b8a0261a54863a407928a3747131642023810, color 0x012978b3ba954359a70749583a80947b86b1365217421041320, exclude, color 0x218935074678a67b5a66359a7a615b908b56990013232a25730, exclude, color 0x174595463092839457668a17968a54702a468a7021313235410, color 0x72396b5a9b230146a9506ba925546837a457910014321637420, exclude, color 0xb70a28a7a810391596b8294a4380b76a7543859342121b14320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x053a82458a23647b47919078658b972b890564659711231062430, (packedPaletteRows 12 0xbc1035022a6015240a9011c500a210704836045b012d5016a40)) [(0x35678a9519a20b762ab870baba13605b678914659b13232021530, (packedPaletteRows 12 0x5a100ca0124051110a8824424120848c2046042301115008a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a96168467234558ba7909854a5420b7967598b1213230361a0, exclude, exclude, exclude, exclude, exclude, color 0x382aa748b6045675ab1057a9263770a26b67b56413231021430, exclude, exclude, color 0x2a5073541683b395746a99b6a7a954b06146567012323194520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7694625332b0586934758479817941b6783ab713b401212082650, (packedPaletteRows 15 0x56009a841140849402480aa204b09008285410a60486c20a60452a015480ca02)) [(0x2b85613b473058664578a4693b7a4a657839175373012124825b0, (packedPaletteRows 16 0x2c404e00ae841540409204c80862113102484204142a08950249610430225500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x13a7956425608b957a87aa39170869458b39456271612032410, color 0x27836a9b54017446978356a92843965b83b7959102121063420, color 0x489060538b191b375064772694647058974b3a5235121716320, exclude, exclude, exclude, color 0x2356798550961b654ab6867b348a3740a418373011232842150, exclude, exclude, exclude, color 0x583a77261046a9756784586497415980b194894033212512370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2348975bb5a03791783a087446558703a499b3a86a11252042310, (packedPaletteRows 8 0x2c4044a01e2057090b84232a019480ca02)) [(0x2347ba56b5a038b1783907644655970864b6a4878611252042310, (packedPaletteRows 14 0xb10155003a023ca02a28151209888544126121305086104b010d4816a02)), (0x215b73757b80468964a68057465a0896154834695a13212042370, (packedPaletteRows 14 0xb10138209a1055010e6017240b9011c480e2095084a8225405255006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x475a2a992660477945036585a5b04367b63498b311212032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a62a9b435748529b6b721568a072469859b7365601813023410, (packedPaletteRows 20 0x8c400e022a600928099013c502a2403108a8825440ae1217050782404112e0294c2056043b01114804a02)) [(0x2834567997b018316b8546ba427380459a7a93b47402121a15320, (packedPaletteRows 16 0xbc04354022810d300092034421a208d10298481c212e091504238121b081d500aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x186b9a7a430a9883b449b279b426879a79a3256306121021340, exclude, color 0x2b9336878b0957694915782ba49538b7817b365102521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x058b734893624a0477965812657a5274680864956a11323023410, (packedPaletteRows 17 0x17a005a1055012e6013280b9205c80aa208f09098421410aa049501486045b011d500ea02)) [(0x0527594b3ba84954617840ba83223708a59a987b6811321023540, (packedPaletteRows 10 0x26a01740839403c90262115102a6042aa011480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x920538a186604a0564787652a24039687489a6a315121928350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793395b88a714b18305648287a66402539746b95a202121617380, (packedPaletteRows 15 0x5e081f004b5009a042cc00e500720258902c4212204d08468122301255016a02)) [(0xb58a01092166593a40564786259349a50b84a3b87923121481360, (packedPaletteRows 16 0xbe005e802f1017810bc042d082a50152403882142112084ec2066043b011d500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23961b454370726b589903588457ba8b065127895611643023140, (packedPaletteRows 15 0x17000b0405808ac0255012a2093090a84254112a0493014a6805308258112c04)) [(0x279831454376ba09857b0658152b907b96542a825641313023410, (packedPaletteRows 12 0x2c103d0222500d240a8815c241a090d042a6804308298114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x073754275a89384b810639b8a729b450a7a8b65141253032410, exclude, exclude, color 0x2683a57a3b4750890165895a26508491a7789b9142323013420, color 0x1280b5a6075a96b5786b2a361b395784a029665441a12023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13848246798a0b57a0496b2a97690b3478a67ab85632121014320, (packedPaletteRows 12 0x1c101d081e5009202888844421e121304498122b08218116c04)) [(0x1422379665905897498072ba318a0684723738a95641515023410, (packedPaletteRows 17 0x178088a105d022a808730029015c421a1215084b82454112a0493014b6805b08098116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x18b24a78903a6806a472946840ab36788473b65732121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63a5408670473816b98145a3b292b9a687019476b721231092630, (packedPaletteRows 12 0x4a802cc0164049120488424411e121504856802b0815810ac04)) [(0x6b84503aa05863249872b97b61413549780295739412162081560, (packedPaletteRows 11 0x5d402e840f408ba022480962415090a8425308218114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6933072b55408185ab096787a597a43869545763a911242642310, (packedPaletteRows 13 0x58806c10360202a01140839405c4402208f084b8283c092e0286c20)) [(0x947b258260596318a1a39878a1453b8a7906ba93a401272372510, (packedPaletteRows 13 0x13c009c04360092a0094204a0244a02e480b0845812330819810cc04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x48671a239255190b3a505647765b83462782ba84a803121476350 (packedPaletteRows 10 0x2710098204c0445081e810d20218904c24261097024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x157644a62430895a709589867a08953aa385665327121021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x052432694a678a0674586754a8613748920958a1b912315013260 (packedPaletteRows 6 0xe600f24029011c421e090f042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, color 0x3920a8456b147b727b6a029880b74591a985665412353013420, color 0x350b66a4a57886a40871b456274380ba913a274123621b21350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0843245778912b039a7869952a66a934780b9a63561a421014320 (packedPaletteRows 7 0x5e00a2810d404b8810c1406084d024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x05a3746b123638980577b645845a3076a765b6521a421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b93a48a664585643056472ba59329b50a848a927903121821360 (packedPaletteRows 7 0xe20168405408994054502a220d048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x347507622a89843a69850176835a2427960586456911231057430,
    color 0x877362a43a925671849510489428a53847646819a901321053720,
    color 0x57490213248806a6a47a596464573869150365879813212052340,
    color 0xa43881761a96274759a9484925a2350798697a355603121021340,
    color 0x344662597a398706407856238a5807364595987aa512121013420,
    color 0x38621467a39534759810562a95759a26487954a87601231082430,
    color 0x654802a9630a1a375746582748696174580895475a12323034120,
    color 0xa1534648994a21537265317a6988923604a674833205981016450,
    color 0x78345643a07892a478019a629a595a07482a94825611353023410,
    color 0x4382676950895359aa70412a89690a437687463a5612521014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1216 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1216] treecertify1042_1216 (by decide +kernel)

private def treecertify1042_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26a78b7a3b51039684a47586ab91b3a475615b475601232021430, (packedPaletteRows 18 0xb08058209c041d201a8101140b8904c4222121502436202308256010a8055014a481d2112902)) [(0x432ba0357986951463875927586178a1b76a872b5604632012430, (packedPaletteRows 26 0x2f40098804c102600a68807408b9804c9002281510228484c1426091304498210c09099016c20b60452c0255010a02b4901a4215090a842)), (0x187354077ab20b4163a965b8572459898516382a5623146012340, (packedPaletteRows 19 0x47000701114202a0454482e220f084082804112a0494c8076103b02295016a4055015a50210916842))] [exclude, exclude, color 0x0748a18b4a32970b2693a9667b4596a8a3978561b3242023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0245b8692989a6041859a6b3a6b5a5367312865181532032140, exclude, exclude, exclude, exclude, exclude, color 0x7964506a5172a458362748a9039a17089a376b8113232021650, exclude, color 0x2748864350913549a83a76b473a657a665a1830110252627840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x972b71343698805a644650475128b976798a56825b10323123640, (packedPaletteRows 18 0x2740138109c014510128417300b9405c902e404310818815320218100a4055015244292114890)) [(0x0346827ba285135a47465958105b716869aba4687610232132450, (packedPaletteRows 17 0x1a009c0855200e811311098480c10919012c0875804aa025404e91094843a408d0906842)), (0x4b83a128a13b209638569067459b2a779486794a8930121461320, (packedPaletteRows 19 0x26022a90174405a101c809624050c0a8483c2115900ac0855802aa001480aa0254842a40950a16848))] [exclude, exclude, exclude, exclude, color 0x319a7846538042ab8570b68256176ab548b3596127213023410, exclude, exclude, exclude, color 0x47b5793325b2a0819805746a82b56748b984380130121467320, exclude, exclude, exclude, exclude, exclude, color 0x0b9228374383a4689719057478a56908a569856135241012340, exclude, reject 0, exclude, color 0x19b72643a835a68798452087445a9b65379a556032161012340, color 0x25378a1965a4a803789740896465914537569091602a21253a0, color 0x6799012427868a769465b8a83b91ab393a87bb4010232132760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078953837466a084568ab1519ba75ab46ba14a4210323153680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a51907864b3394b89a83b3690783958056b14655614252012430, (packedPaletteRows 13 0x59002c405e041a90154407a043c12260491014b6403ac01d240e910)) [(0x39574072298a6a3848a1310a39b8365a250784655614251012430, (packedPaletteRows 21 0x178086a204d0826810f28079203c80ae210d0c068285c121a0896c80b6105ac025501692074883a422d1212884)), (0x2860517438a7a98365a76908b763b95749b86465b910232124a30, (packedPaletteRows 18 0xb04074805a10450202481514018900c4406211504458121b022d600aa80a4903a422d1208884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x96370874a850b8392896561ba3b49645b9465a5110232124830, color 0x298734087b904b3564ab958ab39615879086756316212012430, exclude, color 0x38698a449767b062b749501841428965b819502210323153640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a83772683b95494181b0978a7b669b07845656214261012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a610578813b6934a49710564778291963824635ba20124528370, (packedPaletteRows 18 0x229009420aa042c481621130840828341226028cc2066043ac02d5016920b4885a422d204a890)) [(0x276571abb1894389784a305746a948136789b36a6805212025310, (packedPaletteRows 20 0x2c105d201e810b28049202c80922801110b8605c240e108904216403308198114b0035011a4829220a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x293815b69b37a981381a0638ba7593b59a4655a106252026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1265389370b3854b5950746748b9367898b47a7620121421350, exclude, exclude, color 0x391207524a9867658a7a93ba854986959b73556402643013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9345a289a28707835b75a801964657b143513b796510242142380, (packedPaletteRows 18 0x2780138209c021d202e840124059015c482a1815090a8423c0519600ca803501324819204c884)) [(0x314789242a838560965a70b84a465a06b87b7a635613212012340, (packedPaletteRows 15 0x4e400f041330079403c902e405312098884c4226205104246104280ad2216890)), (0x2941305838a6784ab8964b0275456a756186a5b356131a2012340, (packedPaletteRows 15 0x17000b10178102c014d201e8813408792004501e085701446405b08152416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2587594619439837a3717864653a56898697a60010242125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1380b845a394726354ab9567624b927683496374b900121721350, (packedPaletteRows 22 0x72003880aa40350222601528099014448222211108888154302a12150847824432015840ac0855805aa02d4054920)) [(0x1970624732696a538a8355647a89483a2474b389b900121417360, (packedPaletteRows 15 0xe082684151202884144096120d048580a1320158116a02549052422d204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x172a84589a6537b397564478960a59873678a65203121014320, exclude, color 0x14a234b685479a936a78229865057486ab75656802151012430, exclude, exclude, exclude, exclude, color 0x3a27096642897341ba98582935a8965275a2b56104631012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89314395647208a45b7580268976b135647459b7ab10132621530, (packedPaletteRows 17 0x11a008c044600a690054409a103d021e2105042b8123b08298100a4074905244252114902)) [(0x38910456a5797253458b9248607a31bb8496287a0610132421530, (packedPaletteRows 20 0x8a403d022a501324048842440a618150909824341096049701476205b08258116b00b5015a4429210a902)), (0x573b01a93b5275639892b42670ab6786b789875a0610132421530, (packedPaletteRows 23 0x2e08130211420aa040cc02e405112048880c4212120905028213409120292c20360452c021404894044905244112108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2750768a8394a56ba548a609431856478a59710310212672530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x340b889059a2a843762a7065163a994b0577b146a511232621430, (packedPaletteRows 18 0x1f00494804a105cc0165017240790144482222111088881340926028ec08958042809d2412902)) [(0x79a1b394ab5402819b8570656285a258b97549878610323723410, (packedPaletteRows 15 0x1e401f01094406a0454a02e24090c0a8423412120894c20b58002902d4052908))] [exclude, exclude, exclude, color 0x67438148a6410753680752985a975346b57a8a021032153b420, exclude, exclude, exclude, exclude, exclude, color 0x378710329a9487a8b905bb457a49b057659b35621a421041320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x34a2074b97238659ba0657563a645927ab65496110231527430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078841a64a23970b36929864674ba9b8610a297856123a3032140, (packedPaletteRows 13 0xf4807a100cc006205308456102b0211600aa0254902a4415210a902)) [(0x07b941a74532950a28683576b7198386a5069a345614212023410, (packedPaletteRows 11 0x3d101e8413280690144442e2111090b8245b08152214908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a3862b284490645b946595ba33758616859b5a110232132840, color 0x48275393a694a917601781876a2a8769978a656014323023410, exclude, color 0x37980a968a2b14a5201b5971868290baab26856414363023410, exclude, exclude, color 0x082772867943a0345993587a69a52870894a556114213032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093255832a77640391856b476aa96216a5b914658710234142530, (packedPaletteRows 12 0xc083d102e2215108b8483c121e088f042b64043080d8116a80)) [(0x27350b9956b348a674a588941068139174596a7b0610232421530, (packedPaletteRows 17 0x58402c104d201e840f40859802c80ae2417110b8841c30221211014364053082d8116a80)), (0x83a2558a357174039746909786b682a9268514656010234142530, (packedPaletteRows 16 0x8c105e021e840740829405c42061815090a8420c121e0496c80762053082d5016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x14268a37599a387385508468a672256497a7594063121021380, exclude, color 0x28396795710b36a86b1a8b4371a8b487567ba06510232421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa73092784b510463795a86851946536981bb789a5b10242162340, (packedPaletteRows 14 0x2b4015880ac08560122900f4207a045c80ae204708418211c090d9006c20)) [(0x0548a2362799637411387a9640465753a413b498b710252152360, (packedPaletteRows 13 0x1a009a2044c01a5015110a8484c1226088f014861052a0194814a02)), (0x235795bb8730a483163878096b4651497baa76499b102421a2380, (packedPaletteRows 16 0x2c4036082e900b3000920548096240b11058810c0906028ac80a6202b0829480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x81b3a7925858b3a695508467a1416987639bab7093212012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13965a9b8a7072a3484574982a7499236ab738655608121021340, (packedPaletteRows 14 0x710174803a1034a02a20570c008224c092d8808c20b6042aa02d4806a02)) [(0x32968a3ba71453b7992b6132715980456788b95a5601652021430, (packedPaletteRows 19 0x1e080f0109440a98034a0124809140a89054422220490c0b8485c2102088904298123b2021500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8b466727540385217b9459441397396a8728995101632036840, exclude, exclude, exclude, color 0x142a4763a4075839789691a592a97452829ab56301636021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3248ab4a68b0857a1467084667a52127b5a5b6749510323123b80, (packedPaletteRows 12 0x3c40049016404d10848120c05259012c4046044aa0254812a02)) [(0x534b9672874706a81450a569a7895135468865439b10232132470, (packedPaletteRows 12 0x2c401d021a6017280b92044809a210f050180a42a001480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x273b595a814b82451973aa71b93075688b35798012424043510, exclude, exclude, exclude, exclude, exclude, color 0x7a563b491790614a02938b4375138756a53626b210742923140, color 0x0aa93513b64b79468b9a097145728654657bab8210323423610, color 0x874005582931b7ab769406ba3453b678347659a114232628510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147a36579688243965705846b28972459873a7455803121921360, (packedPaletteRows 15 0xe202f01094204a0434c02a501524068845c12220841014b6405b082d5016a02)) [(0x1b83a6ba3782149926a0574686a174715b87b64354032120283a0, (packedPaletteRows 15 0x4e08070057480ba204d082e810f202989044422a181509048120405258112a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7698035a4b74071639a3b25a6bb1a491b9a703755622146012340 (packedPaletteRows 14 0x1f020f8084a20350822601128089204c480a120302446404310218410c08) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x27831a9ab34089b5a3961906389a051687b8756644252021430, exclude, exclude, color 0x6bb47647096a83387b7035281a97236198a1b9a120414324670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1326489a76b5a398957056477a914231648b43529600125421370 (packedPaletteRows 14 0x2f00474803a103d022a500d202b8812c302a1215084b8213b202d8404c08) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x27675128a903385a905728a4260968744376565143165041320, exclude, exclude, color 0x835a0474693a36950a73997586495086217656512241a014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65a979537256a34b89447850a3817126873847a90b10124321650, (packedPaletteRows 12 0x6c8036081b00454405a102d0222405712028241410ae0494c20)) [(0x4288a953750ab7415b4038599a5b8726184b79326b10123423750, (packedPaletteRows 13 0x98084c011d200a811530089010c482a22151027812331019840cc08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x132ba598a90a8537693058468ab622364876839b4b40121621350 (packedPaletteRows 15 0xe201f040b4807a102ca026480f120a8885440a60a1304898223b201d880ec08) [exclude, color 0x89b17632347a89455a6b062a7503a1692b936a9102434642180, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x8ba5238606a839b534608457ab3154874a3b194190212512360, exclude, color 0x18a07a562964879a40597256989380566973a56347121021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x28340867a95607953b9a495a8447a176850a38915613212012340 (packedPaletteRows 14 0xb2005880bc10351022840f280a9015c481e120d05068243410ae0493014) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x0a66177253609bb84529a547418467ab954ba4a120313532610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b624852678950144598a161a8633587646357aa710232432510, (packedPaletteRows 11 0x5e8003020f408b9805ca02e481720298884c24220853014)) [(0x6b7a241a2761530894590716836943857645796a0910232432510, (packedPaletteRows 8 0xaa405d1022810b202a8485421060913014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a27923793a8405438a3578aba953682950145b75614291012430 (packedPaletteRows 12 0xbc043d202e811124088a04c409a1091048682244109a048d014) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x97b22088334a6176b4507968156b956208b43765a813214042310 (packedPaletteRows 12 0x9d004e082700938027a103d022e5017240b901144216108b014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x67037282857308a695693891a74a395a461856549510242142630,
    color 0x49852a3a2870374869834607457469139683796a5615212012340,
    color 0x234a89692830759a1347160278654a56381587367610452142390,
    color 0x877841515a62394783a59a469428a627085a93655603121021340,
    color 0x638a26572a9078416549078a4879535196459683a410232132670,
    color 0x293872987a53402654350647a684504369843a899a15121718320,
    color 0x287587a64a690533956043515a418627418438929010723127650,
    share 0x830a31ba7297b63469a6084598b4a325487a74987450121521360 (packedPaletteRows 0 0x0),
    color 0xa8264429a847603194707a695a691708a61917856533282012340,
    color 0x73a0432599138561a792738089a670674855827a6542161012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1284] treecertify1042_1284 (by decide +kernel)

private def treecertify1042_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8649701475ba23a8963a58b58712ba2614b4b6755603125021430, (packedPaletteRows 22 0x238013a008c0446009e900d42099404c80822817110a8823c210a0848c8046100ac00d4816a0294a052482d20468c0)) [(0x2a813306847909b7436a5879a84569356a7b78a55611242021340, (packedPaletteRows 23 0x16100b04178026a104d0106500320238903c440e205108408280411260488c8096205ac02d5006a02b4903a40a50912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x287360945a490ab8343b79b844b3a698a8136651162a2012340, exclude, exclude, color 0x24871a7543809634583769b9673586a95a93865101242021340, color 0x0572138634549874b298096a957648059645265121373023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24780a7793b49b8a38698166ba1b3a7981a9556301242021340, exclude, color 0x27587346a0394a7892ba8926154891679a74856103132021430, exclude, exclude, color 0x0b692a432988b37175b8950a31780b949478656417232012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a98296b29486470a4656478137bab875053b491b11232032960, (packedPaletteRows 16 0x5c0145101e840b202a88234240e0911042a80a2b20155010a0264602a24190906842)) [(0x327a9108b2850546214657496a86b65a37b5a3699813124043520, (packedPaletteRows 17 0x178803c085d2006601528078883c24020a1104808223b202d6012a80b50102442d2056848)), (0x7352b62ab8471374054650a41894aa8b267561898911235032640, (packedPaletteRows 18 0x1f20018107c043e00ae900740469805c302e1215084080a42a02d480ca0204a052240d0906842))] [exclude, exclude, color 0x1255890787b437ab9b8475a4650a814ba913864231492021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a4126287569a346585714b980486597a89197013232142a30, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x374a0578614b7520369401876294906ba4b894a123231621570, exclude, exclude, color 0x2900675685a1a340247b895a49b763845374649352121817320, color 0x24780357564a1725b814639983354b806917bb6012826314720, exclude, color 0xb92625a38593a07ab760928879086457597b27a113132016530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0152372aa8458a43bba349b03637564b8205a4655616281012430, (packedPaletteRows 24 0x9c08451006840f30078a03c481e220f10478814c241a109305088243409260290c8096104b01256012a8094905a44252092884)) [(0x219538a4b7683472aa4769503678b06a795b44656b13212019a30, (packedPaletteRows 16 0x2c4016080300974801a022ca022281112088884441222057090082252c001220a890)), (0x0b8827643a572650b65a81798aa49597a64204659b13231017630, (packedPaletteRows 14 0xf1017420ba024490224045140788114300a090b014860212c0095012884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24a71648b354a630289370ba659711b3a5435a9b5682126014320, (packedPaletteRows 14 0x3021142079403c901e404d12068814c1206048101496102a80ad2208902)) [(0x2877994aa63845302139705647586b637583a6896b12124018320, (packedPaletteRows 18 0x302154804a205d011e4053110988254302a121508448215c09020292a8044902a4411204a890)), (0x2951760a4a387835238ab0486bb9a864b9aa34765612125014320, (packedPaletteRows 16 0xbc0425201e880d30038903c30020a0f0483812040515900ac2075405a80ad2406902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x297568a5738142194506745b17ab9678456ba74802124016320, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7481628697aa73a394507489a23298568b93424016124016370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297608497a6440872b9a5a30595154b9a67387a50612123513420, (packedPaletteRows 20 0xbc105d081a600d2406901444822221110438812410860496c80761052a02d404892034885a41112046890)) [(0x3a08b4596a74780b2926828a59517408a5bb4a750612313513420, (packedPaletteRows 20 0x3c801e202704134201a0234a01e481120248a024481a180d09068423c14260492c8096024ac02d5012884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x289415063a5748ab577681558ab67310476a930013232126450, color 0x0597b1a383768a7649a906b5246790b88ab6968123231021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83769048735a594389a2bba94561ba9407821367a621452021350, (packedPaletteRows 17 0x11c000c8046082301118023a101d011a500b14008883c24061083014b6020a80912406884)) [(0x07869340a768534899a27b91456139a4087213678621452a21350, (packedPaletteRows 18 0x3800b44058a01c482e220b0c0a8485c052d9016c20b6025ac01d5002a0244905a412d2046884)), (0x3b189063723a1a7986897a86456278a5b399a2b354027b1012360, (packedPaletteRows 12 0xbe005d201a841120208822412060845014161032c0255016902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa2653078549078566814387b4272a63b507b94b113521023680, exclude, exclude, exclude, exclude, exclude, color 0x610873a8963394a4b528a45632805a949ab485b012561412360, exclude, color 0x12a598237358a173b498b546480397a5ab32467001712452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4286310989a37a456ba6802a39758956048a98725613152021430, (packedPaletteRows 16 0x4e0026402f04098022a100cc01a405712098123b102d600ea40b5015a502d2216902)) [(0x784b6a242659018b338a953096497076548159846a15272072130, (packedPaletteRows 18 0x2f400f8028a404d100e8415300b9400c80aa2807120a8885441062053044b6103280ad2806910))] [exclude, exclude, color 0xb671a86284384706450497553ba37968765ba95211232031640, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x763144575682a5045976089386089746a68239a211432031750, color 0x05b21458459a76647b870647a8a67589386abb6121234032510, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32a460146a8543a54b7285619b8b5a609b6a256013132821430, exclude, exclude, color 0x058b1453b663a4072a8976852a95786052a6bb8413132021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x425a87058b4694b3a3ba906557212849067b61879311323021450, (packedPaletteRows 18 0x2b40098204c0135101e600d240a9013c482e204d0c068244b10158410a4065015a48292094902)) [(0x4a32810b8930746ab3967b697a2927368b0657935618241021340, (packedPaletteRows 9 0x99004c0455202a841540418815ac015404a902)), (0x417b29a38b53057b473a5069a8229307a8565a185614241021340, (packedPaletteRows 12 0xbd00452026601128069013c482620470c038211409258096940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9284358a5917a0b474ba0758b904728652a48ba311325723410, color 0x1459348a17703258278abb9a8ab7546338b1956022751031420, exclude, color 0x42650363948075a74807669292708415758498b115323123460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b841a94ab2867a2969307bb79394b607a6874a5613212023410, (packedPaletteRows 12 0x898044a026120708456102b0115600aa0254902a4415208a902)) [(0x07a8218449a3596a34595028b9a2489506a6b5a45612313032410, (packedPaletteRows 14 0x1f800f4807a203d081e809128069015c121d6004a0274903a441d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08b127b427794694686a098a933849b07239b56211736032410, color 0x28395484b7a749789b1075bba574835939b5856011232032410, color 0x072847948234a09ab83b7a98289a76406b74956116a63032410, color 0x35862baba8a948462769095b40b526a88ab4576112353032410, color 0x413852aa52a467b83a5b6b98207b65a89867356016213032410, exclude, color 0x718903a6456594588a690a28207489653567a56419213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x697a80724153a6957b9a41589083b5046a2377644212321031690, (packedPaletteRows 15 0x36201b04174205a0254c00e4815202b8904412160496c8076105b01115010a40)) [(0x7ab5207b5761340583a646082794a280619548464612313832570, (packedPaletteRows 16 0x7c103e022a9003440aa025ca01640570c0b8485c2106090ac80b6204b082d8092a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1a5327678a469803b965506479b54391a884a7a234216012350, color 0x29835771a480795364586545a64b268a39a62b9034121021350, exclude, color 0x9655461693b4a528a4307867a98305a194a98b7013212823560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6a341781ba439b57975a05846592285ab7a25b87804121021340, (packedPaletteRows 16 0x6e005e042f010d4806a1015010e600728039014c48020a1302436203b0819500ca02)) [(0x52973143179420a3894b8067458b6b35978a85b76705121821340, (packedPaletteRows 14 0x1704158024a201501262415102b84224122e0897014a6402308294806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1347892a96902b38a978546b74683a4743ab786026121071390, exclude, color 0x2189366a9840a546b905846819563187b7458ab304212512390, exclude, color 0x10a88b45b7b46aa95362580978283567536a9b6302141912340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b1589791b042873a256269685b79156489165b5603732021430, (packedPaletteRows 17 0x158204a4055081e5011120b8824440820895024b80a5320298816c20a60252a0114814a02)) [(0x238b58974b6a754394a2665b938014786b9198b25601732021430, (packedPaletteRows 17 0x17a003a4055101e5015240190154501224150c0a8285412020895042b64043081d480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x13b742a9046ba55a288b9982a94783b573ab865205131031420, color 0x172a35583403a74b928a719ab898a27b8491565409231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91635072748428159a76485083b50961387b89477b12324036120, (packedPaletteRows 14 0x270213808aa102d012e405710268482c09199014c40a60252a029480aa02)) [(0x28568077694a3705bb3308149b8540621971a5424712623136580, (packedPaletteRows 17 0x138088a405510228415240a8a054301610950509824541116048ac80460242a0254812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x784507a6932657b962b4056b40b931652946838113132024970, color 0x0896a2689417056a1587a738583746903a56bb7415232032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b4799aa86b124931a6057464a5639427588765356081210183a0, (packedPaletteRows 18 0x2f80058082c015d100e8417404794044808e2413110988154302a120101446101b01215012a02)) [(0x481a92b7265597336b7058466ab13069487b86919705212412350, (packedPaletteRows 14 0x1304098084c013d20228807420a98054a02a481520238905b080d8090a02))] [exclude, exclude, exclude, exclude, color 0x0143a5977a836938817a0275357486a9b893156429521014320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a98479184a047b537a636309835690586a41ba95611252021430, (packedPaletteRows 9 0x58402c1024c01a220910278124320258416c04)) [(0xa895307231414568978a14b97092a0675a298627b714323063140, (packedPaletteRows 7 0x56402b020548059400c1115880cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x58407943521946167862580a97206398577a59a382141012340, exclude, exclude, color 0x36608782942085a77549495b154b7459b0ab49b112323013720, color 0x8b564773a402763b68209513a815806497b2aa7415632015430, color 0x06b274894239873475780359a6528b641946b65113267012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a397844a86059165938905ab47206a938437a585621215024310 (packedPaletteRows 13 0x178084a4055081e600720268903c441e209704828121b202d8416c04) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x0348365a6709178598b14a9872598a304a873562112a4042310, exclude, color 0x2998353a780a72158a70945648705398a87695641212a014320, exclude, color 0x8a67b3354298a9b890a6bb7a039475684175656146351013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0735467361296056549b934824a872b9410ab4879815123023750 (packedPaletteRows 14 0x2b004f4807a1045012a4043140a8815c2422109705018243409298414c04) [exclude, exclude, color 0x7a5107672689895a0a9854ba9845a06735467b4312123031620, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, color 0x08a112423607a869396a5659739a68409734a56247171031420, exclude, exclude, color 0x7b5346a8079b689a0ab9449a93a076b11247386211632021750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b7a06148739562495718a503ab9065b4378571a5642321031420, (packedPaletteRows 12 0xbe005d081a501310488813c301a121308478244410a60282c80)) [(0x7294b346908a3459b58a3082156608a19458259b5613162021430, (packedPaletteRows 16 0x7e003e201f080f8207c083e021f008f8022a102480ae220d104a8482320298816c20))] [color 0x8691a13624a359435805746ba736507879a3856204121821340, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x27b8074a96564379b13988037a3a89680a5459a15615262012430 (packedPaletteRows 11 0x5e800b2005880aa403d082e6015280b90134121a0853014) [exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x9a823742530456576864087169067835756a18a314212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa584167694a37610bb820485459027b14a97b5a89812363032a60 (packedPaletteRows 6 0xf080b4805a020c44062045090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x087423783b3ab53a140a79b85a48607ba657165215821014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a5970a9a571642b14305647869347560986749a4b32121015320 (packedPaletteRows 10 0x230113480aa10550116404f12098481c21220917024) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0575139624968b33746820b5ba126789054a8b479b12313052610 (packedPaletteRows 10 0x13080f300694024902a405510248604424120915042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8a78304653123607942980697597a5906a871654a411232521830,
    color 0x835619291a32704853a266208a78974638545836a405171971320,
    color 0x74a952623854698073a5780a935056941879874a6713212012430,
    color 0x1753816795a3298044a65a1726594876a25a87966503291021430,
    color 0x826593734a8075a6964a05717982a706458564824811323023610,
    color 0x72296873a6445374592974168495130927a13a98a601536051240,
    color 0x3a7345876062593a95682057548608a41792897a9711412024650,
    color 0x169463a78473a05685305846719508a6197a35988924212012340,
    color 0x8a405647925389aa24339a8073607981465984675611272021430,
    color 0x689171a3474930849a30785aa56308a756983a625624121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1288] treecertify1042_1288 (by decide +kernel)

private def treecertify1042_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9318a047a34b72695845b89a2876b183746673915602515013420, (packedPaletteRows 18 0x2780138209c0455200e810d20208a05c442a108f050160422c02d5004a40a5012240891816848)) [(0x287b9054983a41b8676439151b23aa47b257a5895601626023410, (packedPaletteRows 18 0xb00534808a0445012e600f20208a05441121813084482154090d900ec0815201a808d2114902)), (0x7316b847a2480a625b45ba9728761183746934b85602515013420, (packedPaletteRows 20 0x7c103e008e90074086940348082281111098815421260852c4096044ac0254806a0294a04a42250914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13967b39786b6a10554a897927688a368a37b45201525023b10, color 0x5028143768a567093b79a184653867a429b847a101562925310, exclude, exclude, color 0x4583aa91ba8073485925b217b971392b8397a65104275021340, exclude, exclude, exclude, color 0xa5981064683632a592738508470671489524874123145021630, exclude, exclude, exclude, color 0x793904852a715a946368bba837817345a8b9665202716013420, exclude, exclude, exclude, exclude, color 0x390b14a8146730598567442a8b6b739a7a8b6a6203121721340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0931445829b76a75015769a2876a9ba74303261bab12432034150, (packedPaletteRows 22 0x2301114089a023450122117104686044121a0897014864043100d8110b009540529015220a90884603224210a10842)) [(0x038a2b4887a51576025635b99a5787964b8297344612143013250, (packedPaletteRows 17 0x179000c081d202a6003240a9014c422e204d09018243c052d8112a0244844a408d1214848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18798637a153a29a53160294a6068457b679845425241021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x0782389436575a8044a76939a63269a87046551121251026430, exclude, exclude, color 0x46a7ba23573992106b0421347a0764582548796315162014530, color 0x0a45748a93b3281642710858b5797506b583a6a131242027340, exclude, exclude, exclude, exclude, exclude, color 0x34a98ba76b2a1270310a4b489606745887569692231b1018730, exclude, exclude, exclude, color 0x9a65437a9503612b620483489a04869a284a78b112532054130, exclude, exclude, exclude, color 0x0b3a795246b694a56209883a6ba935074518298112342013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b14a0757482a5836205497b87397a5910b84658911232024a30, (packedPaletteRows 15 0x1f001b0415300b8845440ae090d0246640330219808c9106484324119120c884)) [(0x9805a2403297ba9656507863a3b941657a0944657b13212412530, (packedPaletteRows 18 0x2380138108a40451022810340439405c902e2815108b8605c142e088cc04a58042a0212210884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x738869203b709b34a9654975b478076548495b4111232582130, color 0x08b7a64384b2a406a25a7931281738ab4048b56317616013420, exclude, exclude, color 0x78618322435340786290476a958b59128b4655b011234769130, exclude, color 0x378a45297b62698469b5aba1751059ab8645656014313013420, exclude, color 0xa10672064283948583456705971a07691258598214313537240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b781065396b69a714513a787a895a2b869987325401523023610, (packedPaletteRows 17 0x17c002c041d202e8817408aa0244c01a4813202088854211a0849024a60432c025500c902)) [(0x01a94687239b74a054589b72b2398374860a78395612515013420, (packedPaletteRows 16 0xbc040d021a600528068a034441a210d10278241c05299014c0835402280ad2206890)), (0x14927835a8769540b6b0574656897b643987486a3a22131018250, (packedPaletteRows 19 0xe080302154804a045d010a501324029015c41261815090a8424c1426084101496401a420d204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6375b04313982a98482a96b0465904763b8ba6977811242026310, (packedPaletteRows 17 0xba0019402c90164055110b8810c242e0853024a80a2b20158096b00a501224095120a884)) [(0xa3886043159727984b2596a046560a783917319a9711242026340, (packedPaletteRows 20 0xad0056402b04074804a0444809a108b050b8122c05159016c04b5802aa0194056910b4825a40ad120a884)), (0x9341a609578b27834a508b25465735890168b5a9b212142016340, (packedPaletteRows 16 0x9e0036402704138103a4034c012210f104688114109e048f014654032809d1206884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb59a30196a2685672049797a74b650a33a68445122151073620, exclude, exclude, exclude, exclude, color 0x354869a7593a7bab2a7644651076a34b674b992013152016350, exclude, exclude, exclude, exclude, color 0x79361089a742a076b264915465563b1aa35495b013272124370, exclude, color 0x2730186954a4a3a4794b6465635019bab69755a013252127340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a149628279672a9815874b45a60875a3699a7415603621014320, (packedPaletteRows 18 0xf4007880bc041e00ae811710808823c122d9008c0886025ac02d5016a0224845a412d2056884)) [(0x207b9854982539a26167046a475438b7056a43685013521614320, (packedPaletteRows 20 0xbd001602226017280b9205c80a22211108a8811c30261213084b6405302256010a80950152422d2086884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a2490a279573a15694746520847356a9a74656813821014320, exclude, exclude, exclude, exclude, color 0x3b58257a253180ab61407847b27643589a48770063121614320, exclude, color 0x854a24992a837516687a7259738046593956850013421614320, color 0x4872071a85498696267397a2a36497818149365102535031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4753813924680647a9bb903256943086547a27896712152051830, (packedPaletteRows 18 0x1302098027a403d02066015202b8880c422a20510c0b8485c14260497014a60452c0292214908)) [(0x7b3a82043a51a493869859409458b0865474b1575611232072130, (packedPaletteRows 14 0x1f800fa002c803e081f01174809a045d012a601520236044280a92816902)), (0x35b67204498947a3b8918950b63810865477a158a511232072430, (packedPaletteRows 13 0x59004a402d021a500d24069015c4226091304498212310198114902))] [exclude, exclude, exclude, exclude, exclude, color 0x9184206a698514765a430354a90756486789ab4313212082630, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3a47b242ba107836566a849b73a46547485ba85011232072130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x702902a4ba3319b651680a6847243896057a96b75b43121714320, (packedPaletteRows 15 0x3e082e900d40899405480a2221708488281c1095810ab0055012a4229208a902)) [(0x08273196a9228a95b47b20945b63ab0649565b7356134a1041320, (packedPaletteRows 16 0x8a40450222808f28079200c408e108504826045b0121480aa0284a05a42292092902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96b550725879831609b87426439670583b645a8243121014320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9ab8520a568624b405776293573840694376a61127131035820, exclude, color 0x9584b08639139647a406572b385480678759aba211231052430, color 0x08553baa7b2948736a90a465713950b63895bb71221720813a0, exclude, color 0x9152604698849a7b0758a35242a85096a4716b7316231021430, exclude, exclude, exclude, color 0x21485435609a485b07596a82ba80932683617a7316241021340, exclude, exclude, color 0x031498b368a65b65a0982ba14983a0b6b7a4356211525024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3721a857963059a56b06784739229805743a853b6411926023510, (packedPaletteRows 14 0x2f020940889805c4412211709048245c052d8116c04b5804280ad2116904)) [(0x96a5b83738924a04510459a729602954867b84a77411323023810, (packedPaletteRows 15 0x37002704138026a4044c016480b202b88114109d8114c046580328099220c902)), (0x6a445378b9685709a70689127560984726528b945b11323023410, (packedPaletteRows 14 0x1b80079006c0155202a8815408aa0224a02e12170848824130215404e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa2419b89a2394545b7a808239737486278b4a56011535032410, exclude, exclude, color 0x4128539a4354792a5b9b7a18307a9b4898ab656018312023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238b685695717a40391057467a4985074293849ba436121015360, (packedPaletteRows 9 0x5c00bd0016100b0111300b94043202d8116c04)) [(0x956a4b8279613790a61057468a254304952784787823121015360, (packedPaletteRows 17 0x138209c084e02228115300a9015c502e2217108b8821c212d9016c4066045b012d5006a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x647507ba6431683b598707854a108529469b484212313935270, exclude, exclude, color 0x6b750639a4204851a754873ba94727698092a431136b3026150, exclude, color 0x2a3448a37987657560749892a307491268b6a56113525024130, color 0x7695244b085392b94378a324b75b7896406748a113261061530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b467a8827b2094ba45730951a278054768589433b13123051420, (packedPaletteRows 17 0xda009c104e02229017408ba0234c01a500d240590114502a22151026640331019810ea02)) [(0x19a7349a958840a36b5067452785953b248326876806121421390, (packedPaletteRows 13 0x3880bc1015021e5009108488154242a1096c4076041aa02d4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b0834869779057a507466548b90b46849b6aa4225121618350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5271978948bb0342136a8927465035a769b8a3b9621415205a340, (packedPaletteRows 13 0x178405c014d202e880f30008823c40aa1217048882104052d5014a02)) [(0x3058670948b2a436152b7560465607938b11b789a913242127340, (packedPaletteRows 13 0x11a003c014d2026501711098485c1416048ac80a6202b0129480ca02)), (0x0277385a481624a03ba569b8465185b9760398ab9513142021340, (packedPaletteRows 13 0x17820aa403cc01e500d240790134501a180b090a84234109d9012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32452798b31039a579a407856469a7b1b7a366a015962142350, color 0x78800a46121394683b627a05a502b768b458a5a214313632410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147a8832a3b02a9b63969575894b496538a936585602141041320, (packedPaletteRows 18 0x71017804ba0254c00a5015202788414241e0901044b8125c051d900ec4056043b01215004a40)) [(0xa24688b758313b729b14ba927480ba74589374965603121014320, (packedPaletteRows 15 0x56802b10158209c0456008a9013408698034a022204f09008222b20155010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1743a5a32898469769b42b8708ab73648b67a56203121041320, exclude, color 0x285998a89b76256156ab62494a0b3859736ab0b303121a14320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b9078a257875b916685b04a8b694063857ab5735023121614320, (packedPaletteRows 16 0x3d000e080a9009408ba0204c0122113104888134241e091504298124c05258108c04)) [(0x375ba50492890361664b5a27b45084a3b59ab5688023121614320, (packedPaletteRows 13 0x38203c013d201e880f40449404c90260913042080a4b20218092a80))] [color 0x86950a13a92736a570b893b29897b8502a465b6213161024530, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6745371364b369a1024755ba974796a2589ba9a202131054630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6353571ba482460397048694876a70b4516a2a7b611532025130, (packedPaletteRows 14 0x27041144089201c4222180f08488224410a6048f014964013100d8112c04)) [(0x056314b87452a7906a2b5a9363b787b15a4804659813262021430, (packedPaletteRows 12 0x8a402d020e5003110188444242e0a0f024780a531025810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1878249b0937a556705849347b3b507289a9865422131031240, color 0x4560377b8432958a59204518745ba9304bab498112732017a50, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1396874436a9a05a805326261577a069b58b45915022713b13420, (packedPaletteRows 14 0x700978024a4044c01a40511408884444092180908498284c121e0492c08)) [(0x2910a574726562a16890517854934a680576a587b033421814320, (packedPaletteRows 13 0x58089a403d02268095300494054442a210708488283b202d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8940463278561a7195097821a01847966597856233425014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b853b76a293608428597a739ab9a78b15017465a611232027130 (packedPaletteRows 9 0x98206a402cc01a120d08448122310118108c04) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x29518a37873054654096a94162635981a38767a014527621340, color 0x4552078b7386b4a9084717a9364890b56b4959a116232032610, color 0x0b583747760a621a9b8a694b94a68370784a939211632024710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b76078294397853a2096a94a72a5463087895a65625141041320 (packedPaletteRows 11 0x5f00071017480ba205d022e8091202a8422410a19006c40) [color 0xa492328517968bb10674584b925470687986365305121714320, color 0x2ba045a6946873391098a75b87519046687b556138252021430, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9782340b349018a5745ab982289ab1854675ab796702313513420 (packedPaletteRows 8 0x9c105d201e8111202a8485c21020a15014) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x978836a589150216507466b92a0937a827ba9ba325121018350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07a693442a8148705b58a7922565b4a7960379ba6912513013420 (packedPaletteRows 6 0x23021111098840c11060851014) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x254a7098b31a52160945762b7398a05b4a8b3b0853121714320, color 0x0956b72838542aa74a17025683a067457138b56143621041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x89a52405943387a160ba656785b43768059ba4867023121614320 (packedPaletteRows 9 0x38208c082d2026811720228845c408e0849014) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2598ba07561932a16054688ba574386905737a85a043121714320 (packedPaletteRows 12 0x9d0016021a881330069204c80ae2817110b8825c409a090d042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x39248a7734802653aa798651568494059672a6546511231028730,
    color 0x4389067175aa0918654915377a892738460384a56521625023410,
    color 0xa77663998512a830732048a1654804a659745a795911252026310,
    color 0x1aa42978753387962618454295a73846059958a15603621014320,
    color 0x438254625a90a573876049a869260973158975a63912134014520,
    color 0x7a68914126557343625086a9468873592a4432895402191071360,
    color 0x8736604672a1583a20495773459589a4063498769513212024610,
    color 0x9778a3a2603426859a207524859406957a88637a6513141041320,
    color 0x47348938426a501851a768612577256a940a87945901323623410,
    color 0x57798439a9a13256180a67a574634867059169580823421614320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1312] treecertify1042_1312 (by decide +kernel)

private def treecertify1042_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x38947289752b01631a759b6762538a67459b45695604131012430, (packedPaletteRows 22 0xf80178028a404508228085300288814410a2053090a84254112e0852c80a6104b02216016a8075014248212056848)) [(0x3a76872989540153146ab5672a839498265952685604131012430, (packedPaletteRows 25 0x7c00aa4015022a808f30078905c441e210f104788144242e0a0ec8076103b022d6016a80b5205a80ad2416908b4815a30290916842)), (0x48b3501712987963b34956742854a97348567485a602121051320, (packedPaletteRows 16 0x8a101c80ae240f048b81253200d8416c08a58052a0254814a02a4905240a50912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x285a35766a947982103784a78673985a398a260110642123540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08b2685439716175923b0952b87602a4a4b2956394161012430, color 0x3495017a88764b47928ba783b95b6938624359b102132051470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789b51242647986b46560715a35970b6539349815b10232132470, (packedPaletteRows 24 0x7e0056022290114208a0445012e601720218844c302a0912c80360452c0295010a40550152442920508c0a4484214210908842)) [(0x35814b7995a620a146562074a641b0764587a5468b13132027530, (packedPaletteRows 22 0xf10078089a405cc01e4057120b88854422e209710298604c24261085042864043021d600e908a4814a14250912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x90a7b17a3179306ab350647642b93058b239a45265121621370, exclude, color 0x945a33b858a925623a493b68130654788ab6960110262128530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68274a9931508a52540263847506547875a1229113932064130, color 0x89b6257280a5ba54408a939468ba04365349664111232032b80, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23708934a497853b6a759a161546970615a944656a10232124730, (packedPaletteRows 22 0xb04174203a044cc02a501712098814430220a1104878225c092d900ac08b60242c021501691034845a412d1216884)) [(0x27908b34843537aa7496a1b915a8b50ba94174659b10232125430, (packedPaletteRows 23 0x16081b020f4807a042d012e601712068885c40a2180d090884234140e090b0146640330815810cc0464901a4219208c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3791587561429892a46097b87b64a69718465a4013232026130, color 0x6a880343975274724997865b9304b78961465ba110232128430, exclude, exclude, color 0x75806949a26374437804ab615428a26b7519586210353132740, color 0x29a078263579867359684a489617642a9046505310215412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x967308292a3714541a505648a847652496774a32b630121517380, (packedPaletteRows 22 0x2780138209c084e0227004d480898044482a2115048080a5b202d8410c08b5805aa02d4056920b48812422d2054890)) [(0x32789042a5841b76845419b672b84b673129a3685603575012340, (packedPaletteRows 18 0xf0405480a9400c90022217104a86054242a108304818215c092d8112a80a5015a48292056890)), (0x2a9b3540381914a6b480564741b98751b988a5799703212825340, (packedPaletteRows 19 0x16081a84154087a025cc02e481720258841c2106084d02466403302195006a02b490324429204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x2765480797389ab153564a94576945a738a944a032121018320, exclude, exclude, exclude, color 0x63827369158703456aa0b45b9a545046b94560a129231421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5349028bba878a26253a7159465037914a81b8a7791024214b350, (packedPaletteRows 20 0x5d0036080e9013280990134482e12170846812040529900cb0065403280a1240c91064823240991206884)) [(0x753986ab1574236b287064874658049356134618ab10252124370, (packedPaletteRows 16 0x7d005d08265013240990144410e205702496401b08216014920a4884a41292052890)), (0x953a776815742366283b0497465084935b6346198a10252124370, (packedPaletteRows 20 0x9e004e80270417810a98054a02a481520278905c441e210309018425c142d9016b00b5405a80ad2050884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a3a72b2356607479a065481745084378b591b0153212412360, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x95a04637568687b540827a1b284175a67b524b1120313243590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x543a90728758ba125b7981546531948ab78a9ab013242147350, color 0x1a23a0b749809585b29832b7471938a0b948a56324515013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01284295479b36a9583a86784a26a308574b37485617521014320, (packedPaletteRows 20 0xbc010d081a808724068825c408e1817042681213202d8416c08a6024ac02d5006a02b4904a42252092902)) [(0x28b63340a73b1987165564b5a87064953874987b9802121514320, (packedPaletteRows 25 0x58802c043d0802808d280692024808e2417108388154302a121508476405b08298116c0445803aa00d40549204484524129204c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2179487792385ab6a954a852305a897b5384765013921014320, exclude, exclude, exclude, exclude, color 0x13a928b6a763a3b96b7274ab0873496a94b7a56408121014320, exclude, color 0xa83506461a87939257189456430978a257a3289201461724360, exclude, color 0x2854976930a2861aa067a2b93064a89513b5665413921014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52b16748857904a6a75a204838417086547495a6b713132021530, (packedPaletteRows 13 0x78082a104c901e20530c098284c12260895014a6105b02254052902)) [(0x75619345b372386a298401896879b086547856749b10232421530, (packedPaletteRows 18 0x1f080f8205a402d082e5003202a8901c4212121502466105302296014a4095015244112114902))] [exclude, exclude, exclude, color 0x5277631a4b84a3b5406821b346068547984576a210132871530, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x24318b66a530487658875495a6377546b5a46a4011232072130, exclude, color 0x73654282b7936868a70548543b0765484b95aa9110232142630, exclude, exclude, exclude, exclude, color 0x4868225969787b91109735347107854697654a5310252162830, color 0x2a5014937443b6b92767052963b557688576978018132621430, color 0x48a91056742309562b72856b788b95709586707314132621430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5901b394658260ba486075b825942b09a567a5848711323623410, (packedPaletteRows 13 0x79009a1025011e4055120b88424210a0848c2095805280a52412902)) [(0x387ba14826540976b5706592a5b58b093a775498a912321031420, (packedPaletteRows 19 0x1e800f04078088a404508228117300b9403c808620490c0482234091d8114b0065203280912408904))] [exclude, exclude, color 0x258093593a6437a67b76a465b34a69101a69b80150242142350, exclude, exclude, exclude, exclude, color 0x0146b932a9985354b8850729aba0549b3581a67312421041320, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38652044797963b4980656a53854806798b7417211231052430, exclude, color 0x2149638792507338574897564a395867a7519650126a1041320, exclude, exclude, color 0x3ba814568405a7480678b57a4270a86575a9456213231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237801ab9535645297b342b416769b5a470a39480610612423510, (packedPaletteRows 23 0x46800b00534803a041d01226011280592054809e220f09068425c1216084d02486104302218094b0084904244212110904)) [(0x5824a13834b699856b9487a49b2706598b12759b0610323123540, (packedPaletteRows 18 0x2f02114087a02249006240310878820c409e108d050682434109e0484c04a5803a80ad210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x527a9313b94584b0789849b729785ba4a785206110323423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a6bb5186a8235975405846567a42046398774aa930121821350, (packedPaletteRows 14 0x710074202a023480a62417110b8845c4122090f042a61053012d5016a40)) [(0x7ab3465985a8197163a057464a79b50926378b7a2930121615340, (packedPaletteRows 15 0x25022a808728089205c8092211309048244410899016c2026045b01215008a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa50bb74376281862348a0837a1628759a146529013274164b30, exclude, exclude, exclude, color 0xa852b7389042745809a7b35a9787904ab54656b113231051430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218679a3b9554088a5b0574671a89b7a13843867a603212b12350, (packedPaletteRows 14 0xb101330039402480a6241311048812c122e089701496403aa0114806a02)) [(0x152637a9a654907387405846249688a3267b6795a703121821340, (packedPaletteRows 19 0xe202f004b4205a042d01265009240b9013c422e205309088425c10ad9016c2046045aa0254806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x068571a9412853986893a27a399453a034765a9120246346510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0348a76238997b46958ab971465587b13a015738b610242152340, (packedPaletteRows 16 0xd0016200e840f120a88854242a0a1304898224c109a048b01496101aa029480aa02)) [(0x034b926128376a4957358761465635a7910a75938a10242152340, (packedPaletteRows 13 0x1a009a105cc02e500f240b9013c121a0496c80b6105b0125500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04955b179323486b28826474659756407864ba6310512729310, color 0x836027524336974576978b45096b813571b98ba140212512340, exclude, color 0x238ba9a798abb476097844651048679a674b176510252142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19338722a750243a9b848bb54986483975a87ab95605171041320, (packedPaletteRows 17 0x3880bc0415202a840d404390154481e210d1042848342102088d024680a53200d8416a80)) [(0x8a4b997153a23084a7b54676289029364873b46a6705121821350, (packedPaletteRows 15 0xe202300554080a025ca02e480720248904c409e090504246042aa00d4812a02))] [exclude, exclude, exclude, color 0x286a7317a40983359846a946a7b682a9a879656304121021340, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01ab873964ab3529928428b9739a65b0a978356217461041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a50486893b46585796a21769aa583196b927510610342123540, (packedPaletteRows 19 0x5e100f0105420b9204c809e2209108a8825c301e120f050b8245c10aa048f014b6403b022d5016a02)) [(0x264a589b97331861597ba04b8750a35496858b4a7632121014320, (packedPaletteRows 14 0xb10058080c025d201a811530008825c302e108704296405b0229808aa80)), (0x5988a34635972b446047812b75910267859a9786b710323123640, (packedPaletteRows 13 0xba006c402e1017020b8024a1034a02a2043084a8214302295014a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3265096ba941472714b6045895ba64ba28069859a823131015230, (packedPaletteRows 13 0x78807c101e020a841728078904440ae180d0907812332015810ec04)) [(0x093515726848b6149186197078b6337405a28a47b422531035260, (packedPaletteRows 10 0x26900f4089a0244900620510426640530829810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x12506a9597a34836a498089a25038a219575856324616012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x279807638456b1358a4b904a25990a465b8b53985613127014320, (packedPaletteRows 16 0x2c8016202f004f4807a105c80aa2215090384234141a090d04218124320258416c08)) [(0x627a598325716418605748946b2739084568a645b803121417320, (packedPaletteRows 8 0x59801ca0162113048b6405b081d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38490a74590686a2a7385593811538901a5b965224616013240, color 0x07a5183a458193a74608594a2453708a784a365126216024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3875496640475729526089a8516106798459b482b513132021430 (packedPaletteRows 9 0x78088a105502164055108a82413081d8114c04) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x07911547ab92b58a0725b279384b9075a498565233141041320, color 0x8474ab37209412639705ab359758637159a78ab011242325840, exclude, exclude, color 0x37864176959b85057644892b20394168a168359120235432170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189a73a270259983540956275b8b540837a63987564a121014320, (packedPaletteRows 18 0x70803820bc025d010e500d202788814421a2049090b8425c11260497014b6405b081d8112c04)) [(0x167a82a39307693b674082b5478098354764839a5625151041320, (packedPaletteRows 13 0x3880bc04152026840d408490144482e210f090b8243b202d8412c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x43ba839a183290562b405746985b775b4381b8a35701212428390 (packedPaletteRows 13 0xd8204c042600aa900d4209a045c901a2401110a86054241e108d024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5a071937135b48a38578a5494652084b3a7639829b20121421350 (packedPaletteRows 9 0xd8027a405c901a404f0c088485c142e090d042) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x369204a8979182b81a9b047604ba37988736b56723421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x084824772ba1ab93aa79869ba82637b4890b93675613421014320 (packedPaletteRows 9 0x19000c204d021a808d08418280c109a0495014) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04869ab712b637948a78a72973948ab0a73b856213621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x084339b781759b178945b025b7868305b97ab7435626121014320 (packedPaletteRows 11 0x5600925015202389014422a204d084282454109a048d014) [exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5608a23238535768a317069a4978164a719586549710242142530,
    color 0xa67a0366539314814985074689457547038478a99822121015360,
    color 0x3a50a28249343789785851766456879a13076a390910242162340,
    color 0x489451a1a933258763484a8729423706985a98376506121021340,
    color 0x2aa63746397598a65056174859680715249725849410323123a60,
    color 0xa93840a2a654893480564782596643590a8576397612121015320,
    color 0x9a803467529437245a78616357a068a4719457185810232126430,
    color 0x805702a76718319a40584662594a4359087483a99632121415320,
    color 0x09715136926058a5450648952873240896767894a843121721350,
    color 0x3482993a52a67589770541a976807648539467a96513821014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1344 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 1344] treecertify1042_1344 (by decide +kernel)

private def treecertify1042_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x12748806ab346093753584937a6932171986aa9b5642515012430, (packedPaletteRows 18 0x2f1005480b940445022221110888815c30261217084082804111e0494c8076103b0229600a920)) [(0x7168904326245a7368b3985a39385742897564659510241012630, (packedPaletteRows 19 0x3e801f04154401a105490224041140b89054302a0915044b8125b40299014c20a6045ac0255016908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x413689833a420a549a597958782563758474a5621021a012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28ba7664539043879a139b5a59871749b546550016282126430, color 0x2a3803646435a4798975a8576798238a544a756110216012430, color 0x296405237a49a8546937a86237891695784a756310512012430, exclude, exclude, exclude, color 0x241a986394057488765a67995b7378b56445a56310232012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2197a084b4ba665839b58a957b3698b7546a45675610212012430, (packedPaletteRows 15 0x3e800b20058803a040d01125001140884234142a0846c8036101aa0114050902)) [(0x3156b093448297b8639a45b8a929aa82b4684ab55610615012430, (packedPaletteRows 20 0x3d001e081e880340469403c9002280f0c078283c111e0853024768013201d840eb00754012809d240e902)), (0x21974056a437868539a7489b6a3a7859a46ba6475610212012430, (packedPaletteRows 13 0x59002c405e008e8103404b90104502e0846c8096101aa015240a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x412690834a53348679387b9795a796518712a56210652012340, exclude, color 0x027734386ba14b6a88a4ba07531698740684756121625021430, color 0x3176b85442870483594aba7b67ba3ab885a6756210215012340, color 0x347a9467958bb15037893854a52397866b3875a120214024310, color 0x8297471313a9956286a382a46538450752893a5016412064310, color 0x296a838b39170254845754b47a8475965749ab5110323023910, exclude, exclude, exclude, exclude, color 0x41598762970a548876aa546249782a9593a6756310216012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2788a19364950475b468978aa31b63a4685654a95610212023410, (packedPaletteRows 15 0x3f000b040f4807a103d021e809120208a01c212e0490c0895805a80a52412908)) [(0x07483186a4b92a49b7549065ab83739b50a6a57b5612316023410, (packedPaletteRows 16 0x1a803d200a880f40489401490224043108384214120a084ac2055014248152110902)), (0x3247910a449b065bab78896797b6a685749b5679561a313023410, (packedPaletteRows 15 0x17000f20035002a2015080a810540418844424020a0104468122308094050920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8742059b63678b587a6791792b259846639b556410213032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x498393567a4a2806514ba3982b94238967ba556110625023140, color 0x2143789a45b62548975b760a3b17a7947a4b856015312023410, exclude, color 0x2386792b47a0b9a8a14b7a356874863b9b47656110a32032410, color 0x37986867a5302595445879a1b82839a6629a454110324023610, exclude, exclude, exclude, exclude, color 0x734b274b206a46a95967b831a9259a3ba94b756110236032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26537b94734a04796b8935a8139b1381b795645a56102b2021430, (packedPaletteRows 13 0x58402c10352022840d40808a054441e121102456405308158110a80)) [(0x23a67b9474b1084b3a8976a857938a616789a4a55610232021430, (packedPaletteRows 15 0x16100b04074801a0234a01a4041140b8905c442e2117104b6402b08158110a40)), (0x23864ba57b410367458a2796a2a713b1b86a44a95610732021430, (packedPaletteRows 13 0x7480b980348082281712098884c241e1090c8086202b08158112a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x971a804643524295a2793578635897ba893556a120341018240, color 0x4157206a8394943ba3a84a91598b36a85965856210261021430, color 0x6533a08998a5924737294267a465413685a8585110412026390, color 0x31784089a895537b4794a7192b3842579bb2a56210531021430, exclude, exclude, color 0x081463973597420a9769a7558216765a9425a65142313023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x316863997b50a838b75ab17528a90976b246579215231021630, exclude, exclude, exclude, exclude, exclude, color 0x291805473455b9a6478a6b797b3681764547856310232021430, exclude, color 0x2a07a1348867305a49b56746b29a9876237b9493801216213a0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a6979b947808ba463b4aa8b9485863179b71635610272021340, (packedPaletteRows 10 0xb08058203a1004502a121102436402b080d500aa02)) [(0x4198275465a3083a643a49ba89287963128a31855610265021340, (packedPaletteRows 16 0x7a803cc002280f12078883c411e205709098425c141d9016c4076103aa02d480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0317a492972845973a86580562a8586a0496a65132731012430, color 0x43718089836aa473992566a787951758a935656210246021340, color 0x341688b4a79253704b98a975a527589474b6856120213032410, exclude, exclude, exclude, color 0x3577b0a349a926446158765a6b2493a79a26765110395023410, exclude, exclude, exclude, exclude, exclude, color 0x269874a83b607358a3486ab544a997316aa9b56110272021340, color 0x21580878ba6a49567ba9618497765928a91365631024a021340, color 0x27a349a5404568397368579a673176286983a56110245021340, exclude, color 0x4735a9813b70234698943948778b7a8b682ba562101a9021340, color 0x377aa469214143807569882a95b5786a4825a65210613032410, exclude, color 0x2a7809514836a49532a8752457978a56a763865310142021340, color 0x236b8ba52076128a87697ba5a9759a3236754ba110238035610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21994b43637b0a8654458a51ab2697a892638a9b5610625023410, (packedPaletteRows 14 0xb00575001a400d02022817110788244241e088902436405b021d4808a02)) [(0x5921a309a3b689605145b69a7614b278546645a20810323423510, (packedPaletteRows 19 0x3e022a90114409a104d02268091240b8883c4222181508488283c12220856c8026043aa01d480ea02)), (0x93a180b46587240b5145a7b98219a528476b75a87b10423923510, (packedPaletteRows 15 0x1f001b10138023a801d2002600d280686034240a0854c806620330219480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69354562b8a31ab09847865ba746ab758978445120232037160, exclude, exclude, exclude, exclude, color 0x2b36064159a698b574578b18b132a2784689a54310425023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217836a5384a43969458b95a7593106795aa91485601262012430, (packedPaletteRows 16 0x2c405600868409240b88834421a2047090b8283c1212088ec8076105b02295016a02)) [(0x96875158a1430265469756742a74983967a349a8b730121021350, (packedPaletteRows 15 0x4e200b01154806a0454a01e40550c0a8484421120490c80861043022d5008a02)), (0x217a3954384683ba74ab63b7b58710b8756491a65601282012430, (packedPaletteRows 13 0x15a002c405e0226a00342099804c481a221310898822410a98412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x436a8a9984b38151b650267a9164ba697283956201545012340, exclude, exclude, color 0x255302a19a6726a494576a46799765437643887310121045320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1789843b23460713a5496762a9b5964a259833965620581012340, (packedPaletteRows 14 0x704178087a403d021e808114088844440ae091502486405b10298410c08)) [(0x247904876893b9563473baa9b18a1b713578936a5610242012340, (packedPaletteRows 15 0x16400b10178406a4025022e4801140684834212e089704218122b102d8414c08))] [exclude, exclude, exclude, exclude, color 0xb9135a7b40827a372582954457168ab953679564308b2021340, exclude, exclude, exclude, exclude, color 0x8329409b29544a137a7156a1367974a65962b56051732012430, exclude, exclude, color 0x264401387a957a979849b863817b895346a6856130212023410, exclude, color 0x1b56479276a3098549843469779a8b35a78a656032151012340, exclude, color 0x183a5b667257049383864ba2958b497a65b2556042171012430, color 0x297760958340146794548b56913232478685ba5130625823710, exclude, exclude, color 0xa07638b4541980356191476b84a773265897a8b250231612540, color 0x17893354704596b679825989b1278b7215ab356420616012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197b802345a90573638a358628369ab9614792485642175012430, (packedPaletteRows 12 0x1c100e0212900d42089805ca02e4051104082804111d900ec08)) [(0x2399086b63a5b4398a54a9867512848a2711485a5610236012430, (packedPaletteRows 16 0x7c045d100e811320208a03c422e1809084b8285c122e089704276803b201d8412c08)), (0x872b296845ba015363473a761793898467ba16b95640515012430, (packedPaletteRows 15 0x4620230411802298004500a220510828821440a61095042981213200d8404c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36754618b867403a2b356249a5b379868139b98190241021340, exclude, exclude, exclude, exclude, exclude, color 0x24793aba693084745751b581923284ab8947565110327023410, exclude, exclude, exclude, exclude, color 0x4580a4732859a34a7687265187966781639575621014a012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x241705a996ba8634a83437896798585ba16198675630212012430, (packedPaletteRows 14 0x138005900bc205d1012809724008a05c30261097050b8245c10ad8402c08)) [(0x7359248ab701b73649151b89a36988964a7685745620231012430, (packedPaletteRows 14 0x1f01074804a1055021a4041140288414412e109102446802b1029840ac08)), (0x4296734b3a0817641569a895978a385269ab185a5620731012430, (packedPaletteRows 15 0x26081300474802a04348082280f120788244212e085102436805b102d8416c08))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x3029187463463054ab556477b4a8ab8385a39a6210126821340, exclude, exclude, exclude, color 0x43b7a189508423792765b8a6b52a78646754a56130281021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b7ba923b04982aa745497b1a78585317958a736510124041320, (packedPaletteRows 17 0x138803c101502228093280590104502e2417108b8825c40a210910246640331019840cc08)) [(0x17598aa7b404163939466935b397826457b4875a56202a1012430, (packedPaletteRows 18 0x2b1003820bc040e00a2a00742099010450222411110b88444411a1205084b8245b20158406c08))] [exclude, exclude, exclude, exclude, exclude, color 0x8695374b3a38249a249986026a1bb068a54650a101239126430, color 0x2177486954841a39b3530758569796b4a457656031262012430, exclude, color 0x83792a426549163b514797a59b64075819b5a56031262012430, exclude, exclude, color 0x23180ba5b847947a57a8bab91557640b9357a65149212023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2840793a876257938496aa126939578158743651a0124014320, exclude, exclude, exclude, exclude, exclude, color 0xb23634707a4532a74a7687851b4085635319285101452621370, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14742b9883b50953646a35a37b3a19a428bb527a5620616012430, (packedPaletteRows 12 0x7d0046200700514804a103c902e404114028884424261093024)) [(0x1328045683a4b79536497a6278a717482a6957b45620139012430, (packedPaletteRows 13 0x3a00bc200e08229017440b9201480822813102b8605c142e0917044)), (0x276503694b8319378ab7458a6b375a5b7469ab465610212012430, (packedPaletteRows 9 0x59002c405d082a808928008a00c11060855024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2735b7498a620b9635a596311358a4b2986691a756102b7012430, (packedPaletteRows 11 0x46200b010f480894004502e211710288482421120889024)) [(0x743bb825843603914aa72a96698351a978592a675610b82012430, (packedPaletteRows 10 0x1f400f8086a042501264041140b8905c422e2085090)), (0x784b02693952134ab8ba98b668b39294658a48575610231012430, (packedPaletteRows 11 0x3e801f200f8807c0456008e900928008a00c14060857024))] [exclude, exclude, exclude, color 0xa7b402372396743a56998765643564b74b159591102520123a0, exclude, exclude, exclude, color 0x8356034746a798a49a692297159a57467a28665120513023410, exclude, exclude, exclude, color 0x18739563762083a25a7892a786543a78964ab65420151014320, exclude, exclude, exclude, color 0x13504b82a4997266583759817b79ab14ab798564206a6013420, exclude, color 0x25584349a6a0937457651963a51a7846a349887010232612450, exclude, exclude, exclude, exclude, color 0x765171348869305ab56742468ab5a62342b579b380121021380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x132703756594a683491b8621b82979b2857728495640531012430, (packedPaletteRows 13 0x178081c0135200e811524008a054301a1095050a82454112a0849024)) [(0x1627703ba5290893b314386789765985b6a486215642951012430, (packedPaletteRows 14 0x2b1017820aa4035082a500920278903c411e20550c0a8480414020893024)), (0x92120546346774a54ab86281b19388a9261ab8795630535012430, (packedPaletteRows 12 0x9d004e202704054088a020c8082281710878283c121e0889024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6ab5073936590a84736514739b2a7476528247168a10521421630, (packedPaletteRows 10 0xb00554209a045501026007280b9205c80960909024)) [(0x62a5089b368b0974576a147372b3547652894816ba10521421630, (packedPaletteRows 11 0x4e00a28801300394054902a404b12088604414220909024)), (0x594904533562a8b4876916732ab87b2a65478619ab10421021530, (packedPaletteRows 12 0x6c202e081700514209a044d011e404114078815c211a0911024))] [exclude, color 0x07483286256495897b4509ba967389b4064b965131232012430, color 0x42a0834b35752146ab5507615a699a64b647878012313623410, exclude, exclude, exclude, color 0x635301949a72b86497364946757b239ab27a32b1a0521051360, exclude, exclude, color 0x4b965432852970a386b1a966782b7b42a341879810251061450, color 0x276b395380784b94567847a456938a5bb916356110292021340, color 0x79b453746a8756386597163a893845075a91b1b012431024560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x276191467a035a46856744875989a62739a789a030121821340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x482b04687337ba95924378b6b9568a65427156745610251021430, (packedPaletteRows 11 0x1e100e88114208a0204502e2115104a8421c140e0913024)) [(0x2717048426a065934516927838951b48579698745631532012430, (packedPaletteRows 20 0xac201600a290154407a103d022e809524019015450022201104a8604c242e1095050a82454112a0857024)), (0x2639b8754b083476ab9483199386b4298a6146525610b21021430, (packedPaletteRows 11 0x3e202b04058087a4055080e5001140a8905c411e120f084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b63aa71b2584934835806b3926a96b40a28656141525021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05873243842b51a4903ba98b97971a895aba9b756531242012340, (packedPaletteRows 8 0xba402d021e5003240a9015c44221203042)) [(0x2375b045289b7a84963a877951416b5936796a8b6510248012340, (packedPaletteRows 14 0xf8017a002c4016022e9015440590104502e21150c0884854142a0917042)), (0x4733902478724a15b936b82b685893686b79b8546510152012430, (packedPaletteRows 11 0x56102f00554407a045490022817110a86054142a0915042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4a65a02532849987a37398395491376816a545646710212012a30,
    shareMany (0x285394862934841736ba3560751ba98ba28a71b95601246012340, (packedPaletteRows 10 0xb010f8027a804d201e840f40839013c4812210f090)) [(0x2a4b870393984396a517b495b86a18b6b79851645601232012430, (packedPaletteRows 14 0x138017a002c8016201ea015480aa103cc012501720248903c441e210f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x9738602472a5308a64371a4879465a93658581936511252012340,
    color 0x3927a20a848564197a17363989653549768a61486501752012430,
    shareMany (0x73841a3479b6062ab4829695a75a193a894249156510632021430, (packedPaletteRows 10 0x1f8017a007c103e021f004b408b90104502a2415102)) [(0x248760931b59a4235783b6386b516a99b8497b466510152021430, (packedPaletteRows 9 0x158402c101600aa8817420798054902e4041140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x872390a45b6a178235a13b29249766a97b59376a5640161014320, (packedPaletteRows 10 0x2340119008c10460223004f420ba045c80822817120)) [(0x34872a195438076b4596a86a295b88b36255b6736510241021340, (packedPaletteRows 12 0x3d0056400f04178024a045d012a601724008a054422a2095102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42561794a25a906637864ab92776438a87493ba310521051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x04798819543a267029a4569a3a17878a546a64396513212023410,
    color 0x986a30a9475102384a2a935837381597469584566511262021430,
    color 0x243815a637850973415a986745a859226837693a9410127026350,
    color 0x9a3360854718024a362a79865746575a386581796511242021340,
    color 0x21978a36874a30a459652452a358747968a945765601832021430,
    color 0x24a91735598306174a463968a328587a425784696510526023410,
    color 0x17258789493634a5945aa57836a27294a678a4696500131012430,
    shareMany (0x1328a94b83b407653a94864528659847a25b3b7956201a1012340, (packedPaletteRows 5 0x159001c200e082e900f404)) [(0x231aa9456387047b359ba682a175b89457ba17b85610636012430, (packedPaletteRows 6 0xb8005880bc101602268407408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x172807346592946a4a592a37a31588a241794a855630616012430,
    color 0x2a768307456580935924957a316a773164848a620a10132921450,
    color 0x07398a4a57174693a1848360362585908a7948756522151012430,
    share 0x7a420845395b149638a1b99a2b5b82aba7583a656520181012340 (packedPaletteRows 6 0x1f400f9007c403e081f010f802),
    share 0x3468017b49b59253a75768a91b5647a568b2a7368610842021340 (packedPaletteRows 3 0x1e200f0417802),
    share 0x7362268b8945457906459ab85a6733542b6b849aa110238032470 (packedPaletteRows 3 0x3e801f1017802),
    color 0x217a03244586819a69478a26a768519574a948675630532012430,
    color 0x2a04867536596704a84941733784292a5836183a7510521321640,
    color 0x741a8643683054a9a985805691a37079a16567486522135012430,
    color 0x8449a23525a8367a046397063957198968714645781a212012430,
    color 0x248a763137a9439608a579056264568a1739278a5819142021340,
    share 0x4368396a729b5a190354b7649672b285476a75b68510231012a30 (packedPaletteRows 0 0x0),
    color 0x9a376278254a1453a93483761389a450678781a95601252012430,
    share 0x8a485b974525760367b33674b25499286a4793a8a410121021850 (packedPaletteRows 0 0x0),
    color 0x87631a1a94243958a964937638a674576087519a5601252021430,
    share 0x81924728a60465a747536b53a938b19548675a615630212012430 (packedPaletteRows 0 0x0),
    share 0x4802437932a37986875a39ab2a8656a7849947515610261012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2068] treecertify1042_2068 (by decide +kernel)

private def treecertify1042_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa365263482b790b49678a1708a89ab3b92a864659814231012430, (packedPaletteRows 13 0xba003a402ca016480d120688404112e028ac8056045aa001220a890)) [(0x50327a4501648485697a1b83728a29797850a3a76012646123540, (packedPaletteRows 16 0xbc084d010a4055140b8880c2406109705048244c052da006c8036045ac02d5008908)), (0x8b607734a9ba3456276191502834759a9b6072565012341213640, (packedPaletteRows 19 0x47002340119008c4046022e8817420ba044ca01e240f10248604c242a0895014a64052c02d500a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082a34867b742756ba6b5293509a213068735ba45614185013420, (packedPaletteRows 17 0x15a00bc4045201e881140849804c422e121708428283c109d9006a80b5014a44212052890)) [(0xa6750943731a610a694b806547b8a250748794b38b23121925360, (packedPaletteRows 17 0xba00ac08560092840d4082a021ca016404314098904c44262113104468042a021404a910)), (0x4ab576814165a34b08897702b997a065478b56922912313036410, (packedPaletteRows 16 0xae002600aa8811420aa022c901a220d108b8813c2421a010b0075403a80a1204c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x260143527985b4362ab85604789aa46847698b9013125815320, exclude, exclude, exclude, color 0x04a273914378857ab651a4089b72056895a8468124393023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3974902a5286a13b84b47895751396849a7a47b55601232012430, (packedPaletteRows 15 0x1e202b0053420192004411e090d0441821340529a00ec80560442a0254056902)) [(0x1a7283059924b01478b6862789ba572659b457b65634951012430, (packedPaletteRows 20 0xae000e008ea015480aa205508228115404398014808e24071084881342402088ec08a5404280a92116902)), (0x167284087b54309456ab3927392687592a6826b75634151012430, (packedPaletteRows 18 0x2f100d4203a045ca02a2409102b8604c242e1081044a68053201d8114b0085405280a92114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72349a1885a1543073943b4839075468a8b711b9215a2028730, exclude, color 0x10a873707526638a84564625a4439a573458a98206121417320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65847a319846207a49768065359761305879a153b914232021460, (packedPaletteRows 18 0xb08155005a1044a0124055120a88854422a2096d00b62043022d6016a4075015a502d2116902)) [(0x7abb550491579a681487a065269873826074367b6924131032450, (packedPaletteRows 17 0x154802a041d012e601728049012c481621130c098281c11260856d00b6044290052810908)), (0x580971940a9838247573a260b453a0754686a2894b32151a21730, (packedPaletteRows 12 0x1c802e00a2841140839203480ae2115084b82433021d4052908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x345828a49b7703b9429703aa975868052779556114251021430, exclude, exclude, exclude, exclude, color 0x31625a575469a8367389b97825428760ab467780213a3012650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3447103579892a3a5809626ab5964a0558a6465812231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a45817549b3297646a739a0ba1353704ab896b46512219023410, (packedPaletteRows 13 0x178083a022ca00a480b20288813c240a0911042858032809d210e902)) [(0x013746879b869b24a5b390a52561749a70b5783a8612213023410, (packedPaletteRows 17 0x154204a025ca016404d140689034441a208b10238482421260913042a6042280a1220a908)), (0x0a7591348964257049a38659ba158789a6086a746512213023410, (packedPaletteRows 16 0xbc0455102e810524059015c420e120f08428243c050da00ec08b5803280ad2206902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x762b014393a806889a065474a869407898473a9213121724360, exclude, color 0x0937418468b5a95a7b903561a7459608b723465212613023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4635049b605275963795b2b75971b46886734a9112243023150, exclude, exclude, exclude, exclude, color 0x3554602a603b9b749a15826481785460a91b448121623035b20, color 0x7459289671346b852a958687a9854a2746a75a5001160217492, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87ba4349961349825bb3a13650279830574685b76a12271021430, (packedPaletteRows 14 0x2340118807a4054a02a480b202b8900441261213084482133202d810ca80)) [(0x08a15a373968739204b49564182815a958a6b4656412234021930, (packedPaletteRows 18 0x1f08018107a2045082a6015120a8883c3016120f05078243c111e084ec80b6203b02155016a40)), (0x86b375099a1b2978a373ba6350b39610a76b94651015212526430, (packedPaletteRows 12 0x8e0046200b08118108c04248096210904246402310115008a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7149b6ab9838327398a39602a73b05746864a86412271021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b273a38147589460358b285a74659578a037a626516142021340, (packedPaletteRows 17 0x17c00aa805d202e88174089a020ca02a24131041842441222085301496205aa0254814a02)) [(0x387260396ab719a54845690537a9256890bb54767b12213023610, (packedPaletteRows 13 0x11c003c010d10128411408b9015c4086180b084b8212320295008a02)), (0xb6415978782323860a43a076458b430b618a6b595a29127917320, (packedPaletteRows 11 0xe802f10178400c0835081a811520248904c440e208aa80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0281345684977420a63aa9815ba813607589356912645021340, exclude, color 0x9742b03538940198545639ba621846b0856b456612213023890, exclude, color 0x64324087ab839a156b1956059285a9479854bab112236028410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84263962273519a73ba57768b59a207596a34ab55601194014320, (packedPaletteRows 16 0x8e0046802310118088c01254012901740819203480a6204509018240411298814a02)) [(0x5a673984b95a149b36845372673a80764584257a2a01162017530, (packedPaletteRows 18 0x2f1017480aa10550126600324098904c4226209310238485c21060901044b6041aa02d4810a02)), (0x956b74a98a35148a362b53726347b076458754b9ab01162017530, (packedPaletteRows 12 0x9e00462027010542089400c900a240304808221320218810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a459783b237378a8560754696245402698654922803121614370, (packedPaletteRows 17 0x15c00bc4055402e90154209a04550116500f12078845c302e121708438215b02255014a02)) [(0x18046370279b9ba856905647b4285745608a87466b23121514320, (packedPaletteRows 14 0x2b00475008a101cc026481710838814c1426091304498214b20298110a02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb67155678238a96a340674554ba105282a4b342301127817360, exclude, color 0x1693a359278829a4a9560564a7057468a746378243171015320, exclude, color 0x45a7276723434596b4098519b15ab93a7469ba3101232012750, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7448123a1b57367a06548b5876804627329642b503121681350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x275407433896603594968a4b5119857b1a78086b5613272012340, (packedPaletteRows 12 0x2c8016202b0217404a8485c211a0a0d04868225320298814c08)) [(0x2854974338961035646abb405aa96870b57867ab5613272012340, (packedPaletteRows 18 0xb2005880bc08560206881142099804c5026241311098824c40ae120305018240c111da00ac08)), (0x265497433896a038648abb4051197ab0857967855613272012340, (packedPaletteRows 19 0x16400b1015840bc083508068113300a9204c48262213102a8605c242a0a1504478215c052d900ac08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a5736b69ba209345b379801674b0197a53a756112246021340, exclude, exclude, exclude, exclude, color 0x549206748832b15b750846a365b7a382077a667121134034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073649579843180a32aa58b3b4a378927b4274655621195014230, (packedPaletteRows 11 0x6042f010f420ba0434a02e21130c0182454052da014c08)) [(0x073b2859a42596031b749a8b378ba896b5065a425612134014230, (packedPaletteRows 14 0x2b100f4807a203d010a600d20238844c302a109304888224c108da008c80)), (0x582714ba97534938ba706547a978b2401683ab926813125025370, (packedPaletteRows 13 0x18105c01450826500312018844c2426108105048242410ada004c08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0418879643556397853901893a67254807564a7126241021530, color 0x38954b9a83b4502b4a057461ba5709387a38990217124718350, exclude, color 0x2461986875a520169a067a83190754689584a74331142028530, exclude, color 0x8693438b72a087a90654712875a709484a76390213126416320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x729104a7b662358935bab9408a7219b67a5456375631124014320, (packedPaletteRows 12 0xc803e042301054808a0404412e18150906828341211a012c08)) [(0xb239a06b5a759a12859075466174b3471084a7231962135034260, (packedPaletteRows 13 0x17c00bc082600a28409202889054442a211510478604340218806c08)), (0x0431872575b86a032a63948565b31a8b670948a25621174014230, (packedPaletteRows 14 0x2f0809480b9204c80a2241110898815c302a1097050982154051da016c08))] [exclude, exclude, exclude, reject 0, exclude, color 0x5481b9288b35a07a97075469b3a1a3587a569362211370182b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3147a7b457843b93204655826a602718a15869b025313612740, exclude, exclude, color 0x0a58382379805b69495a61346a6819409467256212135041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79b83568791024a3ba806745538b92095684a568a521137617230, (packedPaletteRows 12 0x9e0026008ea0134201920044412204508418245b202d8806c08)) [(0xb3819474266a75032a880a59a75310958b7458725621134014230, (packedPaletteRows 17 0x7c00bc405e042f01178026a203ca01a281312098844c409a0a0d04868223410a18810c08)), (0x4569a232a6183b97b78076452a954647508897ba7503121816320, (packedPaletteRows 10 0x708098025a101ca02a2415110a88214122d900cc08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2938649b4415b38ba96503b68a081627586b9a5104235126430, color 0x0236495b4947581b3876097862a703697238b56114525023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86335462917b893a87542709b782704b6856402201135415630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a40758693248a13bb8a702a51692b9408859465621135012430, (packedPaletteRows 11 0x56801a90094409a1034a02a4057120684834211e0a0f014)) [(0x08974562a37471ab3813739b50685250b67b25a456b4161012430, (packedPaletteRows 13 0x158804a8045080a809330099404c9026405509028423c121e0845014)), (0x098b4273a8427164931b83907b6a82ab608b715a5634267012430, (packedPaletteRows 9 0x158809a400d0826809528089013442122055090))] [reject 0, exclude, color 0x3ab2403665797b1a3769297b41595b2a9832556041157012340, exclude, exclude, exclude, exclude, color 0x098a4913749254027b3b7585a97358b0a358765184212023410, exclude, color 0x472384669570731a48a5a09251786a9795a2656321145012340, exclude, color 0x4295748387aa0143978a2b8b578ab4571972b56031532012430, exclude, color 0x396573449a84613a787026816a84a25928a5756021137012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03629854732a180689729657b783a47a890a572b5641135012430, (packedPaletteRows 11 0x5e022b005740899800c901a405310898812421060905014)) [(0x234a98a7b472036874569054a7549862957156375613281012340, (packedPaletteRows 14 0x2f10058089a801d20228093300b9404c482620570c068485c212a0901044)), (0x08b228b3349871a59a7490a21725ba59b08657485631154014320, (packedPaletteRows 11 0x5e80228411408690114481a204f0c038423c141e088d042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0643826845b2ab6a94190a597854a906b52a856312381013240, exclude, exclude, exclude, color 0xb814926236589a9b520749a381075468689a747351132012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05377538a226419596b68470b47281804738341b4912256063150, (packedPaletteRows 9 0x178089a102d020e500f120788154302a1215084)) [(0x0b87a6345a2579164691807493a5869780a74683391225102a650, (packedPaletteRows 9 0x15900ba805d10128417408ba0214902a2045048)), (0x082756b143153408b799836a749a2348a9763847a912256026150, (packedPaletteRows 8 0xc082d4022841140858842424060883042))] [reject 0, exclude, exclude, exclude, color 0x472b65433583ab4a5861787ba2580673136759a012241021540, exclude, exclude, exclude, exclude, color 0x0847648296592a8a5b789409472bb74a53a71b9112265057160, exclude, color 0x094765253358602749847b47398376402384a69112651081250, exclude, color 0x756ba94455673a472036494a611057983192ab6023712312540, color 0x536a0954718a463984093628a219647508487732125130254a0, exclude, exclude, color 0x077658415a8b2a4898064548a9491a0763147b9212256076150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb739a5538a6234918a4067454a2182436089786a1401127627350, (packedPaletteRows 12 0xbd002e202f0817810bc045e00969007202889054442a208d048)) [(0x93a8142a57834b9646565740548a707b9a8b69857b21132032940, (packedPaletteRows 11 0x1d020e8083300a9010c501a2203108088244300a120d014)), (0x5a6793b279819463184067454968a742508348522803121517360, (packedPaletteRows 13 0x178805c0455202a841540469404c48262213104988144302e1217084))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x631732784a872098a54a99a063596320569784658512251016430,
    color 0x16235704a97364813aa782a95748529a528892655603147012340,
    color 0x6247380a9429697a389560a275564587a0637856a811142012340,
    color 0x21a48302775369518a564659a396464987a849a69701732012830,
    color 0x648893491354017a86a1720684752a960579a6525712353023140,
    color 0x9357440256a313698759aa906843a07645882a74a721162012530,
    color 0x027485387a39945aa698467096a4879082a326176511523023140,
    color 0x37654097495807a231615914a6283a5a467805648a12231029730,
    color 0x52694a36318747031689460745a2798452878a59190312152a360,
    color 0x0513743989414278a3267980a66a5a965017a6596513242021340,
    color 0x56298375349706319a45608417845a40576794a88a21132012930,
    color 0x0a126365659784710a539a85584927841904a8769712243023150,
    color 0x2483a358853712491a4507469472570a238a65976709121918340,
    color 0x93430827876940865aa732a9416514779a5302695611582012340,
    color 0x18792045743a2a8659a986204a69705791aa64396533178014320,
    color 0x53a8076a45267913783805646249842870a9374aa911125025760,
    color 0x862394473990a138a570a827159a2370a5974a565621164014320,
    color 0x065a2496825339840747578a969748176a0a19356513212012340,
    color 0x067528344256314809a865a18745697a1508719a6913292072340,
    color 0x78a4032949a510634879256a5648989a3702a7656531182012340,
    color 0x0715a42973461289896480569a835657809298575632134014230,
    color 0x6950954337375204a717865124a784386a0816a90a12241826370,
    color 0x3798a4659710458a46552086a6537086497746938921132012450,
    share 0xb72330158b5706487353b65a19498627694a06459412241021730 (packedPaletteRows 0 0x0),
    color 0x25963078679a4817525647a24049a0a6598842a6a912313013670,
    color 0x358792a4238671490a673895a96531965874857656042a2012430,
    color 0x9a216437a8247825745370644568118a7658369a56021a3013240,
    color 0xa62740233a357612698086797459854790a938a4891215105a260,
    color 0x2a4736528919582767935460a84737954a8945868603121014920,
    color 0x6370a43596195832928576408a7940427684675aa421135017230,
    color 0x85274949373a640567890a27a49680a5896726315613512012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2084] treecertify1042_2084 (by decide +kernel)

private def treecertify1042_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x98ab8234a397439681675a504b6458a0675487495b21231012930, (packedPaletteRows 12 0x9c100d080a6017280b90114422a1201044a80a3b08012206908)) [(0x36b2770349788452a561a1a850a5963059647465b921231017430, (packedPaletteRows 15 0x352022881540899403c421e20530c098484412220896d0086104302116010910))] [exclude, exclude, color 0xba98a2361b7315a96875960936b707564849756128231082a30, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x3084b193a9a790b88725475ba783560748794a0215132521930, exclude, exclude, exclude, color 0x81337284a78265397a56b5730564a7a8b64656b041212014830, exclude, color 0x45386917a4909a3b1576014382b776084562a97221831082630, color 0x839673644799018b540473656294280765a8b70112123523840, color 0x815a79246453685481207144b96737856b7b5b6021631032540, exclude, color 0x0274189a78bab493455a037ab3788b40a947665312182021430, exclude, exclude, color 0xb368769a37b2803a156259084a7b85564747b8a021231517630, exclude, exclude, exclude, exclude, color 0x6a107b5469075a257609ab64b913760845a49b4312132521730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x512362097a7806482793a65a9a86747a36580851b813421041320, (packedPaletteRows 16 0x5e002e0817010980439401442260909024b6805b08098116c04b5805a482d2116904)) [(0x0724825a3857a169239b15b06a98494803b5a156b613421048320, (packedPaletteRows 17 0xfc007a803d100e840d4087a0254900a21150c098422c14260296c2026043a4815210e904)), (0x4583602372b812456a7199ba8596b70683945651b913421048320, (packedPaletteRows 19 0x560813010b4805a103d0102281512008883c211e0895024780a53401d8414c08a60252c0092114904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x452360879a8074267539869296586893b5405b7113421041320, color 0x3a48678446b62709287a0ba1592801ab467a6b9921313013420, exclude, exclude, exclude, exclude, color 0x95b7401537402685a8676b486397724369506b4213931021580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x675599628237340a61a9b04158b8a39a892674652b01234145630, (packedPaletteRows 15 0x3f001ea00f4407a103d02225013110988154212e0903024a80a1b2015810ea80)) [(0x315729648a350a83ba84b5619424ba6b8426a4656901231025830, (packedPaletteRows 19 0x3e800f01135001a400d081e600f28079203c80a6281312098844c40820a0b01476403b08158114a80)), (0x2193797453b803524754868b97b4839a578944658a0121201b530, (packedPaletteRows 18 0xb10058206c085e020681034049980344426204d090a84204142a0895024680a332019840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0461758463959730ab456a8946324253718908b37912126021540, (packedPaletteRows 16 0xbc1056042e841324089012c502e241511058814c122e0495014b640530829808ea80)) [(0x03567978b3242894a841518670a677640839545a5921921016320, (packedPaletteRows 15 0x5e200ea0174803a1055021a500d202b8605c242e108f02456405308298086a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x065368391384180b942a2745354a8b5a30ab6b9412912025810, exclude, color 0x62784a697381457a3b92582456193058749a55a012162041360, exclude, exclude, exclude, exclude, color 0x21968598a735378b756b3079a9b67859ab456ab031212012530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87a54396bb3a682b58601755b714875069465a6031232124830, color 0x05863945317475087468a876168975461091619212323023580, exclude, exclude, color 0x54170536b8489732749875446589361b50758a6213162021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27b853a9639405b479a6bb56a91731746ba594655601212012430, (packedPaletteRows 15 0x46800b10075007a101cc022501124089011c48020886c8086104302118086a80)) [(0x719280798264347a9ba35a5095a866052a8494565631261012430, (packedPaletteRows 18 0x1f100f8207c043e0122900342039205c481220470c088481c122e0496c8096105b022d8088a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4632898337b45b621975875248809763b5a5b56021461014320, color 0x359600455a9a3478762a270841367065484a99a112632721530, exclude, exclude, exclude, color 0x36417a8753a054389814a698296a9846a146556201235012430, color 0x6152aa45283a376973418144780762458946598301251072630, exclude, color 0x372485315a79a39a6854769875073a2856a5b8b206121061390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62480b7639a578a02460a9469715b180469575b8ab21313913820, (packedPaletteRows 11 0x1e201b01175002a0444a01e4817110b8823c3011810aa80)) [(0x39876a75b7181b4854554069294b6052947686b48b12323023710, (packedPaletteRows 22 0xf1001804aa804d2026841530019203c80aa2815110a88454411a2057090b8420c14060901044a6404302298094a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06896b453762470845375b6752898745609b3ab121813013420, exclude, exclude, color 0x358757a948546b4660471264b518206759a687b012323123840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61b532878a03246286a9507aa376b70592846465ba41231015430, (packedPaletteRows 11 0x4e041f008342088484c141e088f024b6804b081d8116c04)) [(0x0968a540755836b3417182a0632b727038a5b4b8b921361a12560, (packedPaletteRows 15 0x564026a00f4809a204d0826811340459202480aa2415108a8813c242d840ec04)), (0xb3902704875a734648ba8950951a81a489b574657031212512430, (packedPaletteRows 15 0x5f000b200d820bc085e020e84074086890542426090d02466804b0819810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x71b039a278570b943b608a4a2843807a6b46556231215412730, exclude, color 0x09648906540578b127468a573b3187469068ab4132352a23150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7053a95437284368241938a018ab9697485a1465ba01252127430, (packedPaletteRows 14 0x1f020f8086c0205012a280d104a8814c241a048d014b6403308158116c04)) [(0x2873145367a05b8b5366871374b360658b4194659b01242127530, (packedPaletteRows 16 0x2c105510228411408a92054500621150c0a82854122a088101496404b0825810ec04)), (0x7ab3675497254381384981b08a6b9054916a7465b601252127430, (packedPaletteRows 13 0x138107c0455402a90154400a021ca01a240d11088844b200d8416c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x907573498620838265206743a849650748469a8115132421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0137a975b36ab88a4669037a873525b4a078556421251012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a743829628a47603b54a295488714516798a9375631612012340, (packedPaletteRows 7 0x5e08030215440ba1055020e2417024)) [(0x09723869b4836584785474905117b292a6038a155613265012340, (packedPaletteRows 10 0x2f10075009a404d082e500f202b8605c240a108d048)), (0x3727846015b8035a66297b81499a8b75972b6465a901234124530, (packedPaletteRows 12 0x3c801e201b04178103c04445022241110488810c21020a0b024))] [reject 0, reject 0, color 0x38742053a572a869986449785179a4837a6a956021316013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a9a6904817634798923218a04657438a9b3a07102462821360, color 0x06b3854723849765857a9601782320986796756341215012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x057b384283a929867ba899602a1a4a917b0684656721313013b20, (packedPaletteRows 6 0x16900b4405a102d01124057120)) [(0x382705ba78a3b94854973902ba17364192087a945621515012430, (packedPaletteRows 13 0x78104a1035012e480520268823c3026120d084b82434111a048d014)), (0x0b579674259135824731a6b87081918a067b9465a921323036520, (packedPaletteRows 7 0x5d402e901744099804c48262043014))] [reject 0, reject 0, exclude, exclude, color 0x712330a4859bb9529148923ab748397a5bba756024571013420, exclude, exclude, exclude, exclude, exclude, color 0x590768463a8243a9a4171895078a60453746570321321518620, color 0x790530736585b2a9b479a70a64106b475946569221313413520, exclude, color 0x61b838a5732746346180615ab8495783a22957a021471042360, exclude, exclude, color 0x8355a104770a83a78b0b36497b206459174b9b9121523425180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x186439ba523746501a10654778429b074a2689b82a53121068350, (packedPaletteRows 12 0x7c045e0122900730069011c481e2107104b8425c112e0497014)) [(0x2a95874b3896157026a049567925a40b37951b465613728014320, (packedPaletteRows 14 0xb20115003a4055010e5003240990144502224111108881242106090d024)), (0x73850247287ab29a549638b019857905b4871a135614923013420, (packedPaletteRows 11 0x3e040e9017440b92044809a220d0909842341406090d014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x438371b9627760a4502486b1340746859394828152612053710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9607382243880496540a5725b718709564376a7421913513820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6253196487a7804748b08795b743130b856944659512312023610, (packedPaletteRows 12 0x6c105e022a8805420a92054502a1807084a82854122a088f024)) [(0x4ab870b3561492891680754626845357690486798a23121017320, (packedPaletteRows 13 0x9a009c1055402a8813420aa041d01165017240b9013c420e1087024)), (0x8a4310599b035676ab7754a9b76a429736a5037b5642121021340, (packedPaletteRows 8 0x8d000e402304118108c0446010a8097048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0b3584a06a0b656357627786b4578143902754a121342132560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a3598b8598960274b6065472764a5073649864b4923121015320, (packedPaletteRows 15 0x5e200704154808a2055082a808728078904c44262113102b8605c242e1091048)) [(0x16b683a83975a0254760574627849309564a898a4923121018320, (packedPaletteRows 14 0x2f40158801c1055201a8117300b9403c902e4053102786054241e0887024))] [reject 0, reject 0, exclude, exclude, color 0x026443a248652731a58a97596a9a38607487956173521014320, exclude, exclude, exclude, exclude, color 0x281575b933ba6896516a97079a8576a9b5465a8031282027130, exclude, exclude, exclude, color 0x6a47b91b32687963056472a9743279a048b8484183121025360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x268391038a7154758759a867434379a45698a5649a01212026530,
    color 0x974a2809627388756431a1a3905a70852a4676945631251012430,
    color 0x31487405a98a2763459862977632a2a976845a586501631012430,
    color 0x53947214327501a8398a7640a5a359406574878a8a16212062730,
    color 0xa532480176757a83992869a0374950894a2754656511231024830,
    color 0x02945381a48358057698629761a749345a680a647a12312063510,
    color 0x35a48047796a97658a49882a406719405812a7951621313032540,
    color 0x2875831a15346539776a4307989a684498a56465a901212062530,
    color 0x2637870a36549a347a479893a05980a4695174655011252126430,
    color 0x26938a87874a73945a45936895a3610769a854655601212012430,
    color 0x8095636037817a49645915402547140289567a846a12323723810,
    color 0x169340255837569a783056479647a4279a0587842a83121014360,
    color 0x821a02377463a468547a996420597a13095a76166513582012340,
    color 0x263710435974a78a69834a199a8657859a6104658501252124730,
    color 0xa15732609304576587a864a963a9870984a654659421231812730,
    color 0x26743876539384aa8493a78085a67190a45764655001252126430,
    color 0x6435a76098372983482a1739501a85798167a5644001242125630,
    color 0x8954264792a807395638a3087653a7a604859465a711212012430,
    color 0x4a7228353768854095709a469376a604957a8564a611231012530,
    color 0x476801a5136749a7a945064889475a25390672389536121021340,
    color 0x6285574a3703684a9734806294a67308159472497a11512025360,
    color 0x04652429a8783049a788376aa7169186a75404a55631212012430,
    color 0x13873274289346a95648a95047a945856a3987585601212012340,
    color 0x25473096638903174946a58476428a67829108357912125015340,
    color 0x7a98374a259313408415654684295538269a7a686902121017340,
    color 0x78453917834a09185649056a275a664209758a865612323023410,
    color 0x35a7601376548a993252873074a83068451794598912612026530,
    color 0xa425873678954325216184a6673988a625740465790123101a530,
    color 0x12304695877a954839a09826a76282879604a6875641515012430,
    color 0x841063a139056879a747958a48a79379a62806a95623121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2114] treecertify1042_2114 (by decide +kernel)

private def treecertify1042_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x63920712a146a0485b489056957624608575894b8723131531420, (packedPaletteRows 20 0x6c103600aa88174203a043cc01e280f120788154302a0a13048a8215c092da014c20a60452c0214056908)) [(0x463752b7aa5414839918605637a858293b759247b6201310124a0, (packedPaletteRows 18 0x13040d4809a1035021a808f280088814422a1811084880a5b40218414c08a5804a80a12116902)), (0x9b4853891a6343a7b2b760566a1491a0937739a5561224b021340, (packedPaletteRows 13 0x138207c015d4022501124079012430020a10d0076104248212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x91852409836348174b5706575b36648767489a6210231752430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a759b4147804239685a805bab3987a80546465591b231021430, (packedPaletteRows 15 0x3e800b04058081a4035081e600f20268904c44262083090a842441419900cc08)) [(0x27a18053678434a89a436b39a6859a79645784655610252021430, (packedPaletteRows 15 0x16082f020f500194004440e1817090b8281c12260497014b6405b0825810ea80)), (0x358720981965ab438b5a486a499b362245a8b4656410231021530, (packedPaletteRows 17 0xfa003c400d201e600f28079203c80ae2401110184854122a084502476403b081d8112a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92143085a8934751685406728476896734759a7120312632510, exclude, exclude, color 0x31789b226356a97ba65a91ba5937657b90465980122310a1630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7b1486a6328235094853065475a43475a8b73489521126016320, (packedPaletteRows 14 0x2b1001810ac0145401e900f4207a045c80ae2057042080a5b2021840ea02)) [(0x2143b096635978a4b853bb98164659b3865a81535610242021340, (packedPaletteRows 17 0x5820ac013d1006808f24078a004442a204f0c078283c121e085302446403b081d500ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x7296483938b46759a5470265b3b85ab79a54256110132021430, color 0x26304846978b9174971b506ab33896a7467a878110232a32410, exclude, exclude, color 0x2536a0886b9a9143b4a60574696821984935b78310125425360, exclude, color 0xa39400871262735ab4537906a90b659ab574197124621536420, exclude, exclude, exclude, color 0x62a37599b49ab39b3405647865340168b7436a4512127021350, color 0x752309568489373a97068458a6239187a8452b9610125721360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa966bb8513b735a4945a95468726b043687249a77902121021350, (packedPaletteRows 18 0x710118083a204d0226808724069015c482e2097102584844120e0846c8066103b020d5008a02)) [(0xb39a316591288493575b8546485270843672469a6a021210b1350, (packedPaletteRows 17 0x17a007c105e022f0047420a98054a01e24130909842441422084ec8096104b021d5006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0287934637498a4a678a0a21965a089797a8265114323023410, exclude, exclude, color 0x427516a3a470a8469235852687a571867863565103142021340, exclude, color 0x647ba53213724894a75467b629084567356b7a9103121065320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x246647095b23138299807546b59843547688956ba830121715320, (packedPaletteRows 12 0x2c0425082e810d28078a03c421e205302466403302295008a02)) [(0x3a6845b918566950373056472984a943768ba3844b12121028350, (packedPaletteRows 16 0xc0855402a900f4202a0455012e404b10818604c211a090d0429812040519810ea02)), (0x74a6950a95381934ab806745a47923b26782b4688230121516390, (packedPaletteRows 11 0x3e801f100f8024a10250116210b10458814c24215016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x20779398936186574540585169527468a654268110323423710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x16254a7395889347a4645478962356977596298030121021340, exclude, exclude, color 0xa9298041862495270654747863b327a83b8a274610131a38260, exclude, color 0x1248897528932aa702987496a573548a35a7656630151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7a32469432618739675a028758945ba975b69b65650142012340, (packedPaletteRows 14 0x2f8017880bc0846021e810324008881440921815084182454050d9014c08)) [(0x138b246793b6a78346a9502875495a67a95368b95650141012340, (packedPaletteRows 19 0xe080aa00940829804ca02a4801110288414410a20550c0984854142a084f02446804320218410c08)), (0x3a47653949528714b178a02865b12799628b72b35680145012340, (packedPaletteRows 20 0xae001e200f0417808aa4055102a811340469803ca01a280d120088834421a205104818124c05259008c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x437079b69831492b1aa83768b6473a827996856220141013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4295920a7813982617406547a857434659885736b730121615320, (packedPaletteRows 13 0x158084c01150222405311098844c409e109504838125b40298412c08)) [(0x6523130a9b89743ba87075467948b239618a5b624810125625370, (packedPaletteRows 15 0x36081b010b4807a0444900e4043140b8900c4222181309088215c09298404c08)), (0x2b84647895149288193065477b2a5369758a76b35a30121016320, (packedPaletteRows 11 0x5d202e88174203a02248082220d10898485410a58410c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x8026a670346b951735b87958317916a5598b7ba210192528630, exclude, exclude, exclude, exclude, color 0x23ba9289814932b1970754684ab75a38684a55a430121018390, exclude, exclude, exclude, exclude, exclude, exclude, color 0x348b38a25903157207546a4b87724ba85687aba621135018230, exclude, exclude, exclude, exclude, exclude, color 0x78634355b98284960654712496431658958b3a9210127071320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x130629876342905b9a7056479685a57a26872ab6ab83121518390, (packedPaletteRows 14 0x704075004a201d0812480f20248a0144212090904258120405118408c08)) [(0x182a7593a563b2839b805647269a4549ba8b783a4840121015320, (packedPaletteRows 19 0xe082f004f5006a20450226500d240789004441e210f104b881343026120d042381213202d840cc08)), (0x1b342a528aa27938a63057467958b345698975b86860121015320, (packedPaletteRows 14 0x2f8003820ba405d081e811740449202480822205108a82854122a0852c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x52a68936840935385606547a98463078743a890112125421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x749a359629b816b4361ab02865a78b82a578b2a75630131012430, (packedPaletteRows 13 0xfa007c403e082300454804a102501264813202088854121a0497014)) [(0x28b5047a47623a698a84393657785152a78697515610219012430, (packedPaletteRows 12 0xbd0056080e881730049401c902e404111038604c24121087048)), (0x2738036a498515b87a4b9b57368539a4678674ba5610212012430, (packedPaletteRows 12 0x2c8016202b04178104a404d011a404111048605c24060853014))] [reject 0, reject 0, reject 0, exclude, color 0x29148023354857a279b487aab84897a3b7a5956031125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x279734924538a4389670857189a65b5a239135b65610241012340, (packedPaletteRows 13 0x58087a203d021e8095240990104442a1817084a82854109a0497014)) [(0x4a977364253868529b808971395b78ba4651265b5610431014230, (packedPaletteRows 15 0x26021ea005480aa2055020a5013202789004441e208f102686014211a0a07048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb98231a7a5924a8b75705a5b97584326495b364130241021370, exclude, exclude, exclude, color 0x2487574b91aa2b837b01a844659835a73a19756130592021340, exclude, exclude, color 0x1394347587aa234906547758a9a52978278b4b9820131015230, exclude, exclude, exclude, color 0x68730359b7b9864504971a24635742681b8759a210231612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b3417098279ba3a856053a4963b167253843756591021a642710, (packedPaletteRows 8 0xac1016022a841740489403c301a108d014)) [(0x2794078a8b1984a65435693bb8a133b649a43756a910212627410, (packedPaletteRows 14 0xb04178080a803d020e808130099404c8082221710858484421160a0b014)), (0x5a74135936b2564697b0847142ba79475a62718a86103230235b0, (packedPaletteRows 13 0xb8205c01350826809724018900444062103104b8604c212e0a13014))] [reject 0, reject 0, reject 0, color 0x293601b5ba74a56847748965644a973b5793ba9130212062310, exclude, exclude, exclude, exclude, color 0x678258a532374697630394838579496b27465b9110251021630, exclude, exclude, exclude, exclude, color 0x27976433598459b7058636489586b74943657a8110212026710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9177a0b345966b53036544295a541798a5941b6210726a27130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b79833b68142076294075469a875209158a4b694013214528370, (packedPaletteRows 13 0xb8806c102e008e9017440ba105d022e809520288810c1206084d024)) [(0xb87345197629a3898a707645a5681659ab836ba75410212026310, (packedPaletteRows 10 0x2f1017810ac0424c012280912008882442122089102)), (0x9b7680581b2534662a5056474a891a613b83187a1b30212928350, (packedPaletteRows 12 0x7d004e202704138104c044e00ae8809408594054412a1095014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x37048a9482b147976b506b6a79429b87a276858110323923410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x0453a8264672887a51495930a69a7a39478785345621126013420,
    color 0x3417409a2879a38659a85876a25392784655694a6510231012430,
    color 0x48a36013794872953a394276a8587965a799248a6510152021430,
    color 0x8493204176359a6347a8679521658a58736531a76510249021340,
    color 0x2495701344598a7986aa3875361597a68498a6946510212023410,
    color 0x931208974a6887403a786054166345950a7494657612231521830,
    color 0x12643a4667383859198a1507467498a753889a34a502121027360,
    color 0x241983545a3167394a7980579a46578a631397688610262021350,
    color 0x713958242967a4835647a1893a976486a97826915600a31012430,
    color 0x82175360368a07684455041a47951a09568698a59a12323423610,
    color 0x6a31075339280474a680564872846840637586939421125715320,
    color 0x1239079584a246139687aa26789a54778231958a5630146012340,
    color 0x1246026778a39529a58a3958873a138491759a366540125013420,
    color 0x8909724856436021a7606547248a95a3948a34956731127518320,
    color 0x92364a687a45302574305746128577093683a569a081124918320,
    color 0x192a042776834563a5879a2857974685269835a96530141012340,
    color 0x54273284967a0a3986a97705468a7460238a39658911215012370,
    color 0x174603a758393825a96a48798a6977924a5928466520131014230,
    color 0x163204a678397358a97a35699718a489a2759a266520415014230,
    color 0xa549310637895a496470856172a9626458764a875710323823410,
    color 0x1669257a8329a05874150647a4578074658958a44833121096320,
    color 0x8579031846353726962a79851a279a8a698576455410231021630,
    color 0x463a031798a623957a2966781a54657a349758948410252021360,
    color 0x432904a7927a314657a5353aa5697892647675895610261012430,
    color 0x02483965638997a145475016a497224876a867a55a10323123890,
    color 0x96894a07466821332a5049752518a73659858a39a310214524610,
    color 0x34739a92a616423a65405647678594235782a8755980121018360,
    color 0x89786935264310796a407546517a9103a586382524a2124518370,
    color 0x47024524897983a897aa875491a65158739653915630212012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2116] treecertify1042_2116 (by decide +kernel)

private def treecertify1042_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x514a88079b9463527295b3a48048a06584773b69962121303a510, (packedPaletteRows 14 0x1700435001a4054a01a480f202889044409a181709068283b40214056920)) [(0x51ab6972425934107739160ab587b0658474ba69a912323036120, (packedPaletteRows 16 0x5d002e08130051408b9204c4422211310468484340218408b008501424821220e902)), (0x9a8b71629416342072398604a58ba06584754ab97a21313036210, (packedPaletteRows 13 0x17a009c082e00aa8815420aa0224a02e480b20256103ac011404c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b99402a2a67197b51a56b0514065847137954a312423076920, exclude, exclude, exclude, color 0xb2768479b53796835a6908aa8b06584734a7b9a112123031520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x713a5309498125b8ab2710a74658b4730a55a7b36841282024310, (packedPaletteRows 14 0x2e840730099401c4826181308496801b082d808cb006501324819208c902)) [(0x483a920435b736894b87506b79b1b5860379a6756521142012340, (packedPaletteRows 13 0x55008a4045022a600b280a92014408e180704218123b0819404e902)), (0x53216287969aa483773840a94658a5036179736bb941152012340, (packedPaletteRows 16 0x5c0155100a2205102884204142a0851014b6805b08298096b0075015a48012090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x42817a497b857304ab350898570958179352b65321142012340, color 0x0382496a8964790aab4897b57614b820ba83161132213023490, exclude, exclude, color 0x73695317843b861879657456298453605b684a4012241025370, color 0x05a3283776434b08a4b694647a8615b7307b565121852012340, exclude, exclude, exclude, color 0x09167823b784850383655ab6494b97102574997321142012380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0753796a5346a190714856841543886279430243b912921026750, (packedPaletteRows 15 0x55101e840730059404c482621150c088425414220895042a6405308298096a80)) [(0x09538576836b6a709743ba7358b2a16b472a04ab2921125015630, (packedPaletteRows 15 0x560426a0114809a104d0226808724049015424221089042181223082d8096a80)), (0x02637419a3767350854989862a847158a9630ba96921512052370, (packedPaletteRows 14 0x2b101548039801c8092280911048820c211e0a17042b64033082d8096a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97a634582789b2035346905746a921364588b5695601127417320, (packedPaletteRows 17 0x58809c084600ae8817240b8a024421220570c0b8285c11220843024864053080d5006a02)) [(0x87917349b286063549b375629a4566b391723587a501142012340, (packedPaletteRows 15 0x46802304118107a403d022e50170c0584804141a048b014264053081d5014a02)), (0x234984a7897a79436a3b505648b69153a67673855601212012340, (packedPaletteRows 12 0x2c4056082290034046901244812211108408282308295016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xba713842468647939ab3875456839071795b856051262012340, exclude, exclude, exclude, exclude, exclude, color 0x2948339a77b3a5b3650574667915b97aa796856401212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7145a27992a338746b53885946503968a17a91356801242012340, (packedPaletteRows 13 0xf8807c103e00ae8417120a88104112e0488c8056105b012d500ca02)) [(0x219365ba8735b873a9b6876945608a9463ba38756501212024310, (packedPaletteRows 17 0x5820ac010d40069009408b9202c4812210b104b8604424020897042780a3b20298088a02)), (0x31a7624562b3b38a9ab69956456049ba53785b375901212012360, (packedPaletteRows 11 0x3e8023004340479803ca022205705008223b201d8410c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4713a0a174898476569ba308590245872975a65182626021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7385a242476a938567a874560348a695967a861102121054320, color 0x6094136a51987a4327a97454655a487036b7998301212526310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a7482b97826a4a8b42b737665403b7a4137856132618013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a243489375b2a5845579b06ba15904768789b4a921313013420, (packedPaletteRows 14 0x22840d4081a0214a02e480f20268843c40a618170446640530119500ca02)) [(0x8479463a7398a160528307181650a5847695b749b612253023410, (packedPaletteRows 14 0x27400b8024a20250826600d110688154302a0a1504228124b20158096a02)), (0xb906a473a8393609154058477a523805496864b51912121528370, (packedPaletteRows 17 0x17c00bd005e202f02178049a0415011a600d280890124422a1815090a8421c109d5008a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x349543a7b63a7109ba05746654025438279b39a162127025360, exclude, exclude, color 0x12483a479ba794a30876546567803a949ab865b362121018320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x316587a625744970679b56048594b08591b4ab1aa421313038760, (packedPaletteRows 14 0xf04115002a4044c0222111102286014240a108904278125340198410c04)) [(0x413528b63984067426b47760b397aa0296b84b3a8a21913019270, (packedPaletteRows 14 0x1f020340459802ca0164805120784854212a049501456802b200d840ac04)), (0x24510437389aa8495796a87640b7860a5738b9b75631252012340, (packedPaletteRows 11 0x16400b10094204a0434212a0a0d044a8215b202d8414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3457728246b97645a985106988ab89314769a56012325013420, exclude, color 0x61a5856327484725248ab8376b9734605aa79b5031212016480, exclude, color 0xa9418a97983376b376607255b23721a49843886021146042350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04823679824687a5747196035b47b03968654561a2321013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38454976b605723973820a5662578109b6415438a621913014820, (packedPaletteRows 9 0x78108a4024422e120f084780a5b40298414c04)) [(0x08751a46a13a784436b269706977b2069a4b94269421313032a10, (packedPaletteRows 13 0x11c008a40450822811140459802c9016405704278122b4015840ac04)), (0x2397482a8a9b602a58307b58b591045b36a6457a5631128014320, (packedPaletteRows 13 0x1582049803c9012220910868814c30260a1304498210c09258412c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1733625452847a8794a9830649867954547369a025161013720, exclude, exclude, color 0x089634a31927067a2a67876842798a60a827456141393023410, color 0x7ab141949368584a83615b7220873469394879a021275052410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x466397598704a75470a385a60521a9842348a8a112923023170, exclude, color 0x08576a42670879ab4583a9b2865a194063415b4321213053670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82a90639b6137baa17840976b97734a809b6b8395642121014320, (packedPaletteRows 10 0x2380118107c0215400a900728048482b2015840ac04)) [(0x037a9228646517381954507ab48148b9076796485632125014320, (packedPaletteRows 11 0x1d082e8107404a9403c809a281311098845320298414c04)), (0x37a814a6972893462b805716456b9653078583979701242125340, (packedPaletteRows 16 0x3e001e082f008f40889402c80862403104188154302a1215084b8225c05298414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x31484a683bb96aa72997227b7a90486b9ba3456021613013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0342975287a9b985470a885791a83075a874356132124014320, exclude, exclude, exclude, exclude, color 0x609147183a964a560574886524905736a763459382121721380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4683054a28b99ab753978702a3a8b1670a8b72985621515012430, (packedPaletteRows 11 0x26801310098204c0135201a88074206a041c48260a13044)) [(0x0963a8b28457438763785290a5b6913906775a6b5621145012340, (packedPaletteRows 11 0x56402aa0094409a1024502a2415108a8821424221083024)), (0x8a791346578329a04b2390671846538675a658a39a01242126340, (packedPaletteRows 12 0x8c102d202a841540859403c8086240310418812c30161217024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a9637184529b4785b929a465786315673159b001842126340, exclude, exclude, exclude, color 0x0852743942b708a1b679536398497b80689b556132126013420, exclude, color 0x8794ba34743a59675920658ba71860379562756321145012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072483b93857a65294617520b879510487669b475621383013420, (packedPaletteRows 12 0xaa204d012a480d202a8a04440aa1815050a8225410a60493014)) [(0x392784b3485bb490a6a70295a8605a9374b194585612381013420, (packedPaletteRows 7 0x4d020a500f11088823c2406084d024)), (0xa604239837b290b74458b4a258b18409567b96a87621313a13920, (packedPaletteRows 10 0x340158046a8035201a880b4081a024c900a2111090))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x049a317853b2954665b968078a860b458b49a56123132021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x053834b478626581ba65079aa6103b588195a65124342023140, exclude, exclude, exclude, exclude, color 0x916373462689574675480b488702945a5a89220021313513960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0368152425791a6437697b80b69564093a1a498b8912527075420, (packedPaletteRows 8 0xac011d400e810d20218900c4206204f042)) [(0x065725744b38907945a7836b839b618943013865a921912016570, (packedPaletteRows 13 0x178046a045d0116500724028a014480a221710428811c30121217024)), (0x56ab067846b84133a4514a759a427935680785ba8312321027640, (packedPaletteRows 11 0x6402e880d4202a0254a01e404114098845c302e0a17044))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x03672514b49806736bb83479b8679310a436b19821525075620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09853563572ba37967a9026b76b01a53b456989121129076520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x235398ba8907a35ab5785179465794b381018ba46701242142350, (packedPaletteRows 10 0xb10174803a10049026241310898815c302e1215024)) [(0xa5876936ba28ba5b2a4147804650b419786786b995012521263a0, (packedPaletteRows 9 0x7880ac081d2016809130039401c30061207084))] [reject 0, reject 0, reject 0, reject 0, color 0x635316218978368b577ab465784b35a2a5784ba002141241360, exclude, exclude, exclude, exclude, color 0x2978689a343907638b05a4bab801b87917b9656341212012340, exclude, color 0x738455346679a8a594b944561968703526a959a021172012340, exclude, color 0x376858137839476905847a572493508659b4696102121425370, color 0x92b16687a09732a7397621a46553a894104788a30154214b360, exclude, exclude, exclude, exclude, color 0x805644396978325a422671a5a46170891279479301832186430, exclude, color 0x7651751790869a54896454650629a48724837a8302121421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x14386702327899154a47689a3589a645813594a76502127013420,
    color 0x4705631948392508687250a67498a560748a28796913132a21530,
    color 0x23594034a693580976a780764657906a3148761aa811252124350,
    color 0x06a573146374580a5294826798a2495a67086a747912313083510,
    color 0x012347386a8997a635694a8025465735940a19188521472012360,
    color 0x27493084896545793a83705648695a17059178a65631212012340,
    color 0x51347086729aa6874947a3658050a496587685438921213032410,
    color 0x6928948337a6a47925a368954651057839673a262501142018340,
    color 0x0255a64393a16398778a9042465349750a88249a7811162024360,
    color 0xa5743640729509334a8057488291035849698a356921127817320,
    color 0x2a45138796787530a379408659465501938a49a48a61212026370,
    color 0x412a03463957796a698785205828067a459978a56521313013420,
    color 0x019a2475286540a9843756484a9836a9750a76835631212012340,
    color 0x0237479a86765a465988207945918a63075a98235631142012340,
    color 0x7486103a63a9293859287a89705649547a63a7644501252126380,
    color 0xa4851397381a67405426a7086a509a64852576429621313023410,
    color 0x058964a757912439a21a60854657a136059136879831242026340,
    color 0x8297103a547837a7956a691246535a86410236456a01842128370,
    color 0x8367305a532749642877a6405640941a835a65839411212025370,
    color 0x5960232a3537846965887619465734180a5187a5a401242172360,
    color 0x26783014437aa35769485879106480596843a6a85912521021370,
    color 0x2aa97413875438769127998015465986a57658a25601462024310,
    color 0x855a63473819293a592719a4465793068a1a61871701282026350,
    color 0x048390a1681a4897554a5691368279340687a4565912325723410,
    color 0x24936a74a878504a5938096336509385a47487195712521021460,
    color 0x3775192a4689435135aa947646564873a90983675601282082310,
    color 0x37a9061489248737298851a65644a5360176375a9601242125380,
    color 0x73163a69a82790397548591a46534987510a85745a01262128360]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2120] treecertify1042_2120 (by decide +kernel)

private def treecertify1042_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x61a50934ba3638a0b276571984b79056748b91a44b15232721a30, (packedPaletteRows 21 0x58206c043600a6a0034080a024cc016500b2029890444226208f09038240405298410b00850142480d2110902)) [(0xab367180a3892a837829749a9b164075648761495910232421730, (packedPaletteRows 16 0xac1056022b0057500ba405d102e841740469400c4412120ac2036042a80a12108902)), (0xb584910383a504a792765a9b8a9b370654896b486512132721430, (packedPaletteRows 17 0x17c004d005e080a840b408198024a002481511018843c050da010c2005803280a92108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3567a41a9459b66978256a8273830547b542797120131032460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8923a459ab861b823714a56424ab9053894676bab930121015320, (packedPaletteRows 12 0x7c1046021e8409300789004411612150846821132019810ca80)) [(0x653740481a85392b7b275894a8b3425a7984b4659b10231021530, (packedPaletteRows 16 0x6e003e801b100d8206c04360106900f202a88404410e1803090a8241b201d8414a80)), (0x71a29874a4530ba96369ab019b357504b927a4656513251021430, (packedPaletteRows 16 0x2d003e2022a01130088a01c4822221110888825c24120850c8066104302218090a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x316b684a5399b47a459ab8953a04a9682546558210231021630, color 0x8b260175639584274964991a564936ba51a4274130532021b80, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13794293826508647754ab89a8179654187498655603212012430, (packedPaletteRows 15 0x56020700474803a101d022e2217090a82434091a0294c80b6105b02295014a02)) [(0x127b2783843a0485665aba67396a141278b9872a5603515012430, (packedPaletteRows 17 0x17a001c0115022e501724099013c481e211310288484c10920495014b6403b081d8108a80)), (0x8b5490459b371a8253187564a429b2984a776b836230121019350, (packedPaletteRows 14 0x23010f802ba805d082e8089202a8844c240a108f04256102b021d500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x391470786b92a5794a5b728569b65729a259465140363023410, exclude, exclude, exclude, exclude, color 0x165977479233a68a4956442957085467345a9a6230121015320, exclude, exclude, exclude, color 0x926546a3147a85b4595747ba51087236a276317310124026350, exclude, exclude, exclude, color 0x2584470b8a3a2791485647a95b0854676b5a8a9330121b15320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3208767495a1580a3b8930974561430876aa63897a12152621350, (packedPaletteRows 17 0x13880bc101508128113280a9012c502e240d110984224122e0496c80961023012d500ea02)) [(0x2148a09339b6729a4a6875b8456b368a5919b1686510a42021340, (packedPaletteRows 19 0x46800b04058021a403d101e480b11008821c3016120f04878223c10ae048ec8086101b011d500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03748575b928150779a4984b842146895059ba4123213032570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x937a9285b708316387b6746580453ab1153ab5b014252142370, exclude, exclude, exclude, exclude, exclude, color 0x573982387730211249a7946580534a61684a996014252158370, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23468b5a73611a2844b935a51670784ab568a5765610273023410, (packedPaletteRows 15 0x16020b008f480b9804c442e2101104b8814c24260292c8096043b01215012a02)) [(0x2376ab8974a81654945a3583967054738699845a5610272023410, (packedPaletteRows 20 0x9c015d4006881730069400c901a4057140a8885c4202209710218600c122a0296c8096045b012d5016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb035925326b896a3986b938a6b6705487a891a71102a2182530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0975386834b15a4746501b815247605862498a7216323023410, color 0x286bab47a4115789479357920327b4588435b56310a2a023410, color 0x29946a848377230a0968a7b630649857a567956131421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2489045339ba734b5b37aa971798a6517489b8695610282012430, (packedPaletteRows 16 0x2c8016202f04094206a023c9002208709068420c121a088f04268123405219014c04)) [(0x138b9427a7454763b79a8658236b5059a284786a5620131012430, (packedPaletteRows 17 0x158801c101d2026601528049204c5026221310808824c409a1209042680a530821810ac04)), (0x2a530328674a164739814862b985a749a58614b55610752012430, (packedPaletteRows 14 0x2b8017808aa105d021a50131200882442406090f02436805b202d8416c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x24960137873b49846b78637168a384b679957561b0212023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x184074b7238964895235965798a493576898556230671013420, exclude, color 0x6455731844a63598b4287a396b895062a4798ba120631021530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8634250a35185469147b675423707a943827a8b9a620131712850, (packedPaletteRows 12 0x8c804e081a840d4086a0224808a2057090b80a5b08258116c04)) [(0x328802539a73ab5a1b94871b472ba74318957ba86540125014320, (packedPaletteRows 12 0x3c101e008a900f24008824c302e10970146680330819810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x267b348938257b5986ab745631905a787835945160142021360, color 0x3985956a1467351ab89254a98432b0966b418b6021231042850, color 0x8a79097b462457460ba2a18942ba905779a6856151526023410, color 0x13a7743825a3ab65685427b80586b734935ab56240121014320, exclude, exclude, color 0x8a209b66328a39420722a8b9917a308b4376556154164041320, exclude, exclude, exclude, color 0x4a727303559615785678945a638a4790a634898021241612350, exclude, color 0x38556658971a1ab7ab89b6a209a8b35676435b1220131096520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b8047253a2768b38a4762468b987b4365674355650121014320, (packedPaletteRows 19 0xe082700954409a0254901a40451080882543026109504898225410a6049301496404b08258114c04)) [(0x83226793474b825719aa92175890985b147b59375640153013420, (packedPaletteRows 18 0x2310118208c0135402e404d140689034441a210110468815424120855014a6401308098114c04)), (0x24a9b734267986ba8141586b89a09b854628752156306b7012430, (packedPaletteRows 15 0x16020e90132809901544802209710238601c242a0483014a6400b08158114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa943027624b7345b6893479315637b859a6679515610212012430, (packedPaletteRows 13 0x15a00ac805620230415808ac014d20228413408490104412e048f014)) [(0xa9480276273a351a8834b65b15637b456a87458b5610272012430, (packedPaletteRows 11 0x56022b00535009a404d1022841340849401c9002208d090))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3297408a6b809435b967519781566750a159865142732021430, exclude, color 0x274801a94934579a8558a395baa458798ba3965130212023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3898026447567258919476532a6b5798461a47315610923013420, (packedPaletteRows 12 0xbc025600a28417404a90104412e108f048b8225410ae0497014)) [(0x14890475726a3546b981aa892b9b5928746672915630b31012430, (packedPaletteRows 11 0x5e0112900f280892034808e280110438603c242e0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3a2975b514a498a67839867982028497ba46565160251021430, exclude, color 0x85394a7a781276397a3695650698312a4329861120184024370, color 0x521a3b989a4398457b68b456b43a109898317a6012452021350, color 0x2a47378693b9416a450983a8789042638a3b756115625023410, exclude, exclude, exclude, exclude, color 0x1790b3a8204789643789ba35279a4b8098b2a564231a1012430, exclude, exclude, color 0x3620a8749aba5685b99b272b189457a6a456156210313013420, exclude, color 0x179232b683946a978b8a3a8708b9714664b7856430212012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a407a338258b72969956498ba7094a38bb39855651421014320, (packedPaletteRows 13 0x15a002c045e008e900f4048920548082280d12008883c211a048f014)) [(0x3b986432258a7249ba78a31278607456891491b55610653013420, (packedPaletteRows 13 0x7802ba045d011a60132807920344802208f0c028480c121e0855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2b9746389a13789678a73681ab41907a6856456130242021930, exclude, color 0x89375a953b123a687b6894650183a96ba967b46120152021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37824398592a576b976a156809a83675473a956120814014320, exclude, color 0x2647598230b926b9a0549a688094a53b13b8a56351421014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8433827267b56a973b157b29a80679538459a146510621041320, (packedPaletteRows 9 0x9a00ac105e022b0081104388114301e090f042)) [(0x75b8948a362931562b3467196b80635479883576a510212024310, (packedPaletteRows 12 0x7d003e081f010b4205a044cc02e5017240b9014c44022093102)), (0x3a5708962ab74269b8315772ba88637ba544ab156510621041320, (packedPaletteRows 10 0xf40138203c01550816501714008824421260491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x18342b56876a35983a76a48205b4386aa359b56420121014320, exclude, exclude, exclude, color 0x35a8473b923b86428685456496405a3b7a5916b110212025380, exclude, color 0x72986435b0745845a0989176308942674278965131625023410, exclude, exclude, exclude, exclude, exclude, color 0x15789737b246a8436bb16a482b6057849846365320a21041320, exclude, exclude, color 0x074629ba635715734abb9576384059679754a56231621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13480a63a989b52a95378424b97ba847369953ba5620121014320, (packedPaletteRows 14 0x704178046a4034a012404f110088234301a121708488244410ae0497014)) [(0x136a2082b39284a786356446a8b03895647b45a3ab50121415320, (packedPaletteRows 14 0x704134407a1005011a501324069013c480a211710298604424260913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x018479756752a5387682864b498b307563b5856321421014320, exclude, exclude, exclude, color 0x13974239682aa3584a82a46708a4937586a3565570121014320, exclude, color 0x78509a34626139913557846539a8746168a474612094201a350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa3998417a3a6054382586609574890657488659a7412132021a30,
    color 0x1726403a55978392aa9678284963a84675997a655640121014320,
    color 0x241760a9387489594a837559617a73496588356a6510212023410,
    color 0x231483496a75a8263759a57889657075849264659610231021430,
    color 0x1357628a63a897432a89456424698945a378a9764700121015320,
    color 0x24738396716a8a543a625579456093a57869a7826510142021340,
    color 0x7123484649382673aa57968a529908a7564635785601921014320,
    color 0x38179674483192a56455972a931024a9763a73846510625023410,
    color 0x13284a96764379aa36754849a850783569a98a536520121014320,
    color 0x1232054a74893186a69a89768a735a86957427295640531012430,
    color 0x143a0478692396492857a837a28a8197543859315620616013420,
    color 0x2565047634987167a39837a7983381a54694135a6910242025170,
    color 0x1a29363897975827a828a42749604356a97568736540161014320,
    color 0x087234a5275869403a91886a93675a26870156975641231012430,
    color 0x1529048a73464683a6879972759a29657488a7255630131012430,
    color 0x47980a27724629a859463835867a3659487815965610a21013420,
    color 0x1445097672389568a143a967a28a89354679378a5620621013420,
    color 0x854736a036239749164517a295804795682692817a10431825630,
    color 0x68a51019a342835345a56797456023967842378a8a70121621350,
    color 0x899702382a453746846a5597a8179745a91866456510212012430,
    color 0x1392478a25948736a74a930668539428567a98545601251012430,
    color 0x8259035875a1973643a472a864546913a8767a92a810162021350,
    color 0x97a9052734682156a5458782a34738a5964684974a10321013620,
    color 0xa55a09374627413728668737649831a5649943584610212025a70,
    color 0x3a6465785391832a18789a47285034a975615a465620721014320,
    color 0x250375326881924689aa6971a959784a6511a6875640323013420,
    color 0x8a034968a71942391355644687a345a986779386a520121017320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2128] treecertify1042_2128 (by decide +kernel)

private def treecertify1042_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4798aa526a515304796870361827489560a17376b012243132540, (packedPaletteRows 12 0x8d0034a0224053120a888544206090b024b62043082d8116a40)) [(0xa8403476b5735089476a517a626b92a56079b2569012341231540, (packedPaletteRows 15 0x47002b40115008a404508228111404b94024422e180309038241c11118110a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23b8094a87180973694876b1a9763476b9465ba014232162830, exclude, exclude, exclude, color 0x786633531b24a7495710643b4986204867a459b015281721530, exclude, color 0x93a814a4b5509a278503628a69845602b78b3b0621143231540, exclude, color 0x648472969a0b68a3580b5a489342b603283a550121195231640, exclude, exclude, exclude, color 0x7564815a3723743946213595a7469a285418543006601291872, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65a9313a72620974aa8470764546b370698b54938921125051320, (packedPaletteRows 10 0x1b040d8025a100cc0265017202b8811c09118408a02)) [(0x42538104ba96a913259ba0674584b73906893b64ab21125658320, (packedPaletteRows 15 0x26080302114087a021ca006240d0c0b84834121e088f02476203b081d480ea02)), (0x025b9784148a3150937659a2b48ab5067484b2986812313732510, (packedPaletteRows 16 0xd000604130045408b98054902a280f110788154302a0895042980a330819480ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4257b931686789b33874567409a2346883625b0012125451370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa576049a98243b83722057ab87567048478a63b112313085610, color 0x877452483a2697b38710658a515680476591496021323135420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b98741684893602a76947a1a937076548b675454211320b1630, (packedPaletteRows 13 0x542099404c80a2281512088244410aa0481014b6202b08158110a02)) [(0xb365715aab88296349a27270438970765486948b7841132021630, (packedPaletteRows 15 0x2e802f04178083a40250206600b28059010c420220950c0a8484c0919840ea02)), (0x863592a3456170a483a18a3674853076548b68199501272472130, (packedPaletteRows 13 0x178026a10350206480b202b88124242e0855014b6205b082d8116a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6ba891032b1039467368b9a479386547246b789021812472630, exclude, exclude, exclude, exclude, color 0x5217994663a048b976452849170675482685978301132521630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47260893b873a09715307645a86429a0468298a61613121428370, (packedPaletteRows 14 0x1300574805a103d021a50170c0b8481c10960493014b6202b0229480aa02)) [(0x78315a4b96409265b455b628b6917378460248936821132031450, (packedPaletteRows 20 0x7d0006101f020f802aa804520228411408a9804ca0022815110a88454412a204b090a6201b02254814a02)), (0x692b048aa793a0471530764578b92240968843b61913121628370, (packedPaletteRows 14 0x2f400d808aa402d082e501724089011c501221150905812531015810aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78364948b691253315705647a872659346846b592902121018370, (packedPaletteRows 14 0x1f40158088a40550226241311098845c302e1215048080a53082d8114a02)) [(0xa7bb386a986125351340754668ab44537983472a2502121018360, (packedPaletteRows 19 0x56082b020d8087a803d201e840f4084a0244c0265017240b9014440a61813090080a5b08258108a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x628b0045939318ab680574684a1540584385b19321126564320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64b32318b4593987984535b9860658474a89ba5101262062130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085b134aab53279044825276986937a7ab56098b5641132021430, (packedPaletteRows 11 0x45201a811140419800c422620470c0a848341212048ac08)) [(0x2351049bab440a738892576852b3716587ba09a56781132021430, (packedPaletteRows 10 0x2f01074804a2054a01e12090444821234029880ac08))] [exclude, color 0x0a6465986312973a27378b0751ab9708ba516b8341212025630, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4398521b7a7354a62684576401a4b86278a7b68021135031240, exclude, color 0x547862b28430195a63948b4145ab96825aa17b9021313038240, color 0x935a0456948429677b7b35042895078b2927156131686023140, color 0x175872696534b75894609b8298b5438967a3636042131012450, color 0x08293174985347a875170a939ba8ba80927ba56241535021430, exclude, exclude, exclude, exclude, color 0x27890413a5065b389748ab1538ba7b59a0a67b5141232024730, exclude, exclude, color 0x07a6575825890482173819a54931938750b9619431242023740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a49709bb7a432538560754669248163a48234a98612127017350, (packedPaletteRows 14 0x2b800b808ba4055082a811328078815c302e120105018120405218416c08)) [(0x41867394345b3082765501b6ab785056748861a495a1232021430, (packedPaletteRows 14 0xb04174401a043cc01a5011202b8a03c441e2057044b8214b40218416c08)), (0x419a864b73838a6276505147b3a946705485847b9a01232521630, (packedPaletteRows 9 0x5820bc040d021e501520238a04448222112c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x254a073691834735b9076457168920689845249163125021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b9837aba82507a934075461a8249318384b974412127018350, exclude, exclude, exclude, exclude, color 0x8674367423095297309549358708564747168a9151282021630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x350962ab71a3408819406745b94a24637b874b892b52121816350, (packedPaletteRows 14 0xf04078025a402d0816811328068843440aa1217048080a53101d840ec08)) [(0x49aa1337873864958ba067458259a24603867382b951127021350, (packedPaletteRows 12 0x4c1006041301098029a1015012a501520208880c422d8404c08)), (0x0a33177986829544269293a087563940786b568a5641172021430, (packedPaletteRows 15 0x57002f0055500aa1045022a8087280b9010c422e204d0c0b82143100d8416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x735a459b62a9b74ab306745b96a420782b49394103125721360, exclude, exclude, color 0x69b542a7401973733409aba79606854779a5ba5131262062130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34791475254903b266b98a80b45a8086547b68978721123031920, (packedPaletteRows 13 0x78203c081e009a840330079400c422e20530c0a8485414260895014)) [(0x7a64164727830592495688305a5a70856474a598b821123031420, (packedPaletteRows 12 0x7c103e00aa90074409a10550106600d28069010c420e0853024)), (0x7489147626590342ab3983a0986a508564758a9ba621123031420, (packedPaletteRows 13 0xfa007c203e08170049480ba100cc022501712018844c12260897024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6b4a0415a32830798459076451a6046893b5aab321125921370, exclude, color 0x7a8a48125493b528b9655766945760483897a46021423037b20, exclude, exclude, exclude, color 0xa25341a5749473b285908a21654a08978719a78031532921430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa45632692931ba8046780463b81a908564794a157931212082530, (packedPaletteRows 5 0xba00ac082502165007108)) [(0x3574183a9b8206b7a65ab07989ab30765484a598b721132921430, (packedPaletteRows 10 0x16900b4080a020cc01e4043108488114140a0855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x813442094b9b80157653aa65b3075648b98a450631212682430, color 0x748104276587455990643a681265a01735a892a132123036540, exclude, color 0x3518b6727596423845842907981a356765b87b7021134041520, exclude, color 0x56176a3b4820548a8b839a48134356ab9354b39021162021580, color 0x0614758489283b96730b4a9415576048956b78b321152021630, color 0x6823537456b7435930875a86291b48a6b786a7a042215012430, exclude, color 0x354179a975a304652048948637086547a5b827b821132021a30, exclude, exclude, exclude, exclude, color 0x470a2142537854b8986a3167395806476a59189031212672530, exclude, color 0x3867197a24a03868480691a397086547a974670521132421b30, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84ab2a315b7358a765b6402713679075648b58649721132041530, (packedPaletteRows 10 0x2304118084a0454808a240510238603424020897042)) [(0x83471679ba52a39a2989a065631b7085647751ab5901232621830, (packedPaletteRows 11 0x2680230047480498024a012480920218885c242a0493014)), (0x391b7438b8a84a32765051465a469670548a86b74601232521730, (packedPaletteRows 11 0x16080f01135009a404d0826808f30019015c302e1211048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7913435a78847b49b830b9ab5a1349a828ba556021172021430, color 0x9537280276486a63a90675146574a958a89578a101242142360, exclude, exclude, color 0x2975a714598ab8a914075a31b408574687a4959301232421830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92451934676a802a76850284845730865476b749b831132051630, (packedPaletteRows 10 0x2704138109c043d100a8403300a8900c421e1815024)) [(0x35a9b8495627013972526084183a90865478549a7041132628530, (packedPaletteRows 14 0x2b4001404b98054a02e2817120b8885c422e2097102686034121a0853024)), (0x64951bb573026a42a955402787a490765487942ba231132091630, (packedPaletteRows 11 0x360823010d802ba40450206600310878811c302e1207048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26b1a34903954b9426768525a8364a98509baa8851132021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4623a074856831794a5760a6769159850371852a5921312032460,
    color 0x6598a247946034638a543057751a80619789178aa712213032640,
    color 0x04a1735a3249536486298760928461757604895aa821132071530,
    color 0x4821537963a30a749a8452a856975186597798a25601132021430,
    color 0x729a80456a4831962367902a9458a5670484a6279411512085630,
    color 0x4a56023726a381407798aa498349a076548978465611232982730,
    color 0x0137859334982546a9794073a6847567048475196a21262081530,
    color 0x87a96541a6429a764534098519274206873537863701125821640,
    color 0x019554073a6a25034264868157837694698507a67a91232821430,
    color 0x2143a05796a793839760813a853966840a97a1855641252021430,
    color 0x105073687948a2686496754059241a30518284a34a32127917360,
    color 0x930835586729043a62824076476980765488597a6a11132421530,
    color 0x0579148a3a42a63796835836509723508a7a25945641126021430,
    color 0x48731058a490724368a979263a5a96a9540296485631152021430,
    color 0x75149378497a0396865021a438a47680547895a25a21632021930,
    color 0x688a72a429337159536305794713a570648a46981901212582630,
    color 0x092485a763765144836a6059517286490589384a7a12213032410,
    color 0x05848947613275a92a7260847a41958604769548a731132026530,
    color 0xa7240a383579315786594409a65682a7460a56548912231012730,
    color 0x43a59a165972089318952047367847605486745a3612213047510,
    color 0x1a487389895923604276517a345a850674869145a501232721930,
    color 0x964560433572381a4a808967a427973509a8a6255912128016340,
    color 0x4a9816378962a57a9680725474598570648624a92531132041630,
    color 0x731a683572896a454874756092a1762359886943a901124021370,
    color 0x7a1735389039745295a806729568a640879a28965641132021430,
    color 0xa0150934609743a67a476852539a6467590947688a21132521430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2180] treecertify1042_2180 (by decide +kernel)

private def treecertify1042_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9153689426802375a47a1a68587296a805497751b431421076320, (packedPaletteRows 12 0x9d0006100a900728088905444020a04c4056105b022d8096a40)) [(0x0b5342464857819a667a55b0a36958970134a9a41612312032450, (packedPaletteRows 20 0xbe0056020aa017480ba205d082e811740479203c5022208f0c078283c121e084d024880a5308258090a40)), (0x036784152899423865796807b952a6579308b165ab31421071320, (packedPaletteRows 16 0x3a105d0212600f20248902442122093050b8244c109a0284c40a6103302298088a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x783b42139784a296b386509552987a53896165736501421041320, (packedPaletteRows 16 0x7d003e082a8097300b9015421020a09048482254092a0294c40b6104b0225480ca02)) [(0x637712848a5b40a369547065a36511548a74b6975a02132912430, (packedPaletteRows 16 0x6c1015400e901744079405c902e281510828815c302e0a17048b8220c091d8110a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23b9418b534027697685565728897a461867357031421041320, color 0x326818747a0735a654a696a5387981655862494102132052730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76a32958760189359ba867a5645ba768387a6ba109212012390, color 0xb9872b474b637a198a0653a68b9384b7a467856101232032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70316847b75358496596290765b249510764a962a012183231480, (packedPaletteRows 10 0x1f0057480b9405c210e0a0704286201b082d8094a02)) [(0x4b6186478a4398057573970a2560572b4a89a582a012163231460, (packedPaletteRows 17 0x17c003c202608130057500ba205d082e810140419404c808e0a0704296201b08254814a02)), (0x896a96457a10378244b39b0925614079b5a3548a5012163231460, (packedPaletteRows 12 0x8e0056802304118049a0454c01e5001240b8883b102d840ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x82543768a9947034150a5976a08243796724856112365032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01364742a6148950797b9a85b61392b564027ba35612537032410, (packedPaletteRows 15 0x552022811528069013c442221090c0a8425c14120850c4036045301214808a02)) [(0x1a4956b2b983027a6257054679b093754ab87a595832141041320, (packedPaletteRows 14 0x2b800d500aa4055021a6017280392034441a208d10238601c10998114a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1a4858756a053767706462a80936845a3765ab8232141041320, exclude, exclude, exclude, exclude, color 0x847307915a306459a998765a21947a304726856212358032410, exclude, color 0x78840b2693213a6b9a0a52484065a9b73978556132451014320, color 0x1349350a638567b85896579280479b36978b37a024171214350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17385623b593428289a09b946574987653aa7b865602141041320, (packedPaletteRows 16 0xac013d201e840d300a90134481a22070c0b8424c120e0841014b61053022d808aa02)) [(0x62048a708b31379b193065574b6395460a7735989524121614320, (packedPaletteRows 14 0x1b040d802aa8015200a81153004901544416211510288425c09298114a02)), (0x124b585293868a573a9069a96b24793ab58389a45602141041320, (packedPaletteRows 16 0xbd0056020a841728069201c809e2411108686034110e0841014a61023021d808aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x320a690861738a418706557a318540679542669142132752430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32471a9273ab78350b554b278953a4b7a657365901421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4852309b93407684aa945789b8a7262ba53801655631269021340, (packedPaletteRows 11 0x560813011148038900c409a1097048780a3b10158116c04)) [(0x014a983b4b873824a3795870625ab2970358ab195651241021340, (packedPaletteRows 11 0x350226600f240988834421e180d04878211409298408c08)), (0x9baa058975b2b473a3294478641a9587130a91658631252021340, (packedPaletteRows 8 0xc805d400e840d408ba0204441a090ec04))] [exclude, exclude, exclude, exclude, color 0xb251735405a689498a6028ab43a06b842776b96321431021530, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x825a4767a551b23919324ba920a779b4a3b5636030171410524, exclude, exclude, exclude, color 0xb47158b56762a362a3274a3b453016478971b84081352021650, exclude, color 0x0783a98b274b69923480a6917341ab8069a1856143572021430, exclude, exclude, exclude, exclude, color 0x3861735b9763245b64295705689248573b8a9a5041701201462, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a79704b89745ab286305864b971938a07bb58195621245021340, (packedPaletteRows 14 0x2b80078028a4055082a8103404788834421e20490c068241409218416c08)) [(0x124b69a88757b0a953b07847625a083b675386545632141041320, (packedPaletteRows 13 0x3900ac0215100a8417202689034441e0853024a80a4b40158408c04)), (0x963a249838b573945b70567a56816405b878b5a4b812132012430, (packedPaletteRows 12 0x9c103e022700938022a8035201a841528028810414060486c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98a623345439a1b58640757659814758096ab986b501232162430, (packedPaletteRows 9 0xf808492054409e09090421812530829810ec04)) [(0x63072896b49703ab156075179565a407196a569b8b42132a12430, (packedPaletteRows 13 0x7c002a801d202e840740899403c80ae240510248602c21120857024)), (0x0b469176b28a705a3848b93578b495a83b7178545621351031420, (packedPaletteRows 16 0xbe0056080300935002a2034901a405312098844c408a180908428281412298812c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x37923845a1675318b6570658b9b274964769896042131012430, exclude, color 0x413ba249907a4878292a75833987b54a8571b56021951031420, exclude, color 0x543218769085a785076785629260a7451678460341231921430, exclude, exclude, exclude, color 0x02635478a83749879a90275a8697504a24a9556113852021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9ab5716413680473b63b805a487a230a67b27ab55624121021340, (packedPaletteRows 14 0x2740139009c204e082701138028a20550822480f11088604414220891042)) [(0x0761389ba4349850617658a79427b267190b57235632148012340, (packedPaletteRows 8 0xbc0155202a500d20248a01c482a1815084)), (0x123560b4ba8498673a8690857295a8a90b697b325634121021340, (packedPaletteRows 9 0x3900ac1025101e811320268843440ae1809048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04748761b59259638a28990a3a718a4706b69b545613252021430, (packedPaletteRows 11 0x560812900942089803c80a2221110888815c30061083014)) [(0x865024a94b73b7a029347065b181a0894b7a7b597621323831420, (packedPaletteRows 9 0xba008c1046009a900d4406a100d01125017108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x48ba9085a326b0a4982b0656290481671b458a5312315613420, exclude, exclude, color 0x08b76a949a792548a6a062519247308b5483a65131726023410, color 0x31ba794567246396734ab2b9602147897b96aa9051353021750, exclude, color 0x437096279b32b626878a0b5860b831971563758912414014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a75814979a648845a6053624387a09b9a41356212735031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1496326568729730a7b085a829b80b43697b5a785734121014320, (packedPaletteRows 10 0x70815808bc012502265013202a8841c408a1811024)) [(0x46788a3297b2089653b107b529a09548376ab6515612451014320, (packedPaletteRows 11 0x268013010d4806a043cc01e405112088884442222057048)), (0x79230284a39682537ba1608549a307b895a498715614571014320, (packedPaletteRows 10 0x1f01154806a2014a01a480d0c0682434111a0847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x521939a98b8574b547681a49a7b851907a82336042132012540, exclude, exclude, exclude, exclude, color 0x45a379875301b94615b08967a502b7952576389632141012340, exclude, exclude, exclude, color 0x146232b5096a87b560b58a42304a6578a576397734121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37691728ab32b09846305698ab440865397ba5985651421041320, (packedPaletteRows 11 0x1e0086a00f4807a103d021a500d202188114302a1085048)) [(0x39798b135262408b739065a452740859367185796561421041320, (packedPaletteRows 11 0x56020f00574209a0444c01e5011120888844422a0909024)), (0x1785205b637a39b389708597ba84983a057b39675624121014320, (packedPaletteRows 13 0x3820bc01352012808d280a92044808a2109104686034212a0a15042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31470ba285baa863067b4a268937604a7631565921421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b3a167a8453209697897a27456049a3758a37985621541041320, (packedPaletteRows 12 0x8c0406012e90174406a105d022e8087300188124109a0481014)) [(0x2a871a956342b7879b50656b72a4569b037ba5365681421041320, (packedPaletteRows 12 0x3c204d200e8815420aa024ca00e481120208880c408e1809024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a87a256706358487607b641829374a8b513a56121425041320, color 0x25786824013a7534a9a495646a93187043926971067521a2350, exclude, color 0x14a589a6305297766088425609768a35783a456232141041320, color 0x3147a2380867a89706a64a828960a4377591356921421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x049258a74563270348975997a68a8124670568146112313035490,
    color 0x758304686970235a12675479a913681a057465649a13212428530,
    color 0x783680a5457a274382a6406536179496057591869511232021430,
    color 0x945560833710729a8a3947644658137a650687232a12182051390,
    color 0x413872567859023a6a8935296783a789456659175601421041320,
    color 0x728a43698a3409157659063918a024a98755a8426511326023410,
    color 0x312879a395a0346a8750895487a4a908735769186521421041320,
    color 0x08433819a3449570627a47a89265a1a7652305735661258021340,
    color 0x398a82612a65194467a5071937a74059386a79466001232532410,
    color 0x57376a805206894349504381a27490165789657aa812163431520,
    color 0x75a508974263a48a247065689574319a087847393911232021450,
    color 0x7328a0438a60497853a5695649612293a8065a735611245021340,
    color 0x049839a16572a73695298a50645758034a9435788711242021360,
    color 0x03a974653942853972a9066a71417a860358513a5641272021340,
    color 0x83741089a739a7865130a592a613a649078478535621925024310,
    color 0x84934172409a8573768a062a861702a9348657945612315032410,
    color 0x32879376a20a479a836085948264a503876659a35611421041320,
    color 0x04786385394475021592489a25716a61089759a89012313673420,
    color 0x1432293a865489607a58678561a73542a76974515603218012430,
    color 0x2478479a385a3560989730686549038a157563276512142012340,
    color 0x38946792457034a597870629638802a6149a56475612135012430,
    color 0x3425126a483984667a897a867955320a798a87327901541051240,
    color 0x13a46779830a68257830a948295897034a6963576521421041320,
    color 0x3a2946a75018a3985675066358718056497967a57042132912430,
    color 0x4915a33760a37256758908748698067a435a35965621421041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2192] treecertify1042_2192 (by decide +kernel)

private def treecertify1042_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x345677189ab0945a8b98407a29846107a586bba75621353032140, (packedPaletteRows 15 0x1e081290094202a0434c01a500d20278903c42221213084b8210c092d840ac08)) [(0x024a76814a53784791585760b85a91390756a96a5621342032140, (packedPaletteRows 15 0x56802f010d5002a405d020e481320268a03442221207048880a5b08118116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x38b7591428943ab9a52a8b0a45b8815b3916557021342032140, exclude, color 0x493151a289378bb8a77b48945aa0b975187b956021532032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35679684290845b941740862894a07596281756121353032140, exclude, exclude, color 0x7b59178a8360486906548852642094653794264331121027380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b9a136493247ba25883079b71a53a80756957a5641212023410, (packedPaletteRows 8 0x8c084cc012501105068212b0821810aa02)) [(0x0188579345924b0b9269b586a36183b6950624855641312023410, (packedPaletteRows 16 0xac043d402a810f30069013c501e240f11078843c408e1085050a8243b081d810ea02)), (0x43a6818926a07b4a75bb37899b46a71b86a891a65601242032140, (packedPaletteRows 10 0xe88074203a041d0106240f08408282b082d810aa02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x865938779804a4710654821b974312579236557103126426380, exclude, exclude, exclude, exclude, exclude, exclude, color 0x389b47858632a4165716062b57754ab8b57a416201321035420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0832471ba756b7a9846370651a84568207ab96435621213032410, (packedPaletteRows 13 0x178028a404d082a5013120788124211a090904498121b08158092a02)) [(0x093641587428a74a9b737085b192579b04a489a35621213032410, (packedPaletteRows 11 0x5608269011440698034a01a480d202882444110d8416a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x41365b882737947845907b6a68754b622946556021813032410, color 0x347681a7849374ba9669016520596847a49765b821213032410, exclude, color 0x8576b01a28b043a8057487841a34b27624a5790321125465380, exclude, exclude, exclude, exclude, color 0x9556018274837b378a6b95016507695a7395aba421213032410, color 0x47b58a7642038979b5a3056b205674ab386ba56121213032410, exclude, exclude, exclude, color 0x075812849368831a396501656450a79876954a5421273032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a69192274b48a73b48b3a8579028b576a9ba865601213032410, (packedPaletteRows 14 0x1f04098044c010d401a600d280b9200c422212170480822530815810aa02)) [(0x438691a227bb478ab947838a16902b74a86938b65601213032410, (packedPaletteRows 12 0x4d0026008e840d28098815c142e090104456102b0215808aa02)), (0x32b62147478ba96948a7b8a91b20798a4b285b975601313023410, (packedPaletteRows 8 0xac0446008a840928069010411218404a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x413676a7a50947a57889592516a468973894a56201213032410, exclude, color 0x948747665382a55a387231a90234a675a759456101628023410, color 0x62443a71389a85695479782b0b78a4367a648a8302121061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa78174595a6b9a0860617229b78350627a89b5a66021434234510, (packedPaletteRows 11 0x56042b01078047a101d012e4817140b8281c110d810ea02)) [(0x40768b4a5627350a58a54b238163b97a2101576a9021234134780, (packedPaletteRows 13 0xda004c015d402a841730088885c422e205109058424414258092a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x30b957a897246065a75297429b6ab57049b6750121343143620, exclude, exclude, exclude, color 0xb03974aa6b9750154ab7627863369152a049b50621234134970, exclude, color 0xa0739a8846706b852712813b3647b82074b6a5011234a243610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137874635bab40648b29348457a6b8a567109155621653023140, (packedPaletteRows 10 0x2f00913007940549022211110228284c108a0294c04)) [(0x2749653145609a8a814b70a639a74108a95638975631252023140, (packedPaletteRows 17 0x5820bc0835401e900f4207a0224a02e220d108688124242e0a17014b6805b08298116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0655604b4a390583a148326a429b7894509a819221191382560, exclude, exclude, color 0x025683a765b8746449035947523296a05887657131121023640, color 0x025369aa35b6647178063b362997a3b0524b719521191072560, exclude, exclude, exclude, exclude, color 0x2397a834680b24a94680b39596387095266575614121b023410, exclude, color 0x087153a3a6299a24638908296a296045baab656441513023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07362892aa45985a1190b7371ab489573bab29785641532032410, (packedPaletteRows 12 0xc025e009e840d280692034808a221710248425410920494c20)) [(0x042b8138a9570659719a522379878639a20a795b5641385023410, (packedPaletteRows 13 0x158024a4025101284094043940344822204f084780a5308298116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0923146a8475653879620178938b9643a327956241515032410, color 0x082957a6a47035962975883663724580475895614161a032410, exclude, exclude, color 0xb236579aa91789058478467191748036467a559302125416320, exclude, exclude, exclude, exclude, color 0x0268679a48759571193807a628403a67a387256341525023410, exclude, exclude, exclude, color 0x02787b9437a5b9290a8b398a38ab90474792b56141312032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2867905a368094848a1a437bb9745765a9015b765631252023140, (packedPaletteRows 14 0xb0415810bc04250822811330039400c80a62217108988154241e088f024)) [(0x087a19364932a40b26495a67a8159385690639755641212023410, (packedPaletteRows 9 0xfa00bc10452022881142079405c482e0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x291401b347089548b9a73948974b5a1bb53a756731252023140, exclude, exclude, exclude, color 0x48953983ba74a71bb018918a727a48952974a56021323023410, exclude, color 0x389075a6a8961a2420b95927187350baa528756441676023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01758469394078468497aa97466728909261756231535032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0568157a3a92430a3699745683a763b4810b41674921825085120, (packedPaletteRows 12 0xac105e0086a00d280b90114500e120f08498285c109e0493014)) [(0x0a981396364482b64b527850ba97540862989b4a5621313023410, (packedPaletteRows 10 0x6a015480aa103d0126500310878823c211e088f024)), (0x03a845177a5682a9346279401355670398ab49838921514027610, (packedPaletteRows 11 0x56802f004d4409a1034902a4049140b8813410960485014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x06375849a52760a41684389456438a70739a849121521075620, color 0x749a38039b074556a0b48b4a280a7b455b87284121323523710, exclude, exclude, exclude, exclude, color 0x0a854264b36264b1570383a4869350a4435b919921121085620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa149384a8760957b6260587561260a59487547969721313023410, (packedPaletteRows 9 0x7900ac0856022b005148049405c482e0485014)) [(0xb489135636709475a260587a1b260a9458798246a721313023410, (packedPaletteRows 9 0x17a00bc085e012f004f408898044a01a0485014)), (0x367917954ba05648b2605895a87504a6297a4b69ba21313023410, (packedPaletteRows 8 0x3c800d401a810928079010c422a084b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x890307b6b4207446b49787b4393718965069ba9121312823640, color 0x63bab2446519377aa51b0297653574869768a54012421096320, exclude, color 0x3849a68b7a29046b6575817674056892a729590021313523410, exclude, color 0x46a03b939b469a27845891471876a2b0b62187a021313823640, exclude, color 0x944135939b74a826058871a650b642976b279b8021313623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01932579a8740b5a83972a67815483a5b70a27935641512032410, (packedPaletteRows 12 0xbc105600ae840d40889205c481a210908488283412220849024)) [(0x0683124573b479538790a5a2168287a9043b7a565641215032410, (packedPaletteRows 13 0x15808bc0135201a84154086a0244a0224053120b88114210e0907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01439752a370859a38795628199a483097a5656241215032410, exclude, color 0x0a7269643985653797b17b864820579683ab456241513032410, exclude, color 0x764698a58a139405847a426929473086923a4b8301121726350, exclude, exclude, exclude, color 0x012a8473b035988927ab721848ab29702387456941b13032410, exclude, exclude, exclude, color 0x037186846982767509aa9137936a704848a7556241312023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2784a039a93947565140467a39a86832a60797685611525023140,
    color 0x4351701864a08248a969873a29a562689107369556a1243023140,
    color 0x3249858a49685406274a09527a60963a7587a5695611312023410,
    color 0x0724394739a8a509415a72658a7a8534970279845611382023410,
    color 0x0837694895a4250473a789a215628964750574386511623023410,
    color 0x41265394a834878652a76989a1730769a4897a825601312023410,
    color 0x782560374a90489146aa34862958a98713250a575631926023140,
    color 0x028a145737960854972659a913763984570975a25641312023410,
    color 0xa890061853095453a9376a12a475762489078a966421213732510,
    color 0x0a247185769859a46750a21369a487a3056296475631312023410,
    color 0x02631a5747979a495482703889136468079a84925631612023410,
    color 0x02837a914762598a485976a0837396054786574a561132a023410,
    color 0x086913a534aa6474997052725898574906a4a2655621313023410,
    color 0x0a69137838425a724729609816724607a98857a65641313023410,
    color 0x495217a463470a35880659657980a854672968257821313032410,
    color 0x0547212a6a680947618a573a17563457980795435681232032410,
    color 0x4873257a35609436734906755a18789604153896a612212018470,
    color 0x28973456743694a8571a90854a38217a863128975601625023140,
    color 0x1a65a463357874073989076339a072549a8568124821421026530,
    color 0x132774853584a909546376a87128269457a694a85601213023410,
    color 0x745620933a8469a85a985093278083497a687a656512121013420,
    color 0x17899a74243573564632a992a16a42560972a7685601513032410,
    color 0x6a15973867458a71482056935a209234a5728a695641398023410,
    color 0x7213a937a6840952680795a71820a345972283575641616023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2240] treecertify1042_2240 (by decide +kernel)

private def treecertify1042_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa8739045b472683b2371369b68a51745b89604650501252124730, (packedPaletteRows 16 0xac4056082b020d808ac024d4022840730098904c4206120f044180a5b20258412c08)) [(0x71006485b393604b67994518a35b928976b404658921231b21630, (packedPaletteRows 15 0x2e201f020f808aa042ca0124047140a8842c212a0905024a6405308158110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1365a7985427836a95a742974896546a2846589002131214530, exclude, color 0x19563832a90897782676ab9752a067853987656234151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2760a87b167043a853b3065b98a515b90786a4651a31212542730, (packedPaletteRows 11 0x4e022e900f420a980544826210d0c068242308118108c04)) [(0x2670a07b17084398b953495b9546159b876404651631212542730, (packedPaletteRows 15 0x46082aa00d4806a1054c02a2815120a88854422a208f04286203b08298114c04)), (0x92b7645160a83b4a69285092b359630a8b9564655821341031720, (packedPaletteRows 11 0xd200a810f30079203c80aa240309038123b101d840ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96a057715783466a28106823b72989503786ab5421351031420, exclude, exclude, color 0x54763ba88a178167b7062367ab2058b6a346519032151253870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8762084931530987425b9b95761753bab62704755641239021430, (packedPaletteRows 13 0x118808c10460423010744069803480aa2097090a84254112a0495014)) [(0x0982a5b7513386a7443781936067892209568b795641251021430, (packedPaletteRows 14 0x2aa0074409a1044a0224049120a88834422a208f09078421c122e0845024)), (0x0b9389b458628347972a4193a03715aa015b86ab5641252021430, (packedPaletteRows 10 0x2e900f420ba0444c0264051120888454411a084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x534996825b0483a48b067457b64160973815998213212016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b8783351aa49508697410ab39b707a9425887b5631521021430, (packedPaletteRows 8 0xbd0056101a840d120788854122a084d024)) [(0x8a2b348b4160759b395b610986652729054ab4585931231021430, (packedPaletteRows 11 0x4608230095500aa4055101e808920278823c211e048f014)), (0x2148849a5b3347608796ab031997a079b42866ab5631821021430, (packedPaletteRows 7 0x56202f0215480490144422a1215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x78ba453b1423852357586741876073814947aa4061212026350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a35648961408967345170847b89280237569b7a5931621021340, (packedPaletteRows 9 0x15500aa403d022a8093280390134422e0851024)) [(0x0673ba43ab6281a09468594b9b854169387505b6a921312023640, (packedPaletteRows 10 0x1f400f30079402c80ae2411110b8820c210a0a05042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x17b4505798023a8b068452584b380a2497a9869932121a17350, exclude, color 0xa17046647506588b7b8a25983a48573190284b5321312027460, exclude, exclude, exclude, exclude, color 0x28509b38b703a2681745649a6ba43768b0b6156713821014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x836a4a77629139ab17505647a7425526034989422403121516370, (packedPaletteRows 9 0x11a008c40460823010742069012448161097024)) [(0x847698039b81437516b0754665249a3965248b952402121518370, (packedPaletteRows 15 0x46022b0087480aa023cc00e501720298904c442a2095084a8225c10aa0481014)), (0x3875b341948a20398a604a7b629742079a8b64655a61231021830, (packedPaletteRows 12 0x7d001e0222a003480b9803c901e4057108184854122a0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8a947a7198635a3405648274ba3260549747b69103121527380, exclude, exclude, exclude, exclude, exclude, color 0x9720981b8384a53a45a53908b22056a9b845656631261021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8273a606917089439a8504269681a04975368465b512312432710, (packedPaletteRows 5 0x1530079403c80962215104)) [(0x1b940763b723854674a8046b4928628697035a595653121021340, (packedPaletteRows 11 0x5d402e8417408ba021ca01e481520288483c141e090f042)), (0x2a34146486b270a5a397089496ba50957386a859b573121021340, (packedPaletteRows 9 0x58082c023510268107240589034301a0a0d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x045786a8812a952653780265643475601993b69132142047380, exclude, exclude, color 0x9687453627912a377b6855318b1083965ab3aa6051212028970, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x41987347a52308951964a6594a236872a9618564a801235062130,
    color 0x947686785193a8402a694108473a5043576297595221231031680,
    color 0x3126534849a90478328a571aa97624a8975627265601531021430,
    color 0x028975846a5357a01a4697288394651367490749a412132032580,
    color 0x2693a578379834197485034a76149148956a7465a501212062830,
    color 0x6a4050973163768492987156808253a089a425759a41231721430,
    color 0x2649987a65383a985733a01773951170684954655001242142630,
    color 0xa6852a7217430968756530481693a097481a64659031212452730,
    color 0x2675496a7108374a9385391a389a6745689104658a01242152730,
    color 0x798404a68a920537492733591aa3658a679404765611262021430,
    color 0x8772953134904987a3984a0673a8225a086794655661251021430,
    color 0x677438a89a123504727a05689536a189046575890a41232621430,
    color 0x237036817a54273987456a89a98566a5098244658501231421730,
    color 0x042889734793a48325aa73509a7656580a2794565611261021430,
    color 0x163466a38095784a89590a567289a25a093688525743121021340,
    color 0x6497398a574725a432a8613780893a6a518764695601252021430,
    color 0x5668039938430754a84a547a68982a54621907a92912123016580,
    color 0x7384387981a2a49076294a56a759319a645874585601232021430,
    color 0x25670739384506847457862a843a946985130a533912192012570,
    color 0x1749257946a9835758983672a648752a4816965a3801010204572,
    color 0x94a50a42940138767592975a738163875a9408755612312032410,
    color 0x6538418350346974795a079889a629410a52679a5621237021430,
    color 0x34146a1580a3794568a4056895a867860359a8526723121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2306] treecertify1042_2306 (by decide +kernel)

private def treecertify1042_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x17545362ab707a598a6478b264936ab32469a643b420131012570, (packedPaletteRows 14 0x708038208c084e021e810b12088882c408e1081050880a2b20158410c08)) [(0x1475837698404b61a269aba672986273a2978743a5201310b8460, (packedPaletteRows 14 0x71003820bc08150812808b30059402c90262111102384204142e0296c40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x97653765941268145630a7447a89a435782478a032121013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab374582876320597460574684a971634a856a396b12125018370, (packedPaletteRows 15 0x5620270401810ba805d202e88134208a045d0112600910218120405219006c20)) [(0x682395813b5503979640574647ab8246738ab762b840121921350, (packedPaletteRows 13 0x38806c045600a2900f42039014c44262113102582454108d9004c08)), (0x5b2a19831656078495a07645768592374688a6329830121721350, (packedPaletteRows 11 0x5f00130417500ba405d10128417408ba0254a0122404c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a7749616620a38b95806745248a992b4a8389b78a30121421360, (packedPaletteRows 13 0x178205c042e00aa901742048902440a6108d048980a5b101d840ec08)) [(0x9a84b3917320b78859a076457ab56265ab85ba896430121521370, (packedPaletteRows 12 0x9c084e022a90054044980249012405711038221c10898810c08)), (0x1b4989b76420a383876067455a24963a798297a6a730121821340, (packedPaletteRows 12 0xbe002e022e9017440ba102d022e808924058844440918414c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x976b16420a358436068472b8493278a57a896b8a30121921340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94a8652b284139745876905378376279a467468b5610215012430, (packedPaletteRows 14 0x2740178809c084e00ae9015300a9405480ae121708408280c11060851024)) [(0x7834951b148239645a8b705368687169a474976b5620125021430, (packedPaletteRows 14 0x1f1015820aa10450126600728098904c44262117090b84204140a0885042)), (0x789539b296313a078a654086454a663a497ba6595410212712380, (packedPaletteRows 9 0x58807c103e00a2a01142038901c40860883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8983b4194a7a9503452097857a8b078465a4b726521132021430, (packedPaletteRows 9 0x17880bc081d4016810328079204c808e2115102)) [(0x73289608a5615b4a345064176b438574068a4516b012231a72530, (packedPaletteRows 12 0x7d003e021f00535008a404cc00a501314098904c44262113102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x178693426b03b58795a72548574936793b27a56240161012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a7462339b558419581065472b59ab962788a67948301210a6350, (packedPaletteRows 13 0xfa002c0435402a84154047940344222204708408285c112e0497014)) [(0x9634a48723540282a830754656a7917635883695b510212917340, (packedPaletteRows 13 0x138809c104e0423004d5006a102d022a600f280a8a054442a2049048)), (0x893464a513740181a890574676b89256378a3957b720121625340, (packedPaletteRows 11 0x46802300534807a044d010e600b28068903440920915042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a65352b8073b1a968a74836189745b284a437658910213042510, (packedPaletteRows 10 0xb0115408694024808e240f0905842041416048f014)) [(0x25943ab6a17468bb87476930a5b13864a3b437650910212372410, (packedPaletteRows 10 0x2f04158085a802d0816809328099204c80a2108f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2489855306573a38a997481564a978456347974110262062310, color 0xa8069598397124245a8a07534a6a58944376557110232436910, exclude, color 0x23b57864703a794a0648b548968a346543765a8110212952710, exclude, exclude, exclude, color 0x24033805a6b99b8aa89518a657b9a8565376469114242523b10, exclude, exclude, exclude, color 0x49315035217465a47936556298237690b7a69ab01a424723150, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x347793a815302864a98a5a4975a27269378568796510125021340,
    color 0x1399a5458a670453263795464726aa63947247a88602121071350,
    color 0x8260aa9938717345217657407248949a6585984aa430121518320,
    color 0x14293746a9840a5a73905846268598a3257597a87830121521340,
    color 0x83952a7628404561956494a5187168a91a386347a710232032950,
    color 0x79384a6a68997056a53507461268a203478847920531125421360,
    color 0x92a415a17763908479660745a86940462585264a8533121021370,
    color 0x204155a3773249689a765840a8721198a4797a484630125815320,
    color 0x933416aa19802874387a9607454a78679387863a5625121021340,
    color 0x4a23309567a6780a3859470645974039168a14599812215612370,
    color 0x0526841a874736a09455796839864935160419756a12237032180,
    color 0x15a9984867547033765507467246a092548683294a23121018370,
    color 0x2503581a9497a38863761970974a17a569834765a810242642510,
    color 0x430685a67189a539186657408759437924879346a220121417350,
    color 0x9a24367a318023597467a6514859486756a296548710231021a30,
    color 0x034a24352783965a16485958a05647938a4a86178710272192350,
    color 0x12873a4794a2439586a57916a368748609a9856a5601732021430,
    color 0x5963264763804258945983474289a8a216535a76a710127013640,
    color 0x945aa641953093876380754685a97327458436756820121721390,
    color 0x0783937452a5413426a7586068159a8765354a683610212927410,
    color 0x02248a8396497324369567409586a3561787a3588910124a15320,
    color 0x73159a138840a36956a067454a8693a5278586476720121421390]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2308] treecertify1042_2308 (by decide +kernel)

private def treecertify1042_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x02b1496743937458a62a78501995b5813b09aa52ba31742021340, (packedPaletteRows 11 0x36081a840f280a881442416108b024664033102d840cc04)) [(0x245a83968b10486b339651705979a9016a5b8ba75631242021340, (packedPaletteRows 13 0x58402c1025401290094088980444822204d09098421c092d9014c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x427b56784180a943938a256a9b1938b57a69256051142021340, exclude, color 0x9473361569657852876b54929380147293781a8041215024760, color 0x02736ba4912a03694a984577b91539b87087b5643112a021340, exclude, exclude, color 0x489873195703984637657508a6420a3789a9556221145021340, exclude, exclude, color 0x635159716b5782847620b49a8b3940862797347082131231650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0726438948b2b95381517068867a596307bb95765631424024310, (packedPaletteRows 18 0x2b00978027a405501265015104b8810c242a1083050282414110a0855024a80a5320298404c04)) [(0xab6354a853b1286435b086457a4240913879243b6b0112682a350, (packedPaletteRows 13 0x15880ac08560127004f408ba022cc026404111078244c109d900cc20)), (0x57214a336896397a86707548b9229401536936848401128521370, (packedPaletteRows 12 0x5c402e0817004f4084980345012240d048a8125b202d8416c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x674953a3221630a1ab808645b8445096837a34798072121517320, (packedPaletteRows 9 0xd8206c013d0216240910458815c12120488c20)) [(0x7451a945832b907b8750674562890ab14382983a8a31127021350, (packedPaletteRows 14 0x1380178207c011d10128409408a98054482a221308468244c09260296c40)), (0x457b089163a1675839429b406b99026745876428a821313032710, (packedPaletteRows 8 0x4e002d4016811724079014c2129880ec20))] [color 0x549b3716287405a7897054985b0a73b839b8a6b234121021340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x518348a92641243786537753607385a94956a93071212028a10, exclude, exclude, exclude, color 0x088594153a162973b6a7840ba550a72b245b896421313034210, exclude, exclude, exclude, color 0x4302b357960b8b4970458b7aa508937b3675498121214572310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04953a8a41728734567291908678a869057b21795631542021340, (packedPaletteRows 14 0x2b10178026a1025022a501720238901c40aa121508428285c10a20483014)) [(0x07a3946143b28540637a54975ab6983a790657b35621125021340, (packedPaletteRows 14 0x2b40135007a403d02266003280a901444126204308428241410a20491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43b37a65a120b947974584579a19b3a7a97b656021125021340, exclude, color 0x532910678a1463485a0674519aa927687a46994802215752310, exclude, color 0x04587994a78245a78329017b9a1b805a728a956331542021340, exclude, exclude, exclude, exclude, color 0x09539b84a78345a786190674766710587268956231542021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x031375bb47a2749836a8b09a4659a8310b7a679b5921142021340, (packedPaletteRows 8 0x8c085d2026808d120884814140a084d024)) [(0x06975a813b645310a3928796a7976938ba0b43688921152027350, (packedPaletteRows 13 0x178025a8025101a8109240990124502e20490c018421414120909044)), (0x8167543a67b2ba06397ba05946530ba475175ab40431242521360, (packedPaletteRows 9 0x11a008c4016102302118048c010d20262413024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x053745a36b25a6049b821b9376b359a0149ab49612741017520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83936482b871a765973a50184650a5943b774ba9b701242152380, (packedPaletteRows 13 0x58808c101d201a6013280689034441a208d102a8482412060883042)) [(0x7359947248a13a9b37805b184658a503b17a8b376b01242152340, (packedPaletteRows 10 0xb1013500ba102c80a6241311098824c40920903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x189557782a4969ba06847a7843906275573962a302121615380, exclude, color 0x01778bb47a91396aa549089792a038b74893a56231214024310, exclude, exclude, color 0x785a3634790a4529859081649830896a6819356121542021340, color 0xb0630a843263499ab71086752376a089a97b878412241912340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x958a67172103984ab9503a864652680a7193879ab712243032140, (packedPaletteRows 8 0xaa10250216808d300689034409e1203042)) [(0x08a96b771263894374ab38904651a9087245842a9b21163031260, (packedPaletteRows 10 0x1700514208a0454a00a480b20258813c242e0a17014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x821446756978123657593b85479560185398b9a012623034120, exclude, color 0x7a98644a29682b4810594b83690317a83617a8a031232721640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x518075670a49765293856465294681a084697a7321143038250, color 0x0689a72984a63a57940174a58743906a71a8356132621041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x27a139a9857601853a78441a5643648a759854794901262062310,
    color 0x8765358a42621a4099405783986403657893a7486712121035420,
    color 0x972569837414836a835607524651356a798257398a01142021340,
    color 0x82957494a5804368997a36201aa67301a65893625611842021340,
    color 0x0138a439487567179566205882a37a560294a5835621714024310,
    color 0x02376a5473284098a97798a5456a86957309583a5611162021340,
    color 0x0789a2756512a43134965840a984a308657845799632121017320,
    color 0x9a7838564532074a8a237054a946530765887a635611262021340,
    color 0x80a79a042191394683974752a050a4857696425a5621313832410,
    color 0x7819a43657802567349860a9564309618a74378a9a21152021350,
    color 0x8a96280523843673795657194657043918a13798a901242142360,
    color 0x2890a9546736a0856a4093514596708a534357648a11282372610,
    color 0x27986358a804736a9371697a465735a9160643595a01242142380,
    color 0x96780356389307a85845a576a4a19254971303764912216012380,
    color 0x138a34998a7246305628779a68457763a51a51895601242021340,
    color 0x23897a39671625703a48958a5641a485937375484501162021360,
    color 0x65780a5237650926847a735143a3689a420943878912291013650,
    color 0xa2104799756056864950684786229301485758395831127421360,
    color 0x952806776643185491a874a0a4930a127697395a5612235032140,
    color 0x2336a65788759437a455684049a0489213798472a912126016350,
    color 0x1563839a60823472759a271597a701a5936837565641942021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2312] treecertify1042_2312 (by decide +kernel)

private def treecertify1042_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x62431a581b70396727983a3b973ba5b7264a9465b820141041230, (packedPaletteRows 17 0xdc006c1036021700854205a0244a02621110c088482c2102088b024580a2b20158408c08)) [(0x298b4a63957147938a74b8657365a0517468969b5610232012430, (packedPaletteRows 15 0x16202b04074809a104d0212601728048810c14060901044a8125b200d8116c04))] [exclude, exclude, exclude, color 0x37483227560853a594b861869b92a6418767956410235012430, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43b6642a1507518b387638172aa24986b59a4561802a3032410, exclude, color 0x03776b6528b83a94a5871a3185184ab07624656412532012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24437a5607a9538b393866378ba867145b9a856110272021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0314726b29796a589ab6a12785ba549603b189375634521014320, (packedPaletteRows 13 0x17880ac023d400e900928049013c481e20930502824440905840ec08)) [(0x195873a2849b74547a66393289a0412689aa9681563021b012430, (packedPaletteRows 17 0x3808ac015d101e6005280b8a03c421e208f102b8603414020897042b6402b0815810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0b83942735680494a578aa1765a7618515b8756492632012430, color 0x38b964517a8a13a6387654592743805a495a665120216024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217b36a9b043875492576a63a8b854ba671a84125610532021430, (packedPaletteRows 14 0x2b00534801a0445012e404912098603c242210810448812440525840ec08)) [(0x3a959578304263947627286ab1715467ab9264b5b210132041530, (packedPaletteRows 13 0x7808aa8045202a841330098904c4226205108408223b08218110c04))] [exclude, exclude, exclude, color 0x485a16340741152b789985326a92b8452b485b1320a31056430, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x867557a94a627b264571948335b169402643593012132041670, exclude, color 0x7498b33613051b79097a8276608479359376856242161014320, exclude, exclude, exclude, exclude, color 0x035ab635470665a87989872ab693a5701745389221631071520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a693b5439207486b948785a25783b47956784255620131012430, (packedPaletteRows 13 0x38401c101d402a9015420aa0434a01a4053120884804112e0491014)) [(0x81a3342973b096475618572125763b84a764a6985620591012430, (packedPaletteRows 13 0x11a008c404602130053480a98054a00e2417104984204112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63972a3a285130846749887a465085937a6b5a795a10212612340, (packedPaletteRows 9 0x13a006c1036008e8413280b9015c40860883042)) [(0x8ba49371649230847357b65a465095836a7573a97a20121621340, (packedPaletteRows 14 0x710118208c014d402e9017440ba0254a016405312098842c408a0885042)), (0x148b7b69a1437a946b469a52285089a7b2669a185630731021430, (packedPaletteRows 9 0x9404798044a00e280f12078841c30261201044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x28a73b93b4942aa76936868b049a861b4896756110a23013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x278542763a4189a3b3ab769ab620439876aa7b855610421014320, (packedPaletteRows 10 0xb10138086a403d021a500910818280411060857014)) [(0x268a459732518973b38b6a9b8a2093b86a7a7b655610421014320, (packedPaletteRows 9 0xf4806a0424c022404910848820c14020883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x28492b63b890a582a51b8596074593681536b56314921014320, color 0x1ab283375897a27b2ab48ba58045b3a76547856034151014320, exclude, color 0x2897a5935a4286a9375687290a9687514783a56110623013420, exclude, exclude, color 0x28793a389b03b4757417aa92585ba982b492156410851012430, exclude, color 0x4896a47396879a35a51927860a57436917a3556210621014320, exclude, color 0x273b678418b92a35ab78a2650b5836749487356410621014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98457591a9b2085b4765466b2a40243698736847a830121621350, (packedPaletteRows 14 0x710138209c044e00a290174208a0405011e6007202b8903c420a0857024)) [(0x2345729846308b9a8531b667952ba84536993b855610421014320, (packedPaletteRows 15 0x16202f00938027a8055082e808f30078a03c481a210f10478814424020897024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a295826063b1987b33b7189bab47238694376579102150a2610, (packedPaletteRows 10 0x2b400b820bc02450826600920298902440820889042)) [(0x23167a5b807491aa89b69895b8684796b3a437655910242042710, (packedPaletteRows 9 0x158203a801d100e8111404b9403c482e1201044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x12086aa67952795b5469572b46a9b0376b95a8a330121b71320, exclude, color 0x57ba83372a15982626916597839046756a9b8b9017312623810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43a586a2971018974398a69215aa7498562764836510573032410,
    color 0x1347398a2899543876557a4a27606735894985676520121041320,
    color 0x687491849532305a7a24351638a59019468575647a10292621430,
    color 0x827a09749381a251365a70725a89043a785654895634121014320,
    color 0x5926387450375467a492786135947618a59894a2a810132021430,
    color 0x132a8a86703456279534576597a9475386a876a95620181041320,
    color 0x05786a92a93391485a7648679287a12708914a565643216012430,
    color 0x9851358467302a9482397756465a53197688a7936710242021340,
    color 0x267139858a40a854345619437a6a5479168896179710232062530,
    share 0x18358aba3977a356a19468726599437805ab98615620521014320 (packedPaletteRows 1 0x17802),
    color 0x400629378786102527885a634599a87356035764a911242543710,
    color 0x137833516094a52946867842576a78693548a5175620921041320,
    color 0x38974732358069a275a68815641937541a896654a210242061730,
    color 0x288a635a493436798174a35091a755461877948a5602162012430,
    color 0x2a473785641023967759498a654635198a4a43958910162021370,
    color 0x687621942385a7041458a9a758604935867954a33910232a72410,
    color 0xa337178712a0943984654646827049358a7694a58a20121691320,
    color 0x0758a8956921a4329636753641785964073437567410212328910,
    color 0x651953189097384284a8569736270246a59a26755643171021430,
    color 0x381898197073a54694a9564576270a36958a36785624121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2320] treecertify1042_2320 (by decide +kernel)

private def treecertify1042_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x32b9843153760157a460a968b9a52a29084537695641526023410, (packedPaletteRows 14 0xf011150089800ca022211510488810c242e0915024b6405b101d810ec04)) [(0x892b34815a96015744603968a785229308a577a95641526023410, (packedPaletteRows 16 0xac044d0826810730019405c901a280710838810c241a0849024a6405b101d8116c04)), (0x019b6083589982a5446564b7725ab27496058ab68a41323723910, (packedPaletteRows 9 0x78800c080d2006880340869803442260856c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37494618590495a7a8650487968207615985656221373023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0326a6b954328517b190878713bb8a470934378a5641525023410, (packedPaletteRows 16 0xbc024d201e841530069403480aa221510898605c210a090504428215c05098104c04)) [(0xba43087679b2538968042a1526778b5a0164a8965612154014320, (packedPaletteRows 13 0x17810bc045e00aaa015420aa043d010e500720278123c050d9006c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0874a9729a23156a0892867aa93850673456895563121014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64737a931bb4b5a067112657478069a55b4968a251323023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x493a0b47417865b8660813b517928596047398645621253032410 (packedPaletteRows 10 0x2f010f4809a1054c006481520228823b10298114c04) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, color 0x1b47293a0765694908227569083594a69547356a23151041320, exclude, exclude, exclude, color 0xa4b4065b39508a76052768b7940761581685768221343a32140, color 0x78927484349801630369758aa069754849a5656121253032410, exclude, color 0x15674b26783538580a4847ab90368a52b6a89a9032171216370, exclude, color 0x7857a549260867048218645a90a67385254373a112632045710, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x719654034580825b746b56196a87128645782b96a901323723410, (packedPaletteRows 9 0x7880bc083e00a6500b10858815c24020a17014)) [(0x597b36a831526b18745174606a4b9074568b495aa921323023510, (packedPaletteRows 9 0x118809a804520268411280790104410a0905042)), (0x91b404938515a208b46a5691827562764586b5a97601323823410, (packedPaletteRows 8 0x3c404e02068117300690104442a1215014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x79a36b16870285630574642b89203ab8b84a78b341121024360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6578493471b60846036a7985b227645872435a9101923823410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a0306538b869147460b79598a247960586a9b2b921323423610, (packedPaletteRows 9 0xfa005c4046101f0043480a9802ca0224811042)) [(0x0a67749236b9532014b38694b3856987a30843b71921151056720, (packedPaletteRows 9 0xf500aa40550816808d20228484c12260849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x693531734927a82b107564655709143889743b4018242821360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6583678496590197a09381560784b2562b48779421523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa438294893569071505ba8b4a85708a43699b75a5723121014320, (packedPaletteRows 14 0x2b40174087a0234900e404d14028843c411a180d050682434109e048f014)) [(0x034298aa5762801b919387871567864952063b795641253023410, (packedPaletteRows 13 0x158803a405d0826600928049014c421a20550c0a84854210a090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97b638598306160657924785a0394758678bab5423121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a65b42b37a9047810862852ab094158a7b81956b12353031420, (packedPaletteRows 8 0xad001e1013004b5007a104d020a5015202)) [(0xa898b946710763a560674527b5939205478745824531121028360, (packedPaletteRows 16 0xad0056040b0115804ac012d0822811730099404c80ae2817110b8825c40861807024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x41a564a99504b72086165973034956879862a87721352032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2648775568912a31579a46a5947403978653a4899803121014320,
    color 0x0638a9784a3924a612537098497857513608aa575611242023140,
    color 0x02359a3674a496545a80173917a827490a37a9525611626023410,
    color 0x024887a9365a70846936713a1597283a450a79425611526023410,
    color 0x0745a8731196a7429389a0a21856a809247937585641263023410,
    color 0x3908a751687640a9546950477258106985a576428a21323423610,
    color 0x0a47368837524510a94a8719256562a478079a486511323023410,
    color 0x40a93a01a43758649978525896a8319605a627510621342523140,
    color 0x847636943180547a509861127566780594a954785a21323023410,
    color 0xa7402952863a1045409768768a99804576a347658511232632410,
    color 0x309a687636420a1530684542859289053a7a57381971121527360,
    color 0x76486455327a0163983970a2349a705a86493a982912512015670,
    color 0x18095073a68962584457061a849a1745068a56976721323423510,
    color 0x8578634937650217a4a370244980695431a24389a912192016570,
    color 0x25846799382193607a98427864537456a894a7385602151014320,
    color 0x875624972519a34461368595a713408965769458a801202302413,
    color 0x29057066456794a45608929a35838495067847a3a712131831420,
    color 0x82753137a204769a9098613769898a045676594a5641352023410,
    color 0x75a93935a36a85148576402a74969407238829741401121627350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2336] treecertify1042_2336 (by decide +kernel)

private def treecertify1042_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2b8586795341768715406374a72b9349265b849a6a30121013570, (packedPaletteRows 15 0x5f000b1017480ba20550216601328088904442222053090080a4308218108c04)) [(0x293a3564728175378b405298b9a7681495a676a95640132012430, (packedPaletteRows 12 0xbc044d0822809528019201c422220890c018240405218406c08))] [exclude, exclude, exclude, color 0x834508b5a80426930a489145769061a38b69b79132212a65340, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x475726841263715aa967868a5703625a8484595320131014270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1826b9a273ab8a8350725949b859453a6b8759645630141041320, (packedPaletteRows 13 0x158204a043c80ae220f10228604c210e0853024080a1308098108c04)) [(0x16737a68928b5a8239427a45b890359a746b9a565620151041320, (packedPaletteRows 18 0x2b04178026a40350812810f30039201c809e240f10878814424221085048080a3b081d8106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5aab3736794b69b1075461254a3951a89b56346210126025370, exclude, exclude, color 0x3a5876987a2864a916474b96069348a7674534b110232029810, exclude, color 0x7557a34b692a7808417b682a93a542b66143539120231061570, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x295080968531842a13407645752a6b7906836a594a43121617320, (packedPaletteRows 11 0x4d081e8111300889044422e2091102b8425c112a0497014)) [(0xa24b98352671968b1470564786542653498395ba7870121015320, (packedPaletteRows 15 0x26802b1015820ac0856020f0045500ba104cc012405311098841c109a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x379498246aa3681707a968153ba687519a62856120434014230, color 0x29a73b45576385a906178a9b844562b9b75493b1102470215a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x629354bb794136874b8829544650853679a35829a910612012340, (packedPaletteRows 12 0xbc4036080a900f42059802c482e1817090b8420c11060841014)) [(0x5b8973ba895062336582a5b946563a478209b3a71721171024350, (packedPaletteRows 11 0x3d402e8817420ba0254a022404f108988154301a108d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0336987a697586a3947804561540387a5874327a12212014360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a69163518a32467806547b594824073958428959a30121521360, (packedPaletteRows 8 0xbc0455402a8815408aa025c422e0907042)) [(0x458a36725730896156708a78ab5a0b893659b5a7b932121014320, (packedPaletteRows 11 0x26801310098104c04260113004548089011c40aa1095024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b342456a9a68896a056474698b57092348a89347230121815360, (packedPaletteRows 10 0x704158022a805d0816808510828814c30161093050)) [(0x2a8557a3b96181894071a364b9a763b945843765b910262027510, (packedPaletteRows 12 0x2c102d402a841540489801ca026480920278424c14260841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x43973b541673b67a6a1b5b9a0254789397a62a5210426024710, exclude, color 0x1b82a79345495306547748b2530479a88759ba5320121918320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7243876529a4a933a15a936198326016a47926986510575012430,
    color 0x8790a3513872656a4057486a48927095436429659431121627380,
    color 0x3976684561573a149425785437908234679798248a20131012650,
    color 0x2a97583761259513a058466487a460923877a9689830121417350,
    color 0x23578496a581632918305647a6924453968394784870121015320,
    color 0x03967a8a58459a36953486704563140987a8a3412712212014350,
    color 0x20468239a6819021574058a94650584736953a966837121514320,
    color 0x10699a02365488a430564778956a6549078543894732121815320,
    color 0x9503698842057a27440738768395a309486347568711212623510,
    color 0x23a875673124981530584697a58349a2567795236a40121017380,
    color 0x36476a59a58782359170487128436857249a6645a210231014530,
    color 0x2059468968379021439075466a528705468857a3a831121475320,
    color 0x8369974356a2154a6534769a4560a917345543a77810212029360,
    color 0x573aa3489271093614564526a74439068a7745969502121617320,
    color 0x2496397531487566447581785190286745965a82a910323023610,
    color 0xa38496a4727536517074617a95646235a98326195910521024370,
    color 0xa94562637128971830584758724874a53969a5766430121015320,
    color 0x549a823671235a135057466254937029468496377680121918350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2368] treecertify1042_2368 (by decide +kernel)

private def treecertify1042_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x48b90a8a59331ba47185707528297b67280a96355632141012340, (packedPaletteRows 9 0x98804c04150226601728098a04c481a2055090)) [(0x1897042a56737568449a3b8920647ba05396726b5623151012340, (packedPaletteRows 14 0x2b10038401c105e042290074408a10450226500f120788154242a1097014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x263798987605b4a5348405949b610536971a856713212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1867342983735980a49ba07821a6b207b6489b975624a31012430, (packedPaletteRows 6 0x7041328069203c481e2107048)) [(0x476a928b89731850497561072b256024b6985847563b631012430, (packedPaletteRows 13 0x159004c1055402e900f404a9801c502a2415110a88454412a20470c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x182ba43476078b3a8970896a796a90847296556432131012430, color 0x28076539a7a1366b5471b209ab10b2497aa8756434936012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2780725b943a46b351848a2065a4930b978519b75631592012340, (packedPaletteRows 10 0x2f10158407a0444a02a480d108a8605c242a0895042)) [(0x19b70a23728054ab645623b8a9b83287941608675634515012430, (packedPaletteRows 8 0x1c044d2026880f300394024481e220f108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x73286a928404983a4b809b16ba4790368aa7b56131262012340, exclude, exclude, exclude, color 0x0a2398253498071827a4679a5185173a6069556431892012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x276075a4895893bb5a6a39603968a90b4a6781b55614212012430, (packedPaletteRows 10 0xb2005880bc10560412900740889202430220853024)) [(0x41a97b83826890475930265b29845605291a8b565631747012340, (packedPaletteRows 11 0xd0806810d404a9801ca02a481311098811c2122084d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a9343857b6a81576a87097a41187023a53a556242146012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b4508637095ba48493184679a476a72953b06127315321021540, (packedPaletteRows 9 0x5808ba805d022a808728058905421220495014)) [(0x2ab604537953a74496a148605a2960693528771b8b13521021340, (packedPaletteRows 8 0xaa0234c02e501324068814c30260a13042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5a68053726a034b9897619a6b7b032597a7a807123521915360, color 0x946b80372145289710368b6597573146a9759a5013252623480, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1640995b7349a86b876a7280792b5208537a68ab5632151012340, (packedPaletteRows 12 0x1c200e082b020d408498024a00e480f108984814210e0857024)) [(0x18604957b379154b968247604859b70b63a19ab65623152012340, (packedPaletteRows 11 0x5e080701114803a20250222809328038a054408a120f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9436b69717a023a56504953b760b69257aa8b70242131514230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0173968724358a98a35930a7a892164a780122465641565012430,
    color 0x035648932a1763819a5982508a6792740958a7a45642131012430,
    color 0x0383294a75978a371698a021a7186264580a71746542539012430,
    color 0x7a923958243307469498a08451a467560a85958a6511262012340,
    color 0x0984276285317453a9a68730695a661a94075a585634212012430,
    color 0x98562082a578374966545a10a74153067814974a0411232a32650,
    color 0x09823563264879516747408a978a15a387091a736541252012340,
    color 0x92a03764776a843356940865684a2278150498595a11323021760,
    color 0x178074235735a469a8339a80a86510546a9176985624162012430,
    share 0x1a862452953489a37a36775061948a639a51838b5601242012340 (packedPaletteRows 0 0x0),
    color 0x647a2763984069532285950864a488a30514945a9513212017360,
    color 0x78a3247692813590445a95788736a9418567a2a75601932012430,
    color 0x56784a5679443160887052a92a395a043279896a3912731012450,
    color 0x83672952658143947a815678586a79470361a34aa901292012350,
    color 0x593963447271603427a0a56868a79a081546378a8315212025490,
    color 0x297484a35a17928185686570358749403657a5966703141a13980,
    color 0xa0246247880947391a818356671a57985614049a5635272012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2562] treecertify1042_2562 (by decide +kernel)

private def treecertify1042_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03b2387a794460318a495a2889157765a90628955641732012430, (packedPaletteRows 9 0x158802a801d022e601528069014c14120843024)) [(0x07848a634526479a593290651789a92a068b2a585631145012340, (packedPaletteRows 12 0xac105e009e900d4407a101ca02e4049108b8811c301a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x489703b289a052b6574a3578b6717ba59803978a5621123013420, (packedPaletteRows 7 0x26202b02098044c013508266003024)) [(0x07932a468528694a43717830b65254097164975a5613258012430, (packedPaletteRows 9 0x158207a4045101a500710818285c12220855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x46058b78398b95397427360a7102b4689186756123515012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237936548590b26a887039198b760947815b56745641123013420, (packedPaletteRows 9 0x58802c045e0092501720298904c409a048d014)) [(0x4ab276978b408526812059897a6305467b8956315613471014320, (packedPaletteRows 11 0x26020aa015480aa201d010a6017202289014420e1087024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x32704865a7862996a75209a7017345a948a9156124316013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238b4019b75385a871794ba968168927430437560510265462310, (packedPaletteRows 14 0x2f20058086c025d401e881540899404480ae2415108b8825c40a6180f048)) [(0xa750458372614624987a6315a79469358a093a67b910212325410, (packedPaletteRows 6 0x2302015007a103d01164051090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x286b965938ab38690a13549a086a349543756ba110242542810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28598375916b241ba06745b825474906358a53696930121a18320, (packedPaletteRows 11 0x5e022b00514804a103d0112241311098843c112a084f024)) [(0x0169b3527790421868976aa352848b395a0b74565642351013420, (packedPaletteRows 15 0x56022f0043440aa044cc00e501312088884c4226205109078243c112e0849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x728029a949a371375648a08a642403786a5a54685631129014320,
    color 0x0842a952a250379366a487a798613796a80486595631124014320,
    color 0x048427926a756049a8671a58a9581758a1018a376533242012340,
    color 0x0a84139567a3581a36779a40769289037569435a6512214024310,
    color 0x8972a6532460578544709656a93a08379619348a6411232012850,
    color 0x826a4382965079576702894a97207a945363175656134a1014320,
    color 0x978a64337281445280276961a57349056787849a5a10312623410,
    color 0x188062735092859677a965a2786365a47809375a6544121013420,
    color 0x357039567a427a9a28684156964834a6718506455810232124730,
    color 0x857427a94a61405613828679a72989387a53a8565603141012340,
    color 0x956570a3849283783a1796a1645a63914704a3890410242126350,
    color 0x618a25628a44706348937595371174859a67a5485603212012430,
    color 0x98a35086375256464497a15749a06219758827a97a10323123640,
    color 0x06a637547238554814596a925a7879034a1398417a10236126850,
    color 0x2449682371a26a17868495956a83987406a7a8595603121014320,
    color 0x830752367a1499726752a018a96019a5746694855642313013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2624] treecertify1042_2624 (by decide +kernel)

private def treecertify1042_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x849093a36b328642485a2b507591a1475685a6896b01132521430, (packedPaletteRows 12 0x7c045d101e8101300b9203c422e181509078245c112e0855014)) [(0x1ba40829737985679a3639a0283ab065a47859745624151012430, (packedPaletteRows 9 0x38401c1025402e9017420392054808e1813084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94b1a36366b2805238b0287379a80751496a89475654152021430, (packedPaletteRows 10 0x720138409c082508066015202188444211a090d042)) [(0x49b09a536502634a2842a67981b16475890659877831132021430, (packedPaletteRows 8 0x4c014d20168817300b9012c14160915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4805672931a4959873602877a678604aa924856123515012430, exclude, exclude, exclude, color 0x0557b584a637a7b8380ab1426b718054734954a261123061520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b0806937730ab4a4983616a329264758901b4a65912271812430, (packedPaletteRows 11 0x3e102e9017408ba02444822211110298483c121e0855024)) [(0xb7503569b30971aa489a726748b14a98570254764a21132028530, (packedPaletteRows 10 0x2f20118106c045e012f00474406a041c300e0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4753096940746b28aa627815ab98761a590684522a31132081430 (packedPaletteRows 9 0x98204c023d401e840f40838844c242a0a17024) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x29768204237a496089ba4b191930b7844375656381126041320, color 0xa84056375ab475632b86716473715683635a898021142321540, exclude, exclude, color 0x7a21890478956368092849b5407639853985656132471041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a567b930569279818605b9ab810734a85923457152113203a760, (packedPaletteRows 10 0x1308098204c0826021e840d120688444242e1087048)) [(0x4378b2607956a6957130b8a5b9290a57b86b8a135621723031420, (packedPaletteRows 10 0x130809820ac04260113004742089804442261083014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x265a99a784902a7288067a4972501875349347565613156041320,
    color 0x4756580352093a413a9893679a271217854a68457801126426530,
    color 0x4972031973756a881a90a8618695687a039a38546512254042310,
    color 0x589a3963a873406450a7412948a4072956861a497612231012530,
    color 0x7a6038525574a892148260a47695049817a164a29231932076130,
    color 0x5707089289a1786a363450916a44a02937834756a912215465710,
    color 0x295878373860946a590a613469a0a76549867435a511232042710,
    color 0x077283086301467a64954a984985a65a749806459a13212512730,
    color 0x263a397879208435a866704518a263167984598a7901125451320,
    color 0x47708365620154aa5298329687969a54780364a89a12513013420,
    color 0x4a5215798132605769496a856a9693874a538467a702131038420,
    color 0x3470876a54615a964605788792395834072234975912a31012460,
    color 0x84a320527278a689a456395761313a98670968747901124341820,
    color 0x3875267059a6224a89a084a267880435796476a35613151041320,
    color 0x64397a630a5181a485609798754095a4678754628721132029a30]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2688] treecertify1042_2688 (by decide +kernel)

private def treecertify1042_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x76a38485703a4569436207a9197428097a6b52a85621185021340 (packedPaletteRows 11 0x3e081f00494809a1035022e405312038821c40921217042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x094673585374a735380296b2382890658159656142717012430, exclude, color 0x16a69b237945496b0574674b6ab57038573ab9b320121521340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17824459704365838a7b09379baa750b942694ab5623151012430, (packedPaletteRows 8 0x1c200e082f021580489011440aa1095014)) [(0x2981ab547076b3139587068a65248703569a3698561421a024310, (packedPaletteRows 11 0x5e200b0405804ac014d2026880742078885c242e1089014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b9b64751546a275870b932567486730a5a974b5613321013420, (packedPaletteRows 11 0x56008aa0152029890444426211310468480c14060849024)) [(0x35714849a06ab93466a817b9738278064599b8a1a812231072430, (packedPaletteRows 9 0x18405a802d2016880b40879015c420a1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x16063579709ba895a296389b3678b5602857456434171012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92415518a78a6a6780764585a79624370983a792b830121621350, (packedPaletteRows 7 0x4e20270205408594024900e4055024)) [(0x0b826a53217a6917479083378b548a57062624785643151012430, (packedPaletteRows 12 0xac4015402e9013420ba0254a01a405312028845424121093024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7ab543662b4192478063ba1569798374065437658910212523410 (packedPaletteRows 10 0x1f0215500aa105502268087280b9012c48260493014) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x912735631a5839b75686b48984539760437657a010242642310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1987a97414352083a850835aa236901a67956a876524165021430,
    color 0x23954756a870439487a0184a465a68731593a1966910262512340,
    color 0x3509876a88705a3466a041a83542047965851a494912231612730,
    color 0x07983539613071a67485a6724a9a68945303956a6524121014320,
    color 0xa79252543860976a405a716837a8043a756347655911232082410,
    color 0x14a2a7973960568a9407829528a07653849893645632151041320,
    color 0x499286253350a1958a3a36787a396846a17906540710242142530,
    color 0x34a27928686294a459357640796810573686a3950810124517320,
    color 0x48323827967058a739aa49616540a51394759a639610282142380,
    color 0x13a38794641975a9a74638685a324695087854765602251012430,
    color 0x837246274560a1856a4759956a70798a341398544a10232132860,
    color 0x279a33296850783a640789785260948a3766579a5614121014320,
    color 0xa335657794213978a057682874a62984031849364a10245125370,
    color 0x3079754694a38843978530a36872084a579457615612261012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 2816] treecertify1042_2816 (by decide +kernel)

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
    color 0x47a604292a38354a6a79339780851087942158975621616012430,
    color 0x049857a986561874343a29407a425207a58378695613561012340,
    color 0x0782a59432a916714a85278091635805a96a65486537132012430,
    color 0x89259a336758064a697610532a6893472584781a0410241521760,
    color 0x04a2828a5137904574a84975a98467598309637a6531212012340,
    color 0x7584639a56332507129a8930786741a8a49166540410242126530,
    color 0x9473650843962a817237a587a0645a953817a3890510462124360,
    share 0x283327bb86414a75997ba6a36598b495068a96485601512012430 (packedPaletteRows 0 0x0),
    color 0x394256a824663780154089744a879719a65a67855710232132640,
    color 0x9612387a26438454859850913716a158967795a65604232012430,
    color 0x632567845475903293403a619483a897254a54187a10276126530,
    color 0x3438a95a87296342976647181769a856039a89155601252021340,
    color 0x8982a6538134607375420795a27680329687925a5641615012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3076] treecertify1042_3076 (by decide +kernel)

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
    color 0x078a352398a217485478702a56996a470514a1966512363013420,
    color 0x0279368754349266a84a8025378417a8096894575612315013420,
    color 0x638a0544602457353794187676997235a8025a18891a321021540,
    color 0x0474113586a85798529926a0253789042a5a92845631736021430,
    color 0x7592743a392605a87986a0596246936a081546548412317013a20,
    color 0x8784293293534a907a57693a8668567a19517a585601212012430,
    share 0xb94a342479631a87b19358a68692579804b78ab55602171012430 (packedPaletteRows 0 0x0),
    color 0x39725764365704a8254680a35a9069371a5a43958912124016720,
    color 0xa8562342496679a3748967387a31380749a48a515901212012460,
    color 0x394674556806713438a0637479a5870426929a85a512121029830,
    color 0x62889a94734a158759a917568271274608a47a695603235012430,
    color 0x720693285039684175a8a561a3765479a80981455641232012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3080] treecertify1042_3080 (by decide +kernel)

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
    color 0x083297a786412051394528a7569659437a04a9865632161014320,
    color 0x74a10751829634a5808965925a78623509aa39686534121021340,
    color 0xa968039a40543a74574918527468793526021a696013521821340,
    color 0x49aa7122478835706366059a568410569127448979123130342a0,
    share 0x3198b74428791a63bb5270657362826941868297560413b012430 (packedPaletteRows 0 0x0),
    color 0x5863819759127a3064a04789654a086359169a489a13252021370,
    color 0x8652469732412930835765985a747385a69a97365601421014320,
    color 0x86a243775a473623a179689258a4860357aa38515601421014320,
    color 0x47409a36520168357a64796591798754a603a8658713212024310,
    color 0x098a3352621907815879a65462a4a809365a97857063121514320,
    color 0x93086726301589a64a729389756154a8790289745643152012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3104] treecertify1042_3104 (by decide +kernel)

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
    color 0x4893560376184914a07465a289726915a785a6727810323523140,
    color 0x24719139a760859a40867a9a572802a6935a65836534121021340,
    color 0x4396380a894287392a58a96175319567a14806450710272126430,
    color 0xa98749365421407875642589217a8189637397255603615012340,
    color 0x749378a6a582367529104918645984031a783759a510262124360,
    color 0x46583a22739384a1987957a8569927045a874a565601231012430,
    color 0x90769385684491a6478a368a2752470985132a57a510423123960,
    color 0x49a6580572473a294071685879a79a34185345a98310232125460,
    color 0x96009827a172371a80674529648473a6098a84695a34121816320,
    color 0x1306223499a757a98a157067a910874a619897a45642363013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3136] treecertify1042_3136 (by decide +kernel)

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
    color 0x635191790a8354a7557846a9472829a6430284677403121621350,
    color 0x53990154aa7942878a66a810234a6068793456458512321031920,
    color 0x586729a2517a306958364538a841978946a437653901212042710,
    color 0x453058a3680679497322867373a76945180a48726912512015430,
    share 0x54975ba36289704a72837b8b71a148953b6925616a01a12025470 (packedPaletteRows 0 0x0),
    color 0x85603a937706324944a5612758a693758a0a58699812721015320,
    color 0x6a5924324276a783a1408346a855397684a378148901521051720,
    color 0x51335a962487324863895a857497968405147a159a01272021630,
    color 0x243a837873594a986921607695a6a705248149765801531621430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3200] treecertify1042_3200 (by decide +kernel)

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
    color 0x587344a7523a0819246a578978316046a95816546910232127430,
    color 0x48673198763941a9568076455429874503838952a120121527360,
    color 0x84827a32636591779366a98065454739a81923a80710452142360,
    color 0x2349a681570892a4a580958795605763498a98135613461041320,
    color 0x46a38735424a07664951a8a296507298156567a98910323123740,
    color 0x239a7825645235a74065477596a64a9703847a899813121016320,
    color 0x3487665245793a245058715983a8371409697a466a10232128450,
    color 0x869234a9516073895a07637963801749a62172845642515012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 3328] treecertify1042_3328 (by decide +kernel)

private def treecertify1042_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3074087153482a6037a29695468861a967a91580654491232521730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6146] treecertify1042_6146 (by decide +kernel)

private def treecertify1042_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6734a1377a8606295119a8506478594a40536843a98982121024370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6148] treecertify1042_6148 (by decide +kernel)

private def treecertify1042_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x977536292453638a0789a4a08956540837a154528a94a1162012360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6152] treecertify1042_6152 (by decide +kernel)

private def treecertify1042_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6160] treecertify1042_6160 (by decide +kernel)

private def treecertify1042_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9450a31735a662015854086177a68989207a6427a94461323823510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6176] treecertify1042_6176 (by decide +kernel)

private def treecertify1042_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa283209a5a67743249380654868479348690579764a751121016320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6208] treecertify1042_6208 (by decide +kernel)

private def treecertify1042_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5648a0734604251385393a4796298729a6587073a5697112102a540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6272] treecertify1042_6272 (by decide +kernel)

private def treecertify1042_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa785436387916a25183556840792a8425693a73a674240121017380 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6400] treecertify1042_6400 (by decide +kernel)

private def treecertify1042_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48957689630319a41a93a10583752670a4258964a87562271012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 6656] treecertify1042_6656 (by decide +kernel)

private def treecertify1042_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7351841a484056399637a9058849a708a932563756a652121021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1042, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1042, 7168] treecertify1042_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042 : Classical.choose (branch_form_goal 0 4 [524, 560, 1042]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1042] [1060, 1092, 1096, 1156, 1216, 1284, 1288, 1312, 1344, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1042] [1060, 1092, 1096, 1156, 1216, 1284, 1288, 1312, 1344, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1060])).mp certify1042_1060 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1092])).mp certify1042_1092 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1096])).mp certify1042_1096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1156])).mp certify1042_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1216])).mp certify1042_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1284])).mp certify1042_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1288])).mp certify1042_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1312])).mp certify1042_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 1344])).mp certify1042_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2068])).mp certify1042_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2084])).mp certify1042_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2114])).mp certify1042_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2116])).mp certify1042_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2120])).mp certify1042_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2128])).mp certify1042_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2180])).mp certify1042_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2192])).mp certify1042_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2240])).mp certify1042_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2306])).mp certify1042_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2308])).mp certify1042_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2312])).mp certify1042_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2320])).mp certify1042_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2336])).mp certify1042_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2368])).mp certify1042_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2562])).mp certify1042_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2624])).mp certify1042_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2688])).mp certify1042_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 2816])).mp certify1042_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3076])).mp certify1042_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3080])).mp certify1042_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3104])).mp certify1042_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3136])).mp certify1042_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3200])).mp certify1042_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 3328])).mp certify1042_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6146])).mp certify1042_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6148])).mp certify1042_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6152])).mp certify1042_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6160])).mp certify1042_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6176])).mp certify1042_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6208])).mp certify1042_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6272])).mp certify1042_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6400])).mp certify1042_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 6656])).mp certify1042_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1042, 7168])).mp certify1042_7168 ht

private def treecertify2128_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43576685a6820a49179202a5584918706519a258b012343138640, (packedPaletteRows 11 0x1d080e804f30079403c901e404d12028244c04a58416c08)) [(0x30596a248456905b47361b8928a91580796b6a237012423138540, (packedPaletteRows 15 0x4e80028211280990154502a2415110a882343006120d04858120c05158414c08)), (0x495366477a808a5ba862b095273898b0637579281012345237640, (packedPaletteRows 13 0x13c00ac1026022690134209a0204900e4055120b88854092e024ac20))] [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x645780698437952876421763940386295a184a9121035231870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41337092a7694a8185a32678657b8637a7928a645612014042310, (packedPaletteRows 14 0x13041740439404c900e404110498604c12260897024b80a53080d8050a02)) [(0x41a7808b25a3295669b793a7a98b697a883761a55621023031420, (packedPaletteRows 14 0x138009a004c10260086820340868900441261217044b80a4c04ad840ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x527700869a31657a98403648694570626a2479a121813432580, exclude, color 0x426890568a3a1427a9639a79057648931687a57121023438620, exclude, color 0x3129447b739b1a7b626a94567a9354593624b68016512052310, exclude, exclude, exclude, color 0xa39544687248a98a5289761507a645845b63156121063031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16a35589a1b29ab697731987b23056748b927a564b32021071530, (packedPaletteRows 14 0x1b80118081c0135081a810728008825424220913024b8092302118048a02)) [(0x927a86438b93142ab649a75b89705764874ab8511612051058230, (packedPaletteRows 18 0x2b400b8089c011d100a840540269803c809a220d108088234408e180909038245c090d8114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36aa9101539647384399824350784646758a104252021861530, exclude, color 0x037672aa479059ab64164157459a7025b964758112353036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317a70494ab0963528b5b8196538a85b49092a875641232021430, (packedPaletteRows 10 0x6810340279803c501e240d10878825c049d840ec08)) [(0x943a3076ba801745182568947b98356b87025167874123202b130, (packedPaletteRows 11 0x4e082e90094204a0425012a6017280a9203424160296c08)), (0x3279806a4a605b3918b4a82b6539ab458a671b655642131012430, (packedPaletteRows 12 0x2a041500a260111087881243002088f04278093b401d840ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5361745928b7914431b9b748a5058a978a935a82210a3032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa36394b79a08974b628ab48763960a74251678b141232021930, exclude, color 0x49207369b5723782554863b89687a5b165487b5112034014230, exclude, color 0x0558693771936862b38051397867905426157a7441212024630, exclude, exclude, exclude, exclude],
    shareMany (0x324a785a9b05248a356b171294805674847189a39801923731520, (packedPaletteRows 17 0x54806a085c9012405714078903c422e180d090b8245c112e08410144809330819810cc02)) [(0x842201b9a73965a3623ab617592675a49958ba415641053031420, (packedPaletteRows 13 0x118208c044e0092900528079203c5002208f0c078211c04ad8416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2068248759b466735ab79741829a674857684b8101323431620, exclude, exclude, color 0x923046a448925a691b91856a507648846a915ba351023183420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8326740ab941493567589b2a5b26808564745976a512031712430, (packedPaletteRows 9 0x11a003a4035080e811728029013c422e1813014)) [(0x975b640ab684593a15b22a8538972085647849b6a712031218430, (packedPaletteRows 14 0x1b20138203c043d2012880f4203a0434c016404d120688424302e1205012)), (0x3275a940b7a6387417658a294a539086547928a55812031912630, (packedPaletteRows 12 0x4c045d200a8101404b94034901e4055120a882343022120d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7935357a1828965683a879359b43048752645ba126041021630, exclude, exclude, exclude, exclude, color 0xb82579063446518a6a24b74b280657485b8a74a312031712630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8947640a186a38193962247a59207564876a9843ba12013237610, (packedPaletteRows 7 0x1e0826821340449402c122a0885012)) [(0x69a540877543a89b276514baba70b6548582b1478431232021530, (packedPaletteRows 13 0xda006c013d202684034109a024d00aa404714048841c30020881014)), (0x3626840a14743918a9b7592b79b0756489b24673b712013832410, (packedPaletteRows 11 0x46400f040d4806a102d0422241110888812c242a048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x32a86451564371a5a63892367875467482a6595012013082410, exclude, color 0x83474091866a814b567b558b076548ab4253676212013532410, exclude, exclude, exclude, color 0x728496b9a43a56b718431a24580746359a827ba112023078510, exclude, color 0x71840294349276a5893188960865474b61785a6521023731420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b8b290a4391863a76a97b3824906574897a28b45412031712630, (packedPaletteRows 11 0x1e021b00575004a405d022e808928028882430060855014)) [(0xab54392a437293457b14769678a05673867a95138312021016540, (packedPaletteRows 12 0x5d005d202e8817410ba045d011a804d202388404410a0905042)), (0x439b28a07965683465a29b8374905674816827b4b912031412630, (packedPaletteRows 12 0x3a4005011e500b2409901144216180f09058240c10aa0283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81347a59723594b6436718476580586749186475ab23021061320, (packedPaletteRows 12 0x8d004608270043480ba101c80ae2401104286014122e0493012)) [(0x147a5991683b1a69a326b8b48a90586743b9867aa823012042310, (packedPaletteRows 18 0x1f400d8201c0425101284174084a012cc01e500720258a02c4816220b10808822c408a1205012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95b17b95b6327658107387ba7085466a2198ba5031232821930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x51279340a788a319a3b8399a87b0567484b9125ab821052452130, (packedPaletteRows 13 0xdc006d00360817010d8026a200d081a810d402692034808e210d104)) [(0x5977b12a546b1a4586b9564a679038647a428b796821012032b50, (packedPaletteRows 12 0x9e001e800f04078083c0145080e808724039010c42022083102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x38a54071246285295a4795a5689736a48619743a9812031037250,
    color 0x094a59838566187a237a4359386497a6058724565611212024730,
    color 0x3428a7192755938a796563a896a375647a5864121401012062530,
    color 0x4213693a9a4059877a648976546670a81578163aa813252021390,
    color 0x38658437a74246986a25a5459a3056748971a8527911032021630,
    color 0x052a793668476105543a89481792758608395a219611423023540,
    color 0x52496307a733547a6839a28719a05674868a42954911012852630,
    color 0x437903459877569328a682156517aa9845726a895611032021430,
    color 0x3106a94873983627659a144897a65074884216975a01232721630,
    color 0x67580419432a854a67182682a5993a6855391647a721037031420,
    shareMany (0x623a488573412979b1ba544b698506748951b7a3a801023935120, (packedPaletteRows 7 0x17001b040d8022a403d080a8103402)) [(0xb29a488753412a93a1735b62598507648a5186b94801023b35120, (packedPaletteRows 5 0x178206c0415201a8103402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x7882017559435627962424a16438946985757346a913031061520,
    color 0x19763840469a35988a769125235a4564765247185702031812630,
    color 0x2964035946534817a587528964587a93698376247a11012026350,
    color 0x699013a74863486a872547a839556074825748917401232521630,
    color 0x23a406983874691a548476697a87a5269982137a5711023023140,
    color 0x9310367848a4a66725a19585a435608472a461587801232521630,
    color 0x5746092a5382142a46938661547705694a3687958412013935210,
    color 0x69484076331a8957369034a34170576481285a478021512752630,
    color 0x3a87048a46591438a95227695897a605748469257512031216430,
    color 0x8675074a9145381a3852a965a9460574823768944912013236710,
    color 0x67032a0834682745934157a58699a7358583a9167912021516340,
    color 0x4905588a42314967819276a61985067481479a657a31032625430,
    color 0x14439636427a086725901a893a65a8947a8517427a01532821430,
    color 0x9527386543906a781542a7a349856074819824568402131712530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2180] treecertify2128_2180 (by decide +kernel)

private def treecertify2128_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x413829ab77564938a6a281958720765839b645835621071031420, (packedPaletteRows 13 0x98209c0426012e900512008825c302a120f042a80a3404a98406c08)) [(0x015a842b67390828ab9b656729a438a9b5039b4a5641231031420, (packedPaletteRows 15 0xd201e880341089803c901e281111088843c301a090f0447821240929840ac08)), (0x2146957b738b69483bab317598207246598869a75631021021430, (packedPaletteRows 11 0x5504224053110088254242e1087048a80a5308258114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7130a64538b9457892b21363b896981a67657295641052021430, (packedPaletteRows 16 0xad0056202304158087a805d101e840f4086a015c900220970c098421c122e0897042)) [(0x86b2439a57625369378a91831327a0517267948a5641058021430, (packedPaletteRows 17 0x17a008c4055201a840d4086a015cc02a501724079012450122401104a8421410a6028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x923747a2a48962365435676895506487a6974b8131021051320, exclude, exclude, color 0x06485674153270b85942478b78586470a8b56b7132132036510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4617076751825b3a384589a3a86b28467a192a855631025021430, (packedPaletteRows 15 0x26801310178046a1035042e808d402990104411e121708428244c10ae0497014)) [(0x413779a65482b543985b8a31b8902859a4ba2b855631021021430, (packedPaletteRows 14 0x1340138207a8035201a500f14078903c441e2101104686034241a1085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x517683a9385b464baa496b3a260419539542848021028321570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297806437461b38a89a8b5457a9643587b9ba9565613021014320, (packedPaletteRows 10 0xb10058089a403cc01e404110468220c109a0495014)) [(0x21b742834890a39767a90b78b52904a5b3787a545653121014320, (packedPaletteRows 13 0x17a002c404e010e900340249805c809a2409108a84844109a0491012)), (0x2763b37376a125898a98544892a0549873aa59365614021014320, (packedPaletteRows 13 0x5880ba803d041e810f402698034902e2817120b8885c42022083042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3a8708943a794389721464a765805647645b959121032621830, exclude, color 0x346706159478b95738628b75a28974658256956114023023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3970354a27648867489a95735869714a684a24a121032029130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176594ab3257b638154a6787b290497a365a6b195623021014320, (packedPaletteRows 12 0x3a1045021e805330098904442022089090b84244122a0849012)) [(0x38b74592a97514a84b1278759ab04a87359634a55612032032410, (packedPaletteRows 12 0xbd0056080f01114408a043500ae500d20208824c301a084d012)), (0x1785b4a972596a3815489667a2804678395a96715623021014320, (packedPaletteRows 12 0xba801d081e821130089015c502e2417110b8840441121209012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3472b69569b85377854a8742049875166597b56121023034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3986402923551a4976a5a4378a673506748258694911012782530,
    shareMany (0x094378549a247b05a8276923b68758b4630638975611251031420, (packedPaletteRows 9 0x158209a104d02268087240690154480a2117104)) [(0x0398a4268b57a459946a87235966740a389a79855611231031420, (packedPaletteRows 12 0xbd005e082f01178043a0144c01e4817202b8a05c482e2117104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x24781a65387948982131756a53705396a487a3525614062023410,
    color 0x412857373592479a398aa381689537685499a4655601021021430,
    color 0x04a560865943805172141678879835627a0937a2a721431236540,
    color 0x4123748753a25498896a9168a3790854a76a75685601321021430,
    color 0x691200774655296a84a581357484a3590278a3190912361837260,
    color 0x3942778183a846795661a7a5293806457a94a6585601231021430,
    color 0x819a3794537604897654085197a6354206789456a021231621430,
    color 0x0957475346920aa839746829a36821a796068a795611324024130,
    color 0x38926495a734a2a72827069a52604178569467935611853031420,
    color 0xa23771498862a5798291823256708a5694364a375641061031420,
    color 0x498775693245398a38a42837a6791014a87955466512012012430,
    color 0x053773514a6264a989749105a826728706a69a575641321021430,
    color 0x0587394143a4860798a661799a572486a50a69255621321021430,
    color 0x248706998733a684658735a93577a246598495275611021021430,
    share 0x2b48607342a8a62564a35bb548101896754561477a13023513620 (packedPaletteRows 3 0x4e80271005808),
    color 0x0517943341697aa865470589365629a70187a5695621324024130,
    color 0x93784854627415562a6937a156905493678369858a17012023410,
    color 0x9448a63198573237651785a2964053976847839a5621021041320,
    color 0x29844571a4637a85978a610878396a69427a62955601231021430,
    color 0x165307a87544278a94366a919537a84965334657a821021031420,
    color 0x5973a056a21239177341689687a076938a5346578512024a46310,
    color 0x2487091a437a68485a917273851a5689473639585612062032410,
    color 0x15946693582a743795a7017a839026a75492a7655641321021430,
    color 0x8378497a1035943a256103a5937107a5849259a85641272021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2306] treecertify2128_2306 (by decide +kernel)

private def treecertify2128_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x312683b476a047a3a584b72928a7b7526b89b68a5640131012430, (packedPaletteRows 12 0xac101e0206840340289804c40ae120908498213c09258412c08)) [(0x1b3646ba42797a3538152a7b8749b05687979a165652041012340, (packedPaletteRows 15 0x5f002b10174208a045d012e804d24048a04442261815084381214048d9010c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x417597853435627a628a2794a86890459654828023131019670, color 0x241a746798867954b758a38251084b7993b2656153026023410, exclude, exclude, color 0x8ab40b6356a74b25821653a7590473686238773141032821450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb51a76b3462795497a192627a8308715486395ba9a23036018520, (packedPaletteRows 13 0xbc004c105e02230055240890124481e220f10218090b08058102c02)) [(0x241a186ba83b917a95627859ba405768438642a59753012042310, (packedPaletteRows 10 0x13800942089201c8086210d090b8422c1205810cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x62b051a49437954807691a653657a447369a5a5130212726310, exclude, exclude, exclude, exclude, color 0x4275b78a1673b61154696458684b507a34628a5012323034710, exclude, exclude, color 0x4839ab71b58185a9612b52790a549b2745b3856312048042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b6a08996251a823a274257b8436b56a7b8375464b13031016a20, (packedPaletteRows 10 0x1f100f808ba804d202a24130c098484c2116088b024)) [(0x568ab72a35b13586462a083727b6a7a8954375469b10213017520, (packedPaletteRows 12 0x8d00260812840d40489015c50122417110b8815424060903044)), (0x954b7b8a32913598b5a20837279ab875a94375466a10213017520, (packedPaletteRows 7 0x2680126009280a8480c12060891024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x425b03385aba847a3b70761645736098678358a115242621340, exclude, exclude, exclude, exclude, color 0x52410a786245a46988761a3829934850374656a017231531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237907b152a5a39787ba952b456a6915468951baba13012062370, (packedPaletteRows 10 0xb00474803a101d009a40511204884241222048d012)) [(0xa65605929733871685b7b985465148b9797382467813012042350, (packedPaletteRows 12 0xad0016202b04158022a4035081a809711028480c21260857012)), (0x628917435ab04738a8397084465581976b7935619a10252621340, (packedPaletteRows 16 0x3c4036082f00454205a021500866001240890154482e204f09038425c10aa0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x48370a654a7b528b4627398aa5b4687234b6556113012023410, exclude, exclude, exclude, exclude, color 0x36967a59273b4a753249a456ba37601293ba778014512012350, exclude, exclude, color 0x976318530597457a6a4964a6267845689a42384120123023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b790a3276aa95289617546249b8537b645367185614021014320, (packedPaletteRows 10 0x2ea005480ba0845012e8049202682454112a0851024)) [(0x856a38996ab1b74245a473b47a80375687b286a12712021013540, (packedPaletteRows 11 0x462016900b402398034900e210710298604c24261095014)), (0x25b8a276b431954a45936779ab2085764357a9b18713021013520, (packedPaletteRows 8 0x2c4035201a5015120a8883430261213014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1394a58a2b683ab714649b8a054b9a6b4391856283021014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57a0438459236913597633a7a9756449657a267121012024530, exclude, color 0x39a086623873a791754a79268a7936456371856214021014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54879743623584a6b565177b6a9085672189267aba13031021840, (packedPaletteRows 12 0x5c042e008a88094204a08250226601128098904c440a0915024)) [(0x827493a3667514ab940865136b8547a6346538b7ba10212023410, (packedPaletteRows 10 0x1f40118202a1015009e601314098884c4226204b024)), (0x576b13a3795864a86924858624108624342a3576b417015023710, (packedPaletteRows 10 0x1704134407a104c901240530c098244c11260855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x91ba09863451b64a525b8a187967844b3928a87523012042310, color 0x759828760b5643a690486ab2475186693ba87ab120323437520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4215838993706a759745a71683a6954a97691a856510232021430,
    color 0x52a3106a78647913a694576419a80427692375647913025425310,
    color 0x481a279576954a29a493653871902485756438726513016023410,
    color 0x493814738a4086592678a19579563561748725466510232021430,
    color 0x2319425856a6a871589a7862645079465475683aa913012042310,
    color 0xa49682952172847337a8569475606859481356977513021041320,
    color 0x3687a93a716029655445a992a47834a6726785435410125023610,
    color 0x3428483a1369a8297a75946714506973898a56325615012024310,
    color 0x926504667a4357217218a972547964389a5385a48a11032034170,
    color 0x41539643748789628a027a89a35735a48a8975435620151013420,
    color 0x34579156a0264768975384248698795467264389a910123023710,
    color 0x127817a5903576896aa981958644a895663479a55630241041320,
    color 0xa25308929618526a6735972378a3939574a574364611086071520,
    color 0x19240788a234a65967839467a864761a8731a9825632019012340,
    color 0x8793a5045a1284365a47694746503976a36278917911082621340,
    color 0x3478289873206459a12736957684a578969534175610251013420,
    color 0x8a49568934667a92540835a79252384673627a847410121013650,
    color 0x27890237396a8295871654a84956589374a156785634021014320,
    color 0x895396a46728433a782a35a547905764862845174711012025630,
    color 0x81a5649837941a943a57821a49805768432a97566723012052310,
    color 0x45a608928659a837592437297a1656941a8375468317013016420,
    color 0x67834a1a629504382496018445673198535862799810272571340,
    color 0x6957728237aa561945083585a6731826742319869610424043150,
    color 0x24453693761a84785a087589713a9674397a84565610212029410,
    color 0x24098498a9672568a475a332178a761988a395415613025013420,
    color 0x36289841a54713673472a915678057684a2786954893012052310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2308] treecertify2128_2308 (by decide +kernel)

private def treecertify2128_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x124a36b78358b349b718597645603792568985716562041012340, (packedPaletteRows 14 0x2f04054102a0154c01e5011240389004410e2051048b8122320298414c04)) [(0x4326b87879a769319b1a1a9427a09546237a46855631028024310, (packedPaletteRows 12 0x8c405d400e9017300b8a05c4402209710288483c10ad840ac04)), (0x1476a3b8492b6a4338152a757590329a5769b6715652041012340, (packedPaletteRows 14 0x2290094086940544802209510288604424221097048b82214049d9010c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa29782593a3b7546449ab27601492a588ab926415303b012530, color 0x533a087942a3581692748456082739469867167142051912350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6ab503791156482879b68a78b879560a339246a54531212023910, (packedPaletteRows 13 0x15c006c1055402a810111098605c241e0917014b8092308118096c02)) [(0xa89b023137a1489b752179465684973a532598b65451082062310, (packedPaletteRows 12 0x6c021e00a28117300792004410a120f04868223c109a048ec20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x423b670831425a268549a8ab70564875b84a308161013537620, exclude, exclude, color 0xba5008722956a583431769786a8597b46b73887112023631520, exclude, exclude, color 0x87a2089842357656972b395946a1b8ab1546304112047638120, color 0x892a371a18476856427456306857492a7543857031512062310, color 0x943576a57952837a8283162a8a1074b6b6937b6121043041520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b670a9238b86379147695b6a4b3694728a785a448120210157b0, (packedPaletteRows 13 0xba005c402e010a90174203a023480a2280110488241c090e0293012)) [(0x5367b7423451a357945886a97940623a97448927a812021016350, (packedPaletteRows 14 0x2704175003a1045041a600d28069015c502e241711008825c40a21211014)), (0xb56a0872935193569764a7988ba78a6b253483753512021018690, (packedPaletteRows 11 0x36802f04054805a042480aa2201104a8483c21120849012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b345769781047937928a94b4561058b72b683516531252021390, (packedPaletteRows 9 0x17500ba2055042e8113280a88854242a0295012)) [(0x426ab4987937a132a976918415607651a3165a975632024014320, (packedPaletteRows 16 0x8c402600aea011480b98044a01e4817140b8905c44022097102886044211e0913014)), (0x841206b64a7a5948372a975bb967912b625863ba563104a021340, (packedPaletteRows 8 0x8d00460812810320208824c241e0885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x164a01773b929b313aba9687a973ba654a9436725624012024310, (packedPaletteRows 7 0x350212500110478484412260497012)) [(0xb85619471a327a3938a276465093a467593176b46452091051320, (packedPaletteRows 16 0xbd003e202f00914808a2045041281114048a01149016404311008821430120915012)), (0x128509a745694738a5617a465ba78263937a26185682041012340, (packedPaletteRows 15 0x5e010f0045410ba021d00a6480720208824c302e1093048b8224c10ae0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8735054691764679828754b8b695435948236a6121012032970,
    color 0x38792a6a0139796374b465549036a7a7543b665121a52042310,
    color 0x38b6958563aa59b24767a8097645835b3729867121012032510,
    color 0x547658b428a079a34627a8a40476815976b58a9112313036520,
    color 0x978456521379435846478465627815279516aa8012093032140,
    color 0xb72346946a15716588bab930918b4a452a73959012475032160,
    color 0x326b7aa7ba56265713b9b805396748576381a81182021053620,
    color 0x03979aab864b6a782064656b742019294167b741123430321a0,
    color 0x726054574751234a9697894aa56890718369a8a112323036520,
    color 0x428847a5a92657193a878503569187179658456312024034120,
    color 0x36420784a954958514673608964327b67952895121035837210,
    color 0x47869423a7865288a97a49039461a53789a6456112037034120,
    color 0x0955ab37863046938b976a57287359a03a9257a126121015360,
    color 0x59a0857b3a628a6538b4a465ba97866843b1227121012064350,
    color 0x732938a918563845749a5a03a52796597a24865261014042310,
    color 0x5031b8a6342698b939846594803765693b58ab8212041541320,
    color 0x04776836873053ab897a96283b4960694b32a96124121014370,
    color 0x85b0a368a739478145a456a73954b83a8415775212021041320,
    color 0x2564a31ba06897672ab46507ab8356634b2799b351412072310,
    color 0x3567a8899b7232416b75a45aa590b87282b6967123031015830,
    color 0x1670839887b617b492a76ab99b7368386924b56421012042310,
    color 0x6460287539248b91752a878537ba4694a71b8b7213031061420,
    color 0x38152a76901a97609a768540596832982374656142387032410],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x538722407944a8326a79926aa5960574889157640411013685720,
    color 0x89715024318539877a49a54566983a417326a714a421062062350,
    shareMany (0x24379a5889b84697b4317552706794528846532b6511063023410, (packedPaletteRows 10 0xb4017804aa805d082a600f202a8905444022095102)) [(0x34875a9375926892a4265a6ba0a374b688b7a6435611012023410, (packedPaletteRows 9 0x9c009c105e00ae811730089015c482e2201104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x39660075419084622874458774a87a56390a3592a912131235640,
    color 0x29876a3a71814953536787264569358a4342567a6501012042310,
    color 0x8239aa8126571398a5967a45660453a7939847525601412042310,
    color 0x697030854a282456952471389453691a87165439a812067137520,
    color 0x312869a643779a97a824784565064983a7a85246a801512052310,
    color 0x2174095835673a499a4862a4465a98716358a6215631072021340,
    color 0x413806aa579871792385949a562983a57374659a5621014024310,
    color 0x32a501647547894895639875a9184a267a9647318712023031450,
    color 0x0454a379562794a986870a215923780457a694835613126023410,
    color 0x6443089a7262381531958571967587639a4573467912021046320,
    color 0x2514095974671863a87386714859482656a238945631027024310,
    color 0x97a664838a228937836552a15019754a64a351687512073091420,
    color 0x345a7a6873997351a529844561984603a28943a16001272124370,
    color 0x68a707983467216a5439519685208796a29a83564a11023523710,
    color 0x8495076639a895a263185745637148a5676318425a21042021390,
    color 0x26798a546a581335966247574073956489a847234813012027910,
    color 0x6358631948230a9a450596465207a5938a5893617912421081340,
    color 0x459763a83a52934754177896a7806289534645a33812021016570,
    color 0x23418a6954a17308389468727695936a1a7123595602458012340,
    color 0x2587346536991274a56982a78063975847485a314812031016520,
    color 0x248701a79a936273589a486383589a16748615735612024034120,
    color 0xa96588a131873693277695245083a725435724985641016024310,
    color 0x89360987a53794169aa84245675286049241658767021514123a0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2312] treecertify2128_2312 (by decide +kernel)

private def treecertify2128_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4386ba483b5152962471399a26802974a5ba68b25691083023410, (packedPaletteRows 14 0x1e8207402b9800c902e210110418603c2422108304878093b201d8110c04)) [(0x134ab8563272a84947953b786a50a9647b88176a56b2013013420, (packedPaletteRows 14 0x70103804ba801d009a5005240b8a04c442e210110468481412260252c04)), (0x01546a7974832905a886b37839a2475a890b987a5623151014230, (packedPaletteRows 16 0x9c400d08068049300392034501a210510468814c240a109704228125b20158116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b8b6a6a15923a791547a24b04398756319476b5653021014320, (packedPaletteRows 10 0x1f011130089201c80822093090a81243022d8090c02)) [(0x23789461a72b85abb176659a10365ba7448573625641052024310, (packedPaletteRows 13 0x74803a201d082660131409888044126204f0c078245c049d8110c02)), (0x217b85aa83a8619b764b6597b03496578482637a5641052024310, (packedPaletteRows 13 0x74401a080d022e6007240b90144420220870c078485421258106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x766023984b85727b51a53472843956a757436a9128041061820, color 0x3760497698154ab13788596b485796485723956221053032410, exclude, exclude, exclude, exclude, exclude, color 0x218a6a15923a698547826a043987563a9486156453021014320, exclude, exclude, exclude, exclude],
    shareMany (0x2795a2437a608ab219b60448b56605893b78365a5643121014320, (packedPaletteRows 15 0x4e800b010f5003a403d1006840f40899804c90224055108a8825c241a0491012)) [(0x2765824376903a9219b80548b65905786b4a35b95643121014320, (packedPaletteRows 14 0xb01138047a200d081e820f40889803480a2281711088815c240e1095012)), (0x532705663b9124a579ba94a463b864b29a39a4764812051016250, (packedPaletteRows 11 0x2e020e88074208a02148082209108488223c09220297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb32750aa5781a9424582397489b08456763957849812013413520, (packedPaletteRows 12 0xbd0056201b00474806a0134809a2055090a8420c1206084d012)) [(0x2365b487a6415978489a31a81620a5468832a9675671023023410, (packedPaletteRows 14 0x2ea0074809a085cc01e5003240b8a05c442e2101104b8814c242a0913014)), (0xab2b809673896a4245723b14a5807456838976145912013413620, (packedPaletteRows 12 0x6c401e00a2a017440ba103d042e811740269404c30260913044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a29015614778a435619854653579a6829b3872ab723041021340, (packedPaletteRows 9 0xd880aa802d081a500110468483c12260843012)) [(0x5b4737b64a3842a575925828706397184138a497a81201501b320, (packedPaletteRows 11 0x2e009a9013410ba025d009a501124038a004411a180d090)), (0x4673ba497322586a18a286397084359a18a915435612056013420, (packedPaletteRows 14 0x1310175006a1035009e601328079015c502e221710808825c40a61205048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa86904873447358b9369a57985604795271a876113252021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98a654317630826487571a07384659a82597656143212024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3847b4a927258663169a2597b04a68973a8591475612081031420, (packedPaletteRows 13 0x7a003c041e00aea00f4408a045cc012501711008825c409e1815042)) [(0x213709479a2b6886b45a48b29908a4356643ab575653121014320, (packedPaletteRows 14 0x2700954401a100d008e500d20208a004441e181709078425412260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x24b82a3493185a879ba6545470ba9867a35b285113052092310, exclude, exclude, exclude, color 0x387b544bba8a77a12952830439a758184a79b56212031031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x367810194a5a86327952474a37560574828576419512032481630,
    color 0x34978a5346521a79578697a850239a865862943a6511024024310,
    color 0x72339a6749884547618595a370854329a82459635611026023410,
    color 0x821060769a838457579384a7641459612a7342967412013536280,
    color 0x237656779248a92154493a9a586418765138a457a801023053120,
    color 0x0376408261aa60599a84755944926835053824767a12137538210,
    color 0x215384774358269a6879496a5a098675497a45385603121014320,
    color 0x2153829846aa79697845497a29047385aa7348595603121014320,
    color 0x4128a69698775a412987359735803a74659548925631062023410,
    color 0x4327a437a895962669819815709a7485383746a256110a2023410,
    color 0x267aa95981298445713a93a65084756a985364725631082023410,
    color 0x3218a758a83279a617629458607953a846a473185642051014320,
    color 0x8a4704829857632193695335269537968a446357a611021074820,
    color 0x038a34916859165a456a09796825740685294683a821423023510,
    color 0x24630357a5882971a7568956498a4635736879524711042026310,
    color 0x2489a65637a18495457197a860524976878963255631023023410,
    color 0x478950a36a272138a4652397a018976526a578919512034614830,
    color 0x2a950286984792a145677895a807436591463a585633121014320,
    color 0xa29746a4637485756937853760689324529435185311021029470,
    color 0x3184978a629a75981762a7658053896746957a185642051014320,
    color 0x95a7765438252936812a493478a064a5793349876812061014520,
    color 0x178428a723632708a5469a6a479964a7898a34675603121014320,
    color 0x4673915a489826713527a5a6909387a645a984366712012034810,
    color 0x43670146a295679885a235278a478935678a95415612031031420,
    color 0x7105993823268a6a1947274658563479aa8357165642081014320,
    color 0x743569a6282973a927486948a038945764738a615612051014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2336] treecertify2128_2336 (by decide +kernel)

private def treecertify2128_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x29b072848b316435a35484967485b3698b563a925615012012340, (packedPaletteRows 10 0xb10158209a103d022e600110418240c10aa0491012)) [(0x2470ba5952385936a794372b69b71b6a459169ba5614012012430, (packedPaletteRows 13 0x158204a4045100e820f280792044500220910c088244411220857024)), (0x28a0728485714b39936469a2b4a563968a5736a85615012012340, (packedPaletteRows 13 0x13820bc04450822810f40249405c4202208909038420c1206084f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x149346b8b277b583b587a7262a90795461b659485632038012430, (packedPaletteRows 10 0x231009420aa084ca002209509078243c10aa0295012)) [(0x14904858a6237469a5b9752b27bb92a584661b5a5638031012430, (packedPaletteRows 11 0xe082f0089480aa1025008e280110438603c241e028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa4709343a9863a5357892176594567a82974556181062021430, exclude, exclude, color 0x038a7b41b364a089783715aa8728a4796052856124321021430, exclude, color 0xa904b9894120863361a487656830a7b9b789a70123124624310, color 0x0847361b977b516245823a486840529b3694896512913023710, color 0x23976b65848419b45a951b36487092637245656113025023410, exclude, color 0x810467397a4a647926392a81718349ab9ab7856223016013420, exclude, color 0x149a976a83764a315327863a0574296a7981556284091012430, exclude, color 0x02a48945a379a68687386273517025499574a56121356012430, exclude, exclude, color 0x46837b7532426284936a995a0794a561a569856121053013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x839034b27a31962865a69b4287b75b69384b78a15614021014320, (packedPaletteRows 7 0x15200e805511008823c111e048f014)) [(0x1928536674bb1479743b28a8592048a359747b815623051013420, (packedPaletteRows 14 0x2b010d4809a0855022680513002940444802208d0c0684834212a0917044)), (0x1ba458797368932a63716428ab7034a8579379185624051014320, (packedPaletteRows 11 0x4e202e9017440ba085d012e80532808920244202208d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x06a54787312798436910678935418950b756256124352021430, exclude, exclude, exclude, exclude, color 0x47953a67ab583b61894a82b930485a97894ba56013251014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26a474291a72b899b6a495b60b9563a4a679156313021014320, exclude, exclude, exclude, exclude],
    shareMany (0x40a87403723964b86a17565689a6a935872921787b13041521340, (packedPaletteRows 10 0x1301174200a0244c02a5005240b89014122e0493012)) [(0x6a9496b372851457987236145a70837564987594b513012023810, (packedPaletteRows 12 0x6c10360212a015440aa1055042a809540249804ca0022085042)), (0x40b7a4037a36845b861756286b5869357a2621b89713041521340, (packedPaletteRows 13 0xb8202c045510028097280a9203c481e210f102a86044210a0915042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5a4092572167ab164588b3a46ab39854186ba98343021013620, exclude, exclude, exclude, exclude, color 0x7256943714875ba685648a196b834079a7b6485013212023710, exclude, color 0x7598a73695a867926386a8b2052698a443567a9112013023510, exclude, exclude, exclude, exclude, exclude, color 0xa5476b37739242458945659b6980517387352b3126012016740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x375076584b265126a415294798a8a6923b49b678ab12031038650, (packedPaletteRows 14 0xf01118047a403d081e82094087a025c902e2801104b8602412260843012)) [(0x3178665a209834b7549b07283b640758b6aa69525624131012430, (packedPaletteRows 13 0x7880bc100d0812808340279803c90222411110888134242a0853014)), (0x0b92742aba489517983708682b7851470ab78ab95634123013420, (packedPaletteRows 9 0x174206a044ca02a480514068841c241a0907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x93ba938a048396725760b84a76076548258714a116232021930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x82334a164a776405a67809365789305794a945a76511252021430,
    color 0x7318097145a2895758936a42a81a6248379946a76513025024310,
    color 0x4326081aa986742957789391a68a7435986875a25613012023410,
    color 0x0815349483735609a697768129a67972564807856514231021430,
    color 0x2439527876a3164968a979a319537475a16a86525601052012430,
    color 0x521705a39780396a67a848966459a6718308947aa813252021350,
    color 0x321793687a216a459a4786a8927407a9865658975604213013420,
    color 0x2819746756a6a45945a931397810839426742a765613025023410,
    color 0x123996a7a42a68a8943786871294087916a653795604213013420,
    color 0x34107528937642928a27356a298a59647187a8515614063013420,
    color 0x2013457638a465692a48179a481a56049835792a7813052923610,
    color 0x14a29837676a85a784237a68253091a2456956185634017012430,
    color 0x649510a473186439a5762578382970a9862414567912035821430,
    color 0x79420a5923705846348782646849aa38760a68975613192012340,
    color 0x93a067837562893a786264a954641a98735825175214012014360,
    color 0x0a84372286762504928a651598a7145a960a59185634713013420,
    color 0x3750187483aa219564893179a569246785a25a766514023023410,
    color 0x17303657248a96895a4a896a827a8945367937565624021014320,
    color 0x28a5670374268569a47496346a905914783853a29711052321860,
    color 0x235a63984057868764a1251893a654071984a5969671432012730,
    color 0x14738294738a8645937a250685a67652987697385602141012340,
    color 0x234087565173561887a9a943469798a4265563789a12013024710,
    color 0x357037629a5614a74952848a943a4826579465979712031012630,
    color 0x5260845372147576a939a69a716a5634987486a28713012023510,
    color 0x94a3889a718645756925763726a6a724980415785602315012430,
    color 0x40945782616389815721a365837a79254689a6575632091012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2562] treecertify2128_2562 (by decide +kernel)

private def treecertify2128_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x28609251aa93724638b71373ba89763b4a8374565814021061920, (packedPaletteRows 10 0xb01114804a1034902e220110498425410a60497012)) [(0xa79b605241283684594978628a909387465374565813021617320, (packedPaletteRows 13 0x17900ac1056012ea00f408b9804c80ae2817120b8885c422e2097102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb462a8561249a78a673a23b884b0769a3745659913021013420, color 0x7085264a81aa679398598217153049874735669213026573a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a9459b3527084ba170437836ab5263981b286957802161315240, (packedPaletteRows 12 0x4c8055202a8817420aa0845022a804930048900444122117024)) [(0x9b8627a327a15b1a842398a56b8086475475b3615614063013420, (packedPaletteRows 11 0x4e08270113802ba105d0412804f240890104411e180f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9546b974271353418b8568a34904577569184a7123026026130, color 0x9850478443015275396756a93968176129578b8103242126340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34a0a2b6a16258b296958b27b78b49a568b3694a5614013013420, (packedPaletteRows 12 0x3c803e0112840f4048a01448082208f08418220c109e048f014)) [(0x21794a684a58764821683bb89057b349a37645b25631052023410, (packedPaletteRows 15 0x4e4026a0034401a084cc02a4807202988804412620550c0884254122a084d014)), (0x9a58426370573bb76a2b956527b90a14615347684612a13019720, (packedPaletteRows 10 0x2320138028a805500a2601114088904442222087090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69480aa30b4b7a938768597946528024681750a123121726430, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5460327ab184937b2a87985a234759a8b8b35471b712031015420, (packedPaletteRows 7 0x4e02129013408698034901a4041104)) [(0x1290748b6316977567a848b1aa0834b6584a365b5635212024310, (packedPaletteRows 9 0x158042a014c808228011103860542122084f024)), (0x321079a43b49857ba5376582a8475b1a998a54715612083013420, (packedPaletteRows 11 0x1e008a88054106a045c901a2101104a84844211a0917042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9438a5260769876a1796782a805473a6a975356134281031420, exclude, exclude, exclude, color 0x26753aa9418659a8338579078942a5892547656141026023410, exclude, exclude, exclude, exclude, exclude, color 0x7a6ba0362b834481745b839a4276989a8b71689012031417230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a09971687369a329ba47b8ab34a69877a836245614012024310, (packedPaletteRows 10 0x2f0085410790124420220830c0b8420c122e0897024)) [(0x5b73917048166425406586179a96045372794a389a83212527310, (packedPaletteRows 15 0x2e02170057480ba205d082e8217408aa025d00824809110a84254112a0495014)), (0x18a04b221b9638a774b99258a647a35b847b95315635021014320, (packedPaletteRows 13 0x38209c0445202288134086a024500aa404514008823c241a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2519034a93849a68377a2447681605748a9281568415012762530,
    color 0x482a01a64734953597789a63857046289291756a6813021521430,
    color 0x237506174a95915aa2866a93484095673798a4254813042623710,
    color 0x79824584a36792a3268327697a505176489a49865611053031420,
    color 0x29a59866435719451a7248a765837a48618342698601032032150,
    color 0x7319468648239123854a7895a027a3695a8923565615014024310,
    color 0x7214849a83a61565937919568803569a49468a755603212024310,
    color 0xa7980475106498459a5328367438a926037298566516125023410,
    color 0x38554369427a2817469769a54a07859421794a857602131015830,
    shareMany (0xb9249a56875631a61b3682873190146a897a72495413042072a30, (packedPaletteRows 4 0x2e0046022f0093480)) [(0x4527165b98a632a58293b7391840849657167a922b13042041530, (packedPaletteRows 4 0x7c8056081aa00b480))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x23701936a547498a96817815a8347965aa5296835614072023410,
    color 0x431547829674897a6591a826102a3984797648535613025023410,
    color 0x476015438835279627298178a96536a498757346a912031061520,
    color 0x89a4a87355703416a9720627369527684641958a9002131612530,
    color 0x82501967827139375a9a51645a348569749637826514082024310,
    color 0x427076493298a66981858a731a349875638a654756110a2023410,
    color 0x478730a3693684546a95a95210185976228476a15612034912730,
    color 0x9354156747a86a890175a76843870952415942388422631031960,
    color 0x2a90536857a468973416a7243490852a751749687413021821530,
    color 0x285466a84739967a7952493710a5976843764258a511032082610,
    color 0x5a905233461795273648a77498a837462a964782a912051014350,
    color 0x146976a37a37864895250879a358254678a254965602131012430,
    color 0x28609457145719a43686a578656a740923a942879712313032410,
    color 0x3570386915641349275a8497a462a597867a5284a812031042630,
    color 0x3a6847692751a973856a45178079a8354284a9675613012024310,
    color 0x303476819625781a879a9a657a756389441a98365624021014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2688] treecertify2128_2688 (by decide +kernel)

private def treecertify2128_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x75a096a3bb69729825273819b8a8b0a5174374564612013813520, (packedPaletteRows 9 0xf8807c0434a02a4057140684244112e0853024)) [(0x90658439a86b727a29243815ba3b4a0713537456a812018514720, (packedPaletteRows 12 0x7c104e0227008f42049401c80962417104b8424410ae0497014)), (0x80a5897654b67273562438152936970a1b537456b612018918720, (packedPaletteRows 6 0x12480720248604c24120909044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x487556743a281a8462673913a70714862a6456a123015025830, exclude, color 0x4372879b9a583a86b5b626540589a73128ab7b2113092051340, color 0x5423a3b717598982aa97982a8a97405b36547b7014213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34723a7859586b82656ba2b9a710864751b769a35614013013420, (packedPaletteRows 15 0x1e202304055004a404d10128409402a9403c900a280510808824c302a1093044)) [(0x06b2aa5961580498b4718b87369358760418ab635643251013420, (packedPaletteRows 14 0x2b10138202a8035042e480920228903c440a21150c078481c2126048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x87a943a62453762ba9561378560b594a567a256114032021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4908b8632a8373274897a6547916aba72b6916a131062021380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23b087b61178958a279a18456680b934759b7642a71306292b310, (packedPaletteRows 8 0x6c022e008e90074203a012c8092210b012)) [(0x34ab868a416872947a8b3929a0b96748a7a3b4965612013013420, (packedPaletteRows 12 0x3c404e081f004d28079015c502e241710808820c1106084f012)), (0x349ba68741856aa564728329b0453b7868a36749561201a013420, (packedPaletteRows 11 0x5d4026501324089015c482e2201104b8811412060883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x942868a5078547a52a1b26a9790a45358a46956121363031420, color 0x4380784a2a519978b6568ba926b83772b6a3856113024024310, color 0x437093695676714273595aa24879568a2564956181083023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80a6b95a6765934518423947a275084695624817b412031712530, (packedPaletteRows 8 0x3c044d200e8113280a90134440e210f0c0)) [(0x149ba6a5831789277842a82960973458a84936a15632051014320, (packedPaletteRows 14 0x2ea00d4804a0434a02e2817120b8885c42022097102386034241a108f012)), (0x143027a6b21873699ab4a956bb5739a868735a9156b4021014320, (packedPaletteRows 12 0x8c014d041281094044a013ca002209110228603c240a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1708274a965a7924668a5284539a61456197a56332057014320, exclude, exclude, exclude, exclude, exclude, color 0x380742657636a7a58a54281a38759497513a656214026014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x865043729465945a1376b7853a2b9486545261b87913021021430, (packedPaletteRows 11 0x46082f01158046a0455012e2101104a84214122a0895014)) [(0x24167379a315ba537856869a7086942735726849a914025026410, (packedPaletteRows 10 0x2f04058085c01250826481712008824c30220917024)), (0x2956b3712495ba6748a686a170b384697a97648b7813012023910, (packedPaletteRows 7 0x16080b0049410590104410e1215042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x06822a43678a578759698a6537854960345a856114231031420, exclude, exclude, color 0x675a3614a85a9278748619259640838a5297697014217026a10, exclude, color 0x729637b856b9743861a839865a4730a8734655401521202a710, exclude, exclude, color 0x012863a09a75997a18546143a765807a6458256321462042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9422864a507a59763aa102579280596473a867456511393031420,
    color 0x34980386a25679521aa49785aa479583676298356511072024310,
    color 0x2478a3364a75948631985a978085472a6792a8456511023023410,
    color 0x84396a197756a35279218637a580987426a62a476514031021430,
    color 0x2476118697956234879a8589254537864a1589365603021041320,
    color 0x2018875294317aa87996a164554a08937379a6826913042542310,
    color 0x9126938477a826a1587a278690a659378843a7195643021014320,
    color 0x086374718247a9255983a936893a06547782936a6514162023410,
    color 0x1a54734862518a9624897915a986a537062374855703612024310,
    color 0x42561a18673529869a9a733975808495671268455713042041630,
    color 0x83a74932889a4576213669582079a4615a16954856120a3013420,
    color 0x413975482957a2567631698a107986a4528a54695631082023410,
    color 0x8790863a5a53724a2623483145676094135573465412018618720,
    color 0x02867345a2a907a8147659953289a8573178594a5643121013420,
    color 0x39a08576324538785482714566579a13492346754611062029380,
    color 0x4180a239575964a768986827a1975684a95873165632013013420,
    color 0x4970827a48365164a2653567963098754587a2499a11032532810,
    color 0x3a91881365676529753aa2971087a9246276a5895644013023410,
    color 0x860754732a952a744836974a6650831975398672a911052328140,
    color 0x15a279574683892691a86479a0387a95648a91575632041041320,
    color 0x07a652345314868469723895a72468079a5374565812013917420,
    color 0x489a232787348984a626056913a946517175a9685605132012430,
    color 0x38640927aa17268a9752984650765483a25a48377613012514390,
    color 0x26a0398163895746451a5a9748409265779a48126512031742830,
    color 0x296a7374128578a595368761905864a92364597a5a14013023410,
    color 0x30a473926851689372989581aa3486975825a6345614012024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 2816] treecertify2128_2816 (by decide +kernel)

private def treecertify2128_3074 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a890281a7464279962525987534849a387473565811036061a20,
    color 0x6807130a42376428a9355828a694579638a364575a91021971320,
    color 0x730852a4946237a38919672578a94603578473656a81021514320,
    color 0x69593547a4338a7945782368a8195046a51976458712012026430,
    color 0x8243237a7681758295a66943794a668597a365475a01021013820,
    color 0x952539042a176829a7866243a43840a6531365470611097371520,
    color 0x6a243497523560784a9256973a118064973365478001215713420,
    color 0x508a78942371623564624878a69a370689536547942101451a320,
    color 0x825956a435234874926837a67891a496580364759701213016420,
    color 0x24903a868257864a9a368927a47511769358a7965631042012340,
    color 0xa29760894358a76795473885a241869a540374655001213413620,
    color 0x8a30235a964278265a97825729a4981537a374567511046061320,
    color 0x573a962842a683a8671457472699403a758374568601021514320,
    color 0x517736024739382669a84518829a4891a3636457a601025451320,
    color 0xa038752498616803953670958a9609374a8374565621215417320,
    color 0x8275a2015937683493a61a46789a4396075364576001241571320,
    color 0x7340265284a927835969a7a974640a36578867a45613121014320,
    color 0x29407a8a865a236513759449265304596a81749a5683121014320,
    color 0x4567391586840987a5078398562a04267953745629121230a3410,
    color 0x850a67283178269657439a27639639850a737546a901521413820,
    color 0x25a735965721a689983a4803a742396a457374568901218017520,
    color 0x4650827746319842971a356879aa9835647845715623021013420,
    color 0x78506835a9624a91a54318a8127695a2837374569412024076510,
    color 0x70a5903422891385674389931a66492573a36457a812018564210,
    color 0x48913318a62789a5671a5698765079a5384769485623021041320,
    color 0x7086549278a943643a283aa59711a4987569a2575631012012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3074] treecertify2128_3074 (by decide +kernel)

private def treecertify2128_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x35417938897089452576810a674a35647a6251799a10232621530,
    color 0x428a017578365734a8699a92a48765a2835168275613041021340,
    color 0x43650a17758495298689369178aa4965773649825612013023410,
    color 0x058437a419534706a92471689635a2975607628a651a231021430,
    color 0x27a6413819738964985a567215487657467259a84903012052310,
    color 0x053743849619720378192968685875630a3495876512154024310,
    color 0x59341261287265a36947144a7898960577658349a703821051320,
    color 0x0a6834a31674716a4591787938280496a27945835612525023410,
    color 0x84743a5952369a279863783a827a97840197a6455601216013420,
    color 0x4179085724606a73895362a528a49a29560576895633141012340,
    color 0x217708383255296874069a39a58a670539536a785644121013420,
    color 0x293851745a7493678a53063924646783976493280810125625710,
    color 0x01a34475663809a4977658358a789a56098a56425622131012430,
    color 0x481025a67a52378953843968a82959741a5563477916023016420,
    color 0x4a30594274878925895a927a261689a7318a73455631015013420,
    color 0x2740386456a14879972a28a8596657a4989a14575631053013420,
    color 0x21704a339768296a589875a39276984a3783451a5641025013420,
    color 0x218073539a4a28a47979859a26164795a8359a615641023013420,
    color 0x64501a837576949835743534872a4637827936818912021021650,
    color 0x2653a17847381939658245a178607358648536275694012024310,
    color 0x79a492883676801926973504a71535617384635705102143a4620,
    color 0x489058a389453017a327976a54673198424a39816a10252124350,
    color 0x14a086269288579a843a57a13727351a89573a465624016013420,
    color 0x593460a35692342987a6177849508673537165a98512041721340,
    color 0x1344596875a613297a8265a158709a86445683276873012024310,
    color 0x70839924685a27256a627837a69a45673139754a5641018013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3076] treecertify2128_3076 (by decide +kernel)

private def treecertify2128_3080 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x84340a955a997a837236a2366757846a929561475611082021430,
    color 0x738403899472517668916a459a524837992a36875611026024310,
    color 0x2475019397429894673a586a5a7345689835a6725618012023410,
    color 0x237a8a34365648979485876aa73079482a1924a55611026021430,
    color 0x398642a627414938a567285a4658a37967a358695901012012340,
    color 0x34078a9a59120863761598475693087a584537965012124624310,
    color 0x32897969563537a47a487145610a47836a6813946801252021350,
    color 0x0943569681a84605453a7973a27843960a9378265612125023410,
    color 0x6587371759443a3928a891456906a3874183a2962401252061350,
    color 0x364860a95232987a7a8354274560879435123458a711062514360,
    color 0x25709466a78275943886194561693487a7381a42a831052021350,
    color 0x2396308644975aa48792a75460a71539475a39218711062521360,
    color 0x72a3a1483a681795375096465389450a7867453a6001212524310,
    color 0x7a6215095618496248a3578a69a043a8791374563912025871420,
    color 0x23407a5836917a626894789aa299378a19a318465641026013420,
    color 0x0874a29634276409a5978a25819865a47945a3165631213013420,
    color 0x79643a8289a0749356a80635680674a926a472895912131012430,
    color 0x375073942a6a85a8649827659194a87568a546135621013013420,
    color 0x984075a572951476485236498a174369832896746813012023750,
    color 0x27a7369241952a915686a3a97051874a934a15675643026013420,
    color 0x6780a46541a4952789a397163562537984a849a3a312021081460,
    color 0x7876245349648935a519260797aa826451954a785603131012430,
    share 0xb92082367952645886a37b8a935a941b813584765641016013420 (packedPaletteRows 0 0x0),
    color 0x084673a4628913a2585a9734a789054369a235744916012726810,
    color 0x83738147590613a82579484655947a836235497a6501212a24310,
    color 0x405a9793497a26842668323781358a479a8634175621016013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3080] treecertify2128_3080 (by decide +kernel)

private def treecertify2128_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9046316853727a4965a174785a37a05495a419628412032921630,
    color 0x739403a186328a6558794a971a6249378824659a6511025024310,
    color 0x2473085969824a9438175a739a937468584a567265110a2023410,
    color 0x0379798416352409a581659673828547690286796514321021430,
    color 0x736324929741258645a96586a37a53467546a7919501021013420,
    color 0x2683537a82137a959a782945606a43875479582a5911062064310,
    color 0x2164723389a8359698a44976270645a38a3485765605121014320,
    color 0x8135058624703978a249478629473568073649585629161014320,
    color 0x726523418974a5453074a478950a1276883619259a01623863140,
    shareMany (0x3269534425769583b6a7288a4715780649186a747411032012630, (packedPaletteRows 3 0x4e400f0115410)) [(0x49a36b4a34703519277596b97a65760189ab25746511232024130, (packedPaletteRows 8 0x8c8046201301098048a804520228211408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x625370983975a445538aa976202a41867786a1949a11023823150,
    color 0x308643a655291745a9787a8962970486592a78438711023623410,
    color 0x9348267932a57445a735825911304a869754a6915001627613420,
    color 0x7640158463136a498a28679a4785879a14357324a912052027160,
    color 0x4380547935227a867aa6276289176835981a53945619014014320,
    color 0x16a052778532a98496813a2a7a374958647689155634021013420,
    color 0x794082a324625867659a4987aa564937881a53945613021014320,
    color 0x36a08794268153739a47a582717365a988453a615621024014320,
    color 0x98304878aa7613352469716a94a93786567a49285612012024310,
    color 0x29478382507a2969a507798a68095a37415a73895643121014320,
    color 0x59705932384312457a678984679a6327894486734812051016250,
    color 0x16582a4376a72309a549782849676489a94873a65603121014320,
    color 0xa0498238a5631764672459645479038515271a9875130a2812360,
    color 0x6a90a4738275163598645819a7493586a45a38928612012024310,
    color 0x9694aa783138528375964526703a796583a658915621021014320,
    color 0x3098a63541263772874298675a745893645976a15621051014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3104] treecertify2128_3104 (by decide +kernel)

private def treecertify2128_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x87640182536754459aa3765746195486223189a49612013032870,
    color 0x382701a9a93826785376a495765473a98491385a5612041041320,
    color 0x1385027a39639758716a4a257a869753463a74155624021014320,
    color 0x04394682793a75782aa9085a7288759a043384676511251031420,
    color 0x92487893686a54564a1547a47622a598665971387a01021021940,
    color 0x87a4a573628364462959375470964513a62358949311012025670,
    color 0x52404a836175947a93679681387065a43634a785a801212326410,
    color 0x249793aa8861474567597398a0827496335a46285611025023410,
    color 0x52909a635637834740561834a765349a86a97843a401212825710,
    color 0x58a0856374287562732a46743a697614a8364937a311052021850,
    color 0x54804a63739593657516a2786869347a21a237486721041021350,
    color 0xa6772068a91458343756192a604985762465a9389521013832410,
    color 0x268a53779214a7398046192789483502746798325001516426310,
    color 0x4a867343687305769594a725a96036249a8958265a12121014370,
    color 0x24685603592374a4836a47574a8a9617873981a21801012726340,
    color 0x6490a873686354945659275377849513a21a5498a712012012460,
    color 0x38908459a256786a93a44582aa479635871a36955612021014320,
    color 0xa58754a3687305934a6717596036149a864398159621212024370,
    color 0x07428a94a35965139768a79423960578a13487a55682121014320,
    color 0x0648583937267513a509276983976508413987565642121014320,
    color 0x06924733778a658639415695a825860497a48a39a312021514720,
    color 0x56315a93786574267448057438a4361a7a7246939a01212023680,
    color 0x784230a36987655734a5876740615438968439124a12012912370,
    color 0x372052a932183659487269a85a34657898a654915617061014320,
    color 0x2799a3613485634540678571957634098a4837659601212527310,
    color 0x707a4376253484565916a34894a69587219865a49821031021730]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3200] treecertify2128_3200 (by decide +kernel)

private def treecertify2128_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa9057948a2485382614a093874975604859248a76013132127530,
    color 0x7384a9345251676873a54528a0a879354926a4875611026024310,
    color 0x43680797a84527a982a59a587a394865772456935611012023410,
    color 0x394757139078656928a1082859380a76459586975614231021430,
    color 0x7869391652a48343751978a846953768434189765602021041320,
    color 0x84068a135657393a97576256493a0715824835a17912042142360,
    color 0x71685326982395a156a8249a70947a635957a8165643021014320,
    color 0x328a791544819a67713658a670295764aa7368256514023023410,
    color 0x13956627a538a8977184472590a8397568364a195624021014320,
    color 0x827067254645a34a6559289578131a967846879aa413032012650,
    color 0x82a06426712513a9a548759a69438a75661853a75637021014320,
    color 0xa760595467286287924a5438138496a5727a46388511032039610,
    color 0x138841372a56a2732689675190346a89595867345649012024310,
    color 0xa24388643970654789537969a2101947a68375467810215613420,
    color 0x04697285a8a526538aa701729544870951a493786531921041320,
    color 0x46a2881230793473695879546963178503897a51a910242561340,
    color 0x3970482452768365376a4892aa4536987718a954561a021014320,
    color 0x36758986142097467835a93152697385085432690210124543610,
    color 0x863784285793371a1746a94260463789591346a85625021014320,
    color 0x2055137678a4745693868924347935280a8637543610126429510,
    color 0x98529647254a813a850368762194867509156437a910243136520,
    color 0x1753a28a682963a978450767825674a389a345765604121014320,
    color 0x26798438a0394758a387a14653a619870a5937167910242126340,
    color 0x8a36724354502a457149382975a73896095a48130710621613520,
    color 0x283353601795749865474671897864350a5697485810212426310,
    color 0x8042438a97564879657917a82901374a87541a835632125013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 3328] treecertify2128_3328 (by decide +kernel)

private def treecertify2128_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x82751043a3969a7687265a415351946075486a54827491032821630, (packedPaletteRows 5 0x118208c041504026013240)) [(0x63978420942301586576327a9a581905674891a67458a1312452630, (packedPaletteRows 4 0x3a040490122209108)), (0x25371047a7a9896359625a6143849a5067486a15829491032821730, (packedPaletteRows 4 0x5a082d0202600f202))] [shareSome 0x89664b7a7a8a258445363451598211506872b7380a12023137640 (packedPaletteRows 4 0x9a204d08268217240) [exclude, color 0x04735861b45180a475963486348976a0ba2758a213215023740, exclude, exclude, exclude, exclude, exclude, exclude, exclude], exclude, exclude, color 0x03296872a84518094a694141657956470854a927a712353036210, color 0x278464109a55848a65932763491506748512a7940731012982530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4228 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4228]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4228] treecertify2128_4228 (by decide +kernel)

private def treecertify2128_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x73184098a3592716a5a934548a19a6248379926375a651025024310, (packedPaletteRows 5 0xfa007c044490224041104)) [(0x7319803a645a291875a81794967aa6249378824356a651025024310, (packedPaletteRows 5 0xfa007c011d08264041104)), (0x436780a763595139897814521a86a923675882954a6651024024310, (packedPaletteRows 4 0x3a101d009e4041104))] [color 0x0324a8956719527479461057a288164503a483696512389031420, exclude, color 0x7683625939753178a918a45468170a4364a283919412052062350, color 0x638479201a679a68541a9a754830745695269834a412032532810, color 0x17234897635689971a565a84709437a6883a65176524021014320, exclude, exclude, color 0x23173587a726a99a619854a7106895374894365a6541052024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4240 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4240] treecertify2128_4240 (by decide +kernel)

private def treecertify2128_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x24679015a8a4258948739675a137a73469588376942651012023410, (packedPaletteRows 3 0x1608224041104)) [(0x437590157a68a4628498239961a8a2845967739a856651013023410, (packedPaletteRows 2 0x130041104)), (0x241760a6935824594873a8659718a834965787953a2651012023410, (packedPaletteRows 3 0x1608128041104))] [color 0x03248a499579165718987676a2881704a954657a6512323034120, exclude, color 0x34754928816a76963a785a2950a675841815a4366512023031420, color 0x34186837759a542a869859716a06937457423a966501212023410, color 0x65180781a496703a394579368980a2317a4739580521265234160, exclude, color 0x239a1587648757a98635931a60628a94774836526541015023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4288 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4288] treecertify2128_4288 (by decide +kernel)

private def treecertify2128_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0327496341755a908a8548176968522a48967079645651321021430, (packedPaletteRows 4 0x3a401d080e810f240)) [(0x03174a69489324687a9538a719685a5274a06972a96651321021430, (packedPaletteRows 1 0x7408)), (0x0328a78541735a648946a7106a85322946a0786947a651321021430, (packedPaletteRows 1 0x7420))] [exclude, color 0x04378241889a56396a910756a9374569083a76486521251031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4354 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4354] treecertify2128_4354 (by decide +kernel)

private def treecertify2128_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x743a28a43a9687562142721959652116495a5981346650083013420, (packedPaletteRows 6 0x1f400f8807c043e00aa4815202)) [(0x731a48299275296a36583154649a683647988a43719560021014320, (packedPaletteRows 5 0xfa007c103e022a5011202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4356 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4356] treecertify2128_4356 (by decide +kernel)

private def treecertify2128_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x093847694617a530938752485a277283a69059a2487651165024310, (packedPaletteRows 3 0x4d04225015240)) [(0x7213603848a5049a365798956456a9671830938a6715a1242021340, (packedPaletteRows 4 0x7d003e200a8405402)), (0x0327345847a5269a8a91389066755a893067984673a651124024310, (packedPaletteRows 1 0xf240))] [color 0x0315a846347956714695a6988a479205a84476838721213023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4360 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4360] treecertify2128_4360 (by decide +kernel)

private def treecertify2128_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7186526734a982395a13897295a60a4387659374516564021014320, (packedPaletteRows 4 0x7c103e021a5011240)) [(0x7195826a3a5982376a1358724a9506438a75937681a654021014320, (packedPaletteRows 3 0x3e801f010b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4368 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4368] treecertify2128_4368 (by decide +kernel)

private def treecertify2128_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x783a16453954917a646578128a35029784534a23986651026023410, (packedPaletteRows 5 0xf8807c043e00aa5013240)) [(0xa837164537a8419a54659712953808294753927486a651026023410, (packedPaletteRows 5 0x15a00ac045601228207280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4384 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4384] treecertify2128_4384 (by decide +kernel)

private def treecertify2128_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x13298a74694a937a36971584586a07a83654845731a562021014320, (packedPaletteRows 3 0xe081a5013202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4416 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4416] treecertify2128_4416 (by decide +kernel)

private def treecertify2128_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7424083593873569a29a68176516a7a67154895942a6a1032021430 (packedPaletteRows 3 0x3e08129009420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4610 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4610] treecertify2128_4610 (by decide +kernel)

private def treecertify2128_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1378069582a65a39312427954687a94376587a834916520a1014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4672 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4672]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4672] treecertify2128_4672 (by decide +kernel)

private def treecertify2128_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x24150426a93871459a7679586359936a7584a754862781032032a10 (packedPaletteRows 2 0x128409408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4736 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4736] treecertify2128_4736 (by decide +kernel)

private def treecertify2128_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x13253194a878963a85729a76a78107496a38896a524564012024310 (packedPaletteRows 2 0x71007402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_4864 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 4864] treecertify2128_4864 (by decide +kernel)

private def treecertify2128_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x28540638a72684329417939a569a5795678a34374567a1021016820 (packedPaletteRows 1 0x5808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5122 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5122] treecertify2128_5122 (by decide +kernel)

private def treecertify2128_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1a820973784945a83a36431565632946a7589785a12652071012430 (packedPaletteRows 1 0x3820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5124 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5124] treecertify2128_5124 (by decide +kernel)

private def treecertify2128_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2476039a57a8a245398674716546613847a93a81692891052021350 (packedPaletteRows 1 0x5820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5128 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5128] treecertify2128_5128 (by decide +kernel)

private def treecertify2128_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x09834a7992857a426a8150a2756856437098146a897653121013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5136 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5136] treecertify2128_5136 (by decide +kernel)

private def treecertify2128_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27043185a369541675489a16a57949205a677836925961023a23410 (packedPaletteRows 1 0x5808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5152] treecertify2128_5152 (by decide +kernel)

private def treecertify2128_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x173802957a56a3993184a78654a8a48637598937415562021014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5184 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5184] treecertify2128_5184 (by decide +kernel)

private def treecertify2128_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a4506383772614389a5476a17988964537a67835a2941012025310 (packedPaletteRows 1 0x5820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5248 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5248] treecertify2128_5248 (by decide +kernel)

private def treecertify2128_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x18a5398754718a23a96945a62749046793584937851562021014320 (packedPaletteRows 1 0x3820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_5376 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 5376] treecertify2128_5376 (by decide +kernel)

private def treecertify2128_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa96a032525138647a3748451854792968a435737456781021061a20 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6146] treecertify2128_6146 (by decide +kernel)

private def treecertify2128_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x876a436872459347aa8152506359282a854714a7968560131012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6148] treecertify2128_6148 (by decide +kernel)

private def treecertify2128_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8269031858a134759743627a654646973a81a7639249a1052021350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6152] treecertify2128_6152 (by decide +kernel)

private def treecertify2128_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6294360529a64187554739887426059872615381a96a81023713540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6176] treecertify2128_6176 (by decide +kernel)

private def treecertify2128_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x729803543731a6564a94816574a88a6749322693847a91051027350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6272] treecertify2128_6272 (by decide +kernel)

private def treecertify2128_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7a9843639431652a786869545278095a87341435897562021014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6400] treecertify2128_6400 (by decide +kernel)

private def treecertify2128_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1407394527785a969a2356a91682a89461578376549562013013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 6656] treecertify2128_6656 (by decide +kernel)

private def treecertify2128_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8407394257a962338a6685a2a745734a6859956a814561021014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 2128, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2128, 7168] treecertify2128_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 0 4 [524, 560, 2128]) := by
  apply from_cover_form_goal 0 3 [524, 560, 2128] [2180, 2306, 2308, 2312, 2336, 2562, 2688, 2816, 3074, 3076, 3080, 3104, 3200, 3328, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 2128] [2180, 2306, 2308, 2312, 2336, 2562, 2688, 2816, 3074, 3076, 3080, 3104, 3200, 3328, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2180])).mp certify2128_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2306])).mp certify2128_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2308])).mp certify2128_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2312])).mp certify2128_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2336])).mp certify2128_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2562])).mp certify2128_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2688])).mp certify2128_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 2816])).mp certify2128_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3074])).mp certify2128_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3076])).mp certify2128_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3080])).mp certify2128_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3104])).mp certify2128_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3200])).mp certify2128_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 3328])).mp certify2128_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4228])).mp certify2128_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4240])).mp certify2128_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4288])).mp certify2128_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4354])).mp certify2128_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4356])).mp certify2128_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4360])).mp certify2128_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4368])).mp certify2128_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4384])).mp certify2128_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4416])).mp certify2128_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4610])).mp certify2128_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4672])).mp certify2128_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4736])).mp certify2128_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 4864])).mp certify2128_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5122])).mp certify2128_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5124])).mp certify2128_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5128])).mp certify2128_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5136])).mp certify2128_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5152])).mp certify2128_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5184])).mp certify2128_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5248])).mp certify2128_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 5376])).mp certify2128_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6146])).mp certify2128_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6148])).mp certify2128_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6152])).mp certify2128_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6176])).mp certify2128_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6272])).mp certify2128_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6400])).mp certify2128_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 6656])).mp certify2128_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2128, 7168])).mp certify2128_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1042, 2128])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1042])).mp certify1042 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2128])).mp certify2128 ht
