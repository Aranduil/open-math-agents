import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1042 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x071ab32b98a246984547694837b59a12806ba1355656213013240, (packedPaletteRows 17 0x18400c081d401e900f40889404c241a0913014a6405aa00924128c09422215028a110448)) [(0x376b490b589274a526a841ba4057481026a792176513963013240, (packedPaletteRows 20 0x3c801e2026a01148089404c482621110c088484421259014c4066045a242d0a14848b40a595020a10a4c0)), (0x0978a3254a3b71489541678b40b94876508ba2b75631351012340, (packedPaletteRows 14 0x2690150c0684234111a0284d0025801244092104904a2a0294218980c448))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a329107a76432589b56075a66893794088a956124135024130, exclude, exclude, color 0x48392ba4391608634265106755a98b6705287a5142a31b21430, exclude, exclude, exclude, exclude, color 0x2176538a48b97a3a960b4518a57bb4976a91b56026231014230, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253460863978bab747a49b4a5081b4530ba571956512812012340, (packedPaletteRows 18 0xb20058809a403d082650130c098481c212a090702436401b081950109208488424118a40c508)) [(0x2a6b78045793a3b7494b34a6b01879603b6a751a6512812012340, (packedPaletteRows 19 0x16400b10115009a10550222241111088824c0925900cc2086044aa0251812890944252142d0908508)), (0x2697b07459356b8a44583a48b081b693098b51ab5612312012340, (packedPaletteRows 17 0x59002c4035081e5013090a80a3b400d9012c2074a03a481d220e90874823a408ca408508))] [exclude, exclude, color 0x362ab04574832856b97b31a67b97247b9821856019346012340, color 0x014ab326775324a5627887049638479a83b8956125165013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b76a9493201857542807b4931b71807933a656425915013240, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 47,
    shareMany (0x09a6253473451b367416a278607952a860975b89a521431012430, (packedPaletteRows 16 0x9a103d0216280b12058814411120496c40b4a01a422d1816850b4245a112ca416508)) [(0x649518a393b723509726510457b4718057648a869712432b21630, (packedPaletteRows 21 0xda006c404540226011120b8845c1229a012c20960452c0292814920a48852422920968c0b4481a1200a806508))] [exclude, exclude, exclude, color 0x498873a52b9501497637ba42872a8616582575603639b012340, color 0x358722046a654739869515a40891360759ba89412713401a230, exclude, exclude, exclude, exclude, exclude, color 0x058168374353296724b57a460976b565089bbab112432021830, exclude, exclude, exclude, exclude, exclude, color 0x6500248aa19607714332768b7a5348659085b9a321451712430, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1485602a73546a484967b5609763820597ba8b98a321321017460, (packedPaletteRows 17 0x38401c1025012e204709038424c121d811691024841240ad1214850a42422092ca406508)) [(0x1722937484376b0856ab06599ab1504856a92a895613413023410, (packedPaletteRows 21 0xf4207a043d012e221709068245c05098404c0895403a501d240e91074843a411d2056844441221482ca10a504))] [exclude, exclude, reject 65, color 0x865940342376507421976481675420856ab9aab123153813270, exclude, exclude, exclude, exclude, color 0x59007136546267b21484a5938794680a97a987a132132425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b98366399a748ab029abab2862681509775a57413263023140, color 0x560932057344b8945610489b849727508687aa6123173813240, exclude, exclude, color 0x0a5687254675138bb91609b34834607b5848671217321034520, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42bbaa0553877196b3674027458952417205898b6536316012340, (packedPaletteRows 15 0x2700134015140a890544422211310278240b102d8416c08a5404a42212042848)) [(0x19852ab334b74730989a70682bba798708ab92356521641012340, (packedPaletteRows 18 0x708038204a2054c0165009140a88854408e1089048780a23202d600c910b48132241d0a0c814)), (0x1b56270334874a3868b9597a20a849b09573b2365621541012340, (packedPaletteRows 17 0x38401c105d202a810914078903c421e20530909828440929880ac08b4905230251092844))] [exclude, color 0x01493a95278a489037b66a241b564a856b32856135b82012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b0ab248735142318b05746627a974b0985a948351721915320, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x749523a9137b81509a6b8904862b70835a29764bb512314a24310, (packedPaletteRows 19 0x3e801f200f8207c01252022880140459401c481a20510486610430129280c920a4885240ad090c824)) [(0x2b4894303ba505964678a9ab1878aa1386290165501234b621340, (packedPaletteRows 19 0x16800b04058080a205d0822501311098483c1215880ec2095804aa00d24168c054282a1215088e824)), (0x386a54b094ab20b86523ab791a7941a0389b66150812342921340, (packedPaletteRows 13 0x78805a1034409e090b0244640330815500e910b4813a24010a0e814))] [exclude, exclude, exclude, exclude, exclude, color 0x04a9415738b23904572b7285668787a540ab4b9131832021430, exclude, exclude, exclude, color 0x0345a47a16827b84b2767805689565708116595312342021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a7098376435124087b3062926157b10475a848a9a25613813420, (packedPaletteRows 14 0x17040d480aa2055022e8091108b88234212e089701466044ac0115006902)) [(0x973abb0482a314b8741076ba389a5258790636a35621251013240, (packedPaletteRows 19 0x4e802720138409c104e0427004f40889405c422e20971028848231015808a90444602a21110a08848)), (0x1ba7380aa85902967244953a5649b976318503b76512162023140, (packedPaletteRows 19 0x5d202e809130048884442222049090a8422414160913024864053021d8090a80b48142241d048e814))] [exclude, exclude, color 0x6819a0b37364297b45b29a4397a81a8967a745402361b013620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21a90084785b346939867b167a74956082a545b1232a3637410, color 0x3579a15b1a76907484253a6b35029468574567b0212b1691430, color 0x1b862408b352599a05846564b834692057795a0321b31961280, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079a238783594b7b1846704914b959a15207b2565623153013240, (packedPaletteRows 23 0x3d022a6011280b89044301a121108468284c091a0292c2046045301216010910848442412120568c0a4425211290494814)) [(0x2617b4089483b971a52a3750387510726b5918595634264014230, (packedPaletteRows 15 0x16201a900d40899405444261215050b8245405298416b00a4904a1421090e824))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x3927014a439895a5b7b8a5a8910873a29526567104324524310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x967456935a262841803747a8430317489514ab5102562327160, exclude, exclude, exclude, exclude, color 0x6895538374b5a79620168723490857462919bb4107231621530, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x145b702892836a394784677658391a59754616ab5602132012430, (packedPaletteRows 19 0x5e802a881728008a01c422a1813084a8285411220496c80b6202b082d8110a8034a05a40ad1816848)) [(0x23b71b42a438508a67951317256a48b85961aa755606342012340, (packedPaletteRows 20 0x9c101600a68407404b98004502e2417110b8825c4092181102496404b102d8412c0895402250251812848)), (0x1427a0ba48965b493a935732786539727546aa76560b16b012430, (packedPaletteRows 22 0x780118801c100e02229009420894004502e180709028424c0921a004c8086101302216012a808490424221204a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x042b7283434866907ab17792b35687ab469ab65116832012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x290736a2a36541507547975465788342969a86b10231a412350, exclude, exclude, exclude, color 0x45b83487697980ba13967249b46119835632556201652012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b457a03663143689b9a808b5a75914854a094a51912132025630, (packedPaletteRows 16 0xbe0016101a90174207a045d012a600f10868421c1219880eb0075405a442d1810890)) [(0x342142839897b97a0569bb0a24a5b41057ab97a55611352012340, (packedPaletteRows 21 0x7880bc08252012841128068901440a2181109088424c1221a016c08858022a0212810910848442409d0a0e848)), (0x0b473386527a84937568a1a26095148a703688295615142012340, (packedPaletteRows 23 0x5f002ea005480ba205d0826811740438901c4092181504446404b102d6016a80b4a05a442d211690294603a24250a16848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x3a15820394652726887a98a7a4531849a5b4765026136014230, exclude, exclude, exclude, exclude, color 0x3218746ba5b24072678a1a748b845aa8b669856023153013240, exclude, color 0x6745a7943527135099a80644936a06547882aa8211632012730, exclude, color 0x06457256263487a79415980431a58a09649a8a9312132012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41975235a92ab634538b9018678a4b1b863a5ab75602842012340, (packedPaletteRows 17 0xfa004c40351006840340479400444261813090984234122e028ec8076103b020d6006902)) [(0x34589b472983a18347a9802576612a92a9518ab65601547012340, (packedPaletteRows 18 0xf40078203c015d40128117300b8a05c48022217108b8824c240a108ed0056102b02112104890)), (0x91ba243792a9bb864756b0186784a5963278537a5602541012340, (packedPaletteRows 17 0x138209c0846022700495001a200d08022217050b8242b08118106b0085401a48212214890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07a96837391aa9062456614755349746a570587122431021a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a4354937271542560784671ab45b76a3b9a6a102812023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032571876a614495783492a35065479a03654b5a941631202a710, (packedPaletteRows 19 0x5e00a28407408a9405c408a0a0f02486805b20098416c0485805aa02d241091084824240ad1212884)) [(0x0195748563274a625b683659809b77340689a84b2a12312017350, (packedPaletteRows 18 0x2f0407480aa200d01122809120488824422a1817024780a4b200d8090b00b5405a40ad1216884)), (0x0a5572346b28449a58a7598b706b97410689a1683912312012450, (packedPaletteRows 14 0x2f10154806a045ca01e20970c098485c211e0886d0075801a480d2206904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x318643a274908587494976a6a5509637a8b5a7a012312512340, exclude, exclude, exclude, exclude, exclude, color 0x24186360377625357949580a848a57491253897011460218362, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8219a3267a98bb9547b541b767ba2034967854585603621013420, (packedPaletteRows 17 0x11a008c0426008a900f42039801c420220950c0a84854212e0882c2076042301112406884)) [(0x9a384387b4527614a7b522a91796501496785ba55606913013420, (packedPaletteRows 15 0x4e082a8415408aa0244a00e220110438814340099016c2055401248212110902))] [exclude, exclude, color 0x2156934b4398068598b7b678b759786159a1956042312012340, exclude, exclude, exclude, color 0x1379b463b54279249a862796350a594b63a85562016b1013420, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07339a48971b8295455782693b42803769a8565116425023410, color 0x0925396b8736b5b613489785463a80479614565217921014320, exclude, exclude, exclude, exclude, exclude, color 0x297a042b4b8982817639768a7ba7b3694893a56106421013420, exclude, color 0x1a659723747b48971a85a546890b865a37a6b42304321015390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04364189bb587923a97642a560357a8a804598265611532021430, (packedPaletteRows 16 0x4a40550106600f14018843c302e120f050782254092d8816c20b6045ac01d2410910)) [(0x01369b481394924382675456a0785ab5607488a9ab12532021930, (packedPaletteRows 17 0xf808ba800d022e600d280b8905c441e2117104b8814c111d8406c0875803a44112108902))] [exclude, exclude, exclude, exclude, color 0x392a563987b7b527650b1a216a8950784648aba015632821730, exclude, exclude, exclude, exclude, color 0x83741aa792093497284906563597085647527b5611832021830, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a85138a936b960587504a236b9a0568476257b211432021830, color 0x39a564b74392a72675901651b439750648b795a012432621730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a6743613755b406765b07aa419710b54936b5a8912342021370, (packedPaletteRows 18 0xb08058203a404d0812204b05058241b40218810c208604430121601094084904242212090902)) [(0x694a27315384280a6b9744058a5940738a96b1565012381621340, (packedPaletteRows 20 0xbc10360226901742079803c502e240f11078843c408a0905044b6805b10298116b00b4a01a482d2116902)), (0xab3621057895254a69b830695674b38a940254987412341021360, (packedPaletteRows 15 0x56802b0415808ac010d402e901740489400c40a21807084282433021d6016920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4137a0a8a4b0764839b5b79289ba273ba885156912341021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x762a031737b940a6b9a4ab58525239ab7015660412361521340, exclude, color 0x2567036138598b8b395a094b75109b7658a8576412342021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a219871467b0ba245940659ba957786095b295b5613273023140, (packedPaletteRows 19 0x1e402f0111500aa4055082a809130069404450222411110888444409212090504610130221808e902)) [(0x07b9a14364982aba28783967b71a83840a96b6985612412023410, (packedPaletteRows 14 0x3020f4807a021c2115a00ac2056042b0115600892054882a4215208a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x90a8031a349789152727056a8964257098648564132437231a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0958348aa47857162927056ab4426190589b665713243023170, exclude, color 0x8234037b69a91ba6a743029ba79031ba727a556416296023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x473680ab371529584a546107868a653b284607595612731021430, (packedPaletteRows 13 0x9a00bc023d022e809708428245c112a0497014b6404b102d8416c08)) [(0x0153787aab4963a08248bb85799a63772b654a045612561021430, (packedPaletteRows 16 0x9c040d202681113003940444222208d0c0a8485c141e0486c4056102b02258092a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x981653723a4142a8a895a9776495306859744570253210163a0, color 0x80b40687425214597339780539469580672b6a6121361738240, color 0x85aa978739b1281b6905647b78a694b52038626321421015370, exclude, exclude, exclude, exclude, color 0xb728694726b9a30445408a1a947b03a28769385112631032640, color 0x278b04a6357a89b485107867513b98b61075a56312532021430, exclude, color 0x4956721b40879aa74580b549354b3a2085b976512a321031740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x395a772b24a649ba31b6302576b14876351988a65601542012340, (packedPaletteRows 14 0xf40078027a804d2026810914078903c40820a10c8086202b08158110a80)) [(0x243b59a27a98147533916017686854a8629a5a735602641012340, (packedPaletteRows 17 0x17a002c04252022809330079404c44262113102784204140e0496c80b6205b0821810aa80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1985b49465202b6847a8297571a997b1857a863206416015420, color 0x23793286854a6b84950b439916b51b9865a5956408213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x378b75361b6920495629b9507845609b48731867a412342021350 (packedPaletteRows 14 0xf10034807a103d02166003280589044409a0494c80a6204308298094a80) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x217983b8b4a39a476495a6848b736a1089a5756012672021340, exclude, color 0x2387576936891557436a84745680941365165b4012412028370, exclude, exclude, color 0x0a136b8846a29843b829a75b0456501a6892a56311542021340, exclude, exclude, color 0x0615ab6638775458737205945634a810b6ba48b211342021350, exclude, color 0x408b67351258a4a6289a0875461867a03562507311342a21340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217894a39836b186763487b33a62504592ab6a5b5602451012430, (packedPaletteRows 13 0x5a00bc204d202e880342098604c242e0901044780a3b081d810ec04)) [(0x278674693945035a78493169a5386b1a584679a756021a2012430, (packedPaletteRows 20 0x2c405e011e840f408ba0224c00e501710448811c242e1081044b8125c052d9010c40b6105b02058096a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32a51b8491bab75848879785a10794a2b5927651034a3023410, color 0x43256a7931457b8ab2768a983420487a59174b8015231056230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6bb4531484308a852b2567a53b02846597576a8901231621430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b368a54741392706284798a8947515a398763a85612152023140, (packedPaletteRows 15 0x5f00030201804ba805d20268817420ba045d011a600f280a88424140d8116a80)) [(0x3289ab4565317016b46170a9829a50973425bab95615426023410, (packedPaletteRows 15 0x1e800f02078083c015d402e601328078a044421e180d09078244320218810c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba948245325912681b3057487a8b9530987469786401321715320, (packedPaletteRows 14 0x2f4017880bc085e012f00555003a4055102a841540428843308198106c04)) [(0x47280537198b603a8b905648965b2234059673a4b711521624380, (packedPaletteRows 13 0x9a004c043d201e880f4207a0444c016240d0c0a8124b202d8412a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x98526a8342964b19083715731b340758267a5a6102459723410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248a0369355097464b8894729b7161735689075ab611352021340, (packedPaletteRows 10 0xb80058202c01250222120b048a6205308218114c04)) [(0x618503a934709b684b64587aa972327645890ba79b22431012630, (packedPaletteRows 8 0x1e0036008e90034401a102cc00da010c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63b59a73510834971ba10692896a5276847a88b022531612530, exclude, exclude, exclude, exclude, color 0x6aa3b3627b545478456781b2a682315069b8770011327521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5368629751025ab1a90574648ba3379064287b49621931037250, (packedPaletteRows 14 0x2b0209808ac025600a2a00b4204a040c5022241110218605c09118410c08)) [(0x162574a93730a954658056488a7522490863798ab731421021350, (packedPaletteRows 14 0x7100d4806a0454a01e280f120788154242a1096c80b6205b082d8116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x27a7a8495018435b384907b984ba09b5783a565132712012340, exclude, exclude, color 0x24906475687956ba7a83081a951074a695a9565332412012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a1386724586934715898a26047951b0987593a5621546012340, (packedPaletteRows 9 0x9408398014a00e2407104b8425c11060497014)) [(0x0b789452329a8516419736705a4a8792a7089a185632341012340, (packedPaletteRows 11 0x5d402e9017440ba10250226601310288603424220a0d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53b7837aab582980762a4709144561a0b35989410812352421370, (packedPaletteRows 9 0xd8205c011d081a2411108888154302a120d024)) [(0x8b0a34a1135725709728b97648456503984ab698ab12352921370, (packedPaletteRows 7 0x46801b0057480ba201c48061203084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa3024256713874794364589465563a9087b799b012612512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0457243682747958ab568b509a87313a0b46735aab12132012480, (packedPaletteRows 7 0x3604268111280988434241a0a03014)) [(0x8a7625784235609485604975134ab37b06a419b3ba12132012650, (packedPaletteRows 8 0x8c084602230091802aa403510125007044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2578aa5893679445647107a94893a1756889610012132632540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17b42098824395b3a1408b974957aa783509165a5632152012340 (packedPaletteRows 10 0x2f40038087a403d082a808d10288605421120915014) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x3401918a767ba5b4748955b7688a53607b26597021321621340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x594a80353709715748a12768a629427a6435068bb314231026590 (packedPaletteRows 7 0x2e00a68409300888444412a0905024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x54098372391592b68456a1b4a86a8b4059b84a6012612524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b56872364079a83916480a165ab4a04952b69a47425321015980 (packedPaletteRows 9 0x3802ba405d100e840b300389044421a0907024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x63572a4692784580638a706947841397058316a5a912312012540,
    color 0x2a754276835418092a195340966938743658757a9601321814520,
    color 0xa0083795634146209528a29678645945187307588a11342721360,
    color 0x3287249aa38518a67794532596783415069875a76501462012430,
    color 0x40a826898271359166459740971a8643097587350a12432532610,
    color 0x3216a485695a4375867270369a7187196452885943012430215a0,
    color 0x466914835772903237a9576157a688105469a3a9a802402125471,
    color 0x3796a52358189764182846707524a5268439aa936a01231015970,
    color 0x253a48489770893a4360276a637518960a4159725611592012430,
    color 0x9a6734a36581402128a5489a297533652894045978016312156a0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 1042]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 1042] tree1042 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7038694528a45a166b281a9650546b83702a8a5bb021349137240, (packedPaletteRows 13 0xfa007c083e020a5013140989024300e048701418091b080d8206c08)) [(0xa036874548794a62b621179a5035681270893856502134a137240, (packedPaletteRows 15 0x4e102b041742069404c502e240f10898604c122e0483012b6201b08258216c08)), (0x47506a829a7173463a952306198947a560817b286012543132540, (packedPaletteRows 13 0x118087a103d00aa6013280a8885441060917012b6205b082d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x79a042471a380655629985a637848509a6b37a0412231631240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x829907846454630237650351a9a1550674815a94b421823731620, (packedPaletteRows 9 0x1182069403c441e2049048b6204b082d8214c02)) [(0x0a4892b696438075b724138074456715986653895612253731240, (packedPaletteRows 15 0x5700034017820aa804d202a8815420aa0855022a809540289400c242e0483012)), (0x0a4b782919a45107395a237b58689937ab078b595612315032410, (packedPaletteRows 16 0xae005e802a820d408aa0144c02e50091408890444112180d04848221404918408c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa246816947a7935682a331825398a057846978a5b501472021430, (packedPaletteRows 13 0xda002a010cc006210310238483c12020893012b6205b082d8116c02)) [(0x376a5124b364983a58166b258ba970576482745a9a01172082130, (packedPaletteRows 16 0x3d0026100f04078082c013d202a60172804860241412090104468094b10198108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x51749ab29a8034573b13089ab497564798256ba021152872130, exclude, color 0x45398a279507156546819a62933048672967a81102431732450, color 0x312969a87453629a6785267439058746b867454401132028130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9685029b1a503a64567b5912376b3487601ba727912431032450, (packedPaletteRows 16 0x8d0056042b01134409a104d0226809340289402c3016090d0128620430421810cc02)) [(0x72005947b7643109a3395618146576ba57056ab78b12243936210, (packedPaletteRows 12 0x2a8015082e501310898824c4092181709048221c04a18110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x71895a445653209a30924246570478953679889621173036120, color 0x0378947b8a5924a7a204324657a58076931a858121453036120, exclude, color 0x0a43582b493bab898715017ba82987a33519a56721245031240, exclude, exclude, exclude, color 0x12548baa6b40a32b471466837b2741a83982575063730108261, exclude, exclude, color 0x045a49b673654956b2a5025a69370861a9374b6112134032750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa76b934858623a92a5482179831960578461b9656401432021a30, (packedPaletteRows 15 0x3f002b40158027a203d081e810f402b9802ca016180909098120405198416c02)) [(0x63889b1a4ab179ab659423857548a05684727b4a5a01612072630, (packedPaletteRows 20 0x3e0016008e90074403a104d040e810928098885c422e208510248600c122a048101498094308098210c02))] [exclude, color 0x57861426973212736430859b9608574698672a4102413538710, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7469a183b7524b8807459a8356057846b4a62652311320a7130, exclude, exclude, exclude, color 0x895626768493aa72303a87471498a7463a74945102213016280, exclude, exclude, exclude, exclude, exclude, color 0x69879a235149b567402934371906874525b4818301612472630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073a198562986332154820a7b763564708595a865641192024130, (packedPaletteRows 15 0x5e021e900f420ba043d00a2501710848485c121a0489012b6205b080d8214c02)) [(0x072b8a6873946523979831a01765a450762a51965641259021430, (packedPaletteRows 18 0x2b004f4107a0134a00e2811120888444412220470c098481c12120496c40b6105b04098116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x41a722b683759a79163a03964a508647628a508901182572130, exclude, exclude, exclude, exclude, color 0x73a1567b059a43b862960a39ab379ba58217b56441672021430, exclude, exclude, exclude, color 0x02a3785798663919836a0274534805277569456141259024130, exclude, color 0x02787638509a385496357673a22a86709546856141125024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7b23899746830ab7263a546784ba11475a045b5612216014230, (packedPaletteRows 6 0x26900d440b8904c300e1217024)) [(0x0a84139794368307b91637b459758b2278b504585621129024130, (packedPaletteRows 13 0x17820aa8055201a8815420aa0855022a8091280686034141a090d044)), (0x03b71845476265037b696917585a8398967409baa521432021430, (packedPaletteRows 7 0xcc02e50031081881141422048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x52847597451983a983430a286a398774a94656a012271015430, exclude, color 0x05786ba8732483b396453a0a31769407b845667121125025430, exclude, color 0x9a3a08bb4845a583a270493751390758468954b121712972830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba513978692740b981a39a675456784ab06a3845b21123023190, (packedPaletteRows 10 0x1b0057500ba083d012e805128088601c240a088f024)) [(0x8b95109b276395245738a364504670856476a17b7621823a31920, (packedPaletteRows 12 0x8c085d202e88174200a020cc0265003110188454242a0a15014)), (0x85104a0b64524397796835a180b65085647a31769621823731420, (packedPaletteRows 9 0xf8205a102d0092600d28028a024408a1817048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x39a852153787046248a60531a465a9641679879012293683250, exclude, exclude, color 0xb36408986797064544317957ba2758605893606121123523840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31b608417955039a2765a7464973b65a74995a618421432021530, (packedPaletteRows 6 0x2f4003408b9803ca0022201104)) [(0x4b378a4b78a23605a83715395b137056847657189621462021430, (packedPaletteRows 9 0x17480ba2055082e8097402898044422a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x359845604686a75a91292278a3671083b438a01102154234650, color 0x350761244683a4a68975484952a7061876a9325102523137640, color 0x369b27049a0a3b7268a74b1a4538528479546b8101236165230, exclude, exclude, exclude, color 0x26b763aa780197454849b79b8292086a3489158103624123670, color 0x94ab4708568295296b145153860657482619a6a301432821930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36871965503982675104779b3a0586498596bb4421432021530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015675a4437a36b5382940686491785906797863b821213029540, (packedPaletteRows 10 0x2b080f5001a200d008e24090c0a82854122a0885014)) [(0x079815a4695276945b4630a534b6aa4309b83572b921172023160, (packedPaletteRows 10 0x6a00f4807a043d0122804d28018904440960489012)), (0x03482519b458670aa857a6841394598a340746316921237071250, (packedPaletteRows 10 0xe900b410b94014412e181709088244c11260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x384583a647a7605967014a24590978352975656121382021340, color 0x5a8092768918054241973465373689747416897032251416250, exclude, color 0x79608791a435736256a94a43288416905624849012175852170, exclude, color 0x799644375023668380751a3598875946158292b012421617430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b5364a539a9b27658901a54ba73650847789b29a21632721630, (packedPaletteRows 10 0x340079004c04450406810340288884424120915044)) [(0x07631845b9886a95a3493057378a525708aa4b985621124024130, (packedPaletteRows 11 0x560086a00f4807a103d009a5003120b86024240e0913024)), (0x9810043a7a93742765654180b358a506847a81924b21532721930, (packedPaletteRows 11 0x4e081b02158028a105d022e21070c0684834142e090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0267498385b0692478b164a76b3846a980972a8131432021930, exclude, exclude, exclude, exclude, color 0x5984819637ba6752ba086138a7056847ba67179321532021530, exclude, color 0x06485896375b376298340473a894068b75b4656121952024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89a57bba40429329641278563a51748a570674595b31832021430, (packedPaletteRows 14 0x308118208c043600a690034109a044d011e600114068815c302e1203012)) [(0xa984372ab183475b8ab7594065b19075648491b27621512082a30, (packedPaletteRows 15 0x56802b08158029a404d081a81134044a011cc00e2407110388404412e0a17014)), (0xa178395968430295a1206479465a70765486947ab721132086130, (packedPaletteRows 9 0x15a00ac20451016500710858484412260485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x73954a217464078563a4850695861065a938629a1a21312032740,
    reject 32,
    color 0x02395948a963a1786275485a7087a397805924695611234024130,
    color 0x4128537a7469a35867a420685738912562aa98615601437021430,
    color 0x025a49384973a74867a5781062389967045824695611532021430,
    color 0x34a8752a79620345581726a969738056748a68949411132086530,
    color 0x41a6954776a572036820318aa3968058647827969831452021430,
    color 0x4391034896727367a58521a9a6895506847281767a01432521430,
    color 0x986405314402866379a79653581a725498012a787a31526021430,
    color 0x0647834a63a2578379291038a597698406a725a65611452021430,
    color 0x4783a04169a0853739a812693a95376785960a675621452021430,
    color 0x9735048163aa2178739a8056732a635905a18a595641627024130,
    color 0x0679238a436a140764253876595469075845791a8a12213593260,
    color 0x473985476a5a26092389038596317056847589a27a11462021430,
    color 0x035749a89468a6356514908238179a86045625177521432021630,
    color 0x04897a914a3387a7363560896823a2850979274a5611624024130,
    color 0x067351846687243a9789a650a7493930a17452a32412125035160,
    color 0x2668474757340995a11058a2871a6086547a92565a31132028430,
    color 0x743720398a5098a7a3254896355617395817a6476512214014230,
    color 0x7890462aa150431923a7590348956850746356976712213485210,
    color 0x14a340a936765739982738505981a0568477a9518721462021430,
    color 0x7346a08534754926670713582859a9a6054652498a12123013670,
    color 0xa417839596831a627a45207839576286759781465601234024130,
    color 0x19687434727a659a658459607638442a9875283aa501125023160,
    color 0x130a573968073a786192845627a95a469206928a5641138024130,
    color 0x85173639a79206a318028a432879a6a58299a6455641174024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 2180] tree2180 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9251546b9045ba73a9a0b3166b7a9873042b94253a12341071260, (packedPaletteRows 11 0x36022300854206a04450122209108488224409220295012)) [(0x8251046b70b6757395a6b319695b4973a42b04253412341091260, (packedPaletteRows 11 0x46402308118208c084602230085420aa0854242a0a15012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x236b9a6a72b8b59130a89a92785798603b45670015321631520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x329079a6740852a2681843b975b46b68790895265614153013240, (packedPaletteRows 6 0x2b0407802aa105c412e0895024)) [(0x08b4597741430aa86327165869a273a86709178a5623541012340, (packedPaletteRows 6 0x2b0411408b98024420a1205012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x67075a8998316b2785923a031b9a26b7a8546ab103215625730, exclude, color 0x69a5b335107848a3297622784940735874a6bb8012516416520, exclude, color 0x67203b3539695641786454b75a5a7420b4279a9012136417230, color 0x4856ab0853471846730593ab822167b4b2678a5103125426130, color 0x65068a043954a62258a769853a7831503745ba3121234048160, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 47,
    reject 47,
    reject 31,
    reject 31,
    shareSome 0x0951663b8437847575a089371952ab750914958bab21234041230 (packedPaletteRows 11 0x1e021a9011420b8a00c409a180d09028425c120a0489012) [exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0b9534a06758b4163aba89652715b9a0694a556123294041230, color 0x8025b994a75a3583981724a29857348b905647b102361431520, color 0x1526816850b96b80597423b69701635a4a356b9742134034120, reject 47, reject 47, exclude, reject 31, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0382a247a295a953176890561788195736494765654312a014320,
    color 0x2567628a838905894a5073949134a07a941284564a13215017230,
    color 0x7a6937035268a4a9164031655298184795a842591501723423760,
    reject 47,
    reject 47,
    reject 31,
    reject 31,
    color 0x600849a7530691a24a6752274585381497038569a912136734120,
    color 0x219a75318426497875a4838396a608397a2a76593604015215042,
    color 0x4a60825a890167759a2437988753236795a806455312314014620,
    color 0x856924779a436531a8172069486a115a768297355603842012340,
    reject 47,
    reject 47,
    reject 31,
    reject 31,
    color 0x755a9360a852931768405186247403876591796aa924321014320,
    color 0x6372a28819069a6570345aa85930916a52815a865643214014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 2688] tree2688 (by decide +kernel)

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
    color 0x437257683a916907982a70835aa93842968745466a01215415230,
    color 0x097429034681583759a67a0829356684a9075a768621431512430,
    color 0x47039a686351350aa79528749a8276527498a5462801231416530,
    reject 32,
    color 0x387a5911439a6569a7205874786394280a7195469601235428130,
    color 0x8a465793770836216a57904236a890931548a9464a12132025170,
    color 0x23054862757a39a9371378406a4987482a6594659801261514230,
    color 0x38aa842298762a749725135069457686951a77385601543013240,
    color 0x648305153862746a8479759810a45061298349a6a912327071350,
    color 0x92a37487589135066439a237a27684825a9768a95601451012430,
    color 0x9785046a31405798672638746453a378196a04a98912152023150,
    color 0x34513589a76693289789a047a4268764a81525466701239024130,
    color 0x4800374a7740a65916a739456a982265189703569512123623140,
    color 0x2a89584a9164a5735237846059713620817a94659a01214678230,
    color 0x14068349a015377a4995a7246725aa97286308a15623961012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 3074] tree3074 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3076 (α : Type) (reject color : Nat → α)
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
    reject 48,
    color 0x0287469327aa690489a375684a8255a9710915826513346012340,
    reject 32,
    reject 32,
    color 0x40586a337683752a593170497294a95647259618a710261421530,
    color 0x0659731742740858a674936aa684948a610936a88a12123023170,
    color 0x84763583a4559308749a062197a27912714586459510236126430,
    color 0x9a47569267807319832a3a801554642a85969a845810273134270,
    color 0x6283497a349791651a85327a857a3406875975815602461012430,
    color 0x768378a536942901540a49879421625786189a63a610523123540,
    color 0x378a925426a46895a86374958a9712057681753a5601213013240,
    color 0x89a45904757a633258042158786a92361a7a63796910264124350,
    color 0x4796a27389a85684726193a4a854737506815a975602251013240,
    color 0x4058767929264a195270a38584397a63079287a65631145013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 3076] tree3076 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9239584a2736416058a171376a9a453882976576a98650241013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 6148] tree6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x51762864a992648a9374a83501379a28953761354698701240156a0 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 6400] tree6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 578] [1042, 2180, 2688, 3074, 3076, 6148, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 1042])).mp certify1042 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 2180])).mp certify2180 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 2688])).mp certify2688 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 6400])).mp certify6400 ht

/-! Split the outside-star certificate at the next block. -/
