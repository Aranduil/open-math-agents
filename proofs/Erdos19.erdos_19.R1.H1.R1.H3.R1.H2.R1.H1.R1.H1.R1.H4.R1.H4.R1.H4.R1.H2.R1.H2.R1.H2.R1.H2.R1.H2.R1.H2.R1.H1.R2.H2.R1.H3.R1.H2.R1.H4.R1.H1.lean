import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1060_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 9,
    reject 9,
    reject 9,
    shareMany (0x4697613a2859240ab5608564b754a208a573ba975a12331071360, (packedPaletteRows 17 0x9a004c40260106a00d40879105c42260a130489822540c21880ec08b5105a48212084848)) [(0xab0423468877910186707564657989b26a8289ab5612331a12340, (packedPaletteRows 20 0x3c8056202b0415808ba805d0202420710298423c111e084101446804b1015810894044845a411d108a848)), (0x634732964ab4a809758085648591bb039575b6a31812112072340, (packedPaletteRows 21 0x59006c4036081b010d8045a014c881e405710428815421120913030b80a5310118112b0035104a50290914844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4376a294a683a775b8754b8516503896285641b012112052370, color 0x2734698058849ab9086549a156354907a4b2360112612572380, color 0x2a5790935b6393ba065746a74b3769084ba29b4112142072350, exclude, exclude, exclude, color 0x3784645a9058876208564491a76501472673aa2112332071380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x127a903684572459a5464b98589a6b96834861a28603113023170, (packedPaletteRows 16 0x2a04548402280908478283c122e088d03076805b101d8116c02b5104a80890916842)) [(0x182640b5345b976a6797a182934753a64279b4a55a03b12023b10, (packedPaletteRows 17 0x3c001c100e0222a0114088a0134841a404114028211310216008a2085014248212110902))] [reject 9, exclude, exclude, exclude, exclude, color 0x2a96a104950474388b5263b5a65647412598ab6303112825130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 10, exclude, exclude, exclude, exclude, color 0x057a83467a8297463a29057391869560462a865113847021430, color 0x37894296452034ba27ab59387b16675917ab616012413035420, color 0x362a5698540147291a79428785956848763958a101332026310, color 0x139a82644576b98a657519b71427606752b3454032415032610, color 0x3489659a5762704572456b9a84a74921643a98a103213023150, exclude, exclude, exclude, color 0xa29037865445102a7a9869672a056783a749568113423513420, color 0x12a9694537b4743a647099b45aa269823716550031521631240, exclude, exclude, color 0x177635a4b306549805971894159048685b7434a228613023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb854312a8a490437b407563ab656905b828657145613221098230, (packedPaletteRows 16 0xbc805e202f00435009a2045021a109305098244c109d880ec08748122211d090e844)) [(0x6754938629a87a0a670756528942045981395a24b412331015360, (packedPaletteRows 20 0x6c4036021e810340249100c10ada016c40b6045b00a16016a02b4a05a422d2090902a4423a121d088e842)), (0x594a973126b208448a07568259bb6049838756141a12331b87320, (packedPaletteRows 16 0x7c802e2017080b8049a01248802421520278843c412e0280c4046043b00a5404e884))] [reject 9, reject 9, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 10, reject 10, exclude, exclude, exclude, color 0x1a7906842a324bb7272918927648179b4367865030683130421, exclude, exclude, color 0x3254a137a450766955982b4379238b17839429b081421081750, color 0x025393764a76a858a01a462597a805581793661129321054320, color 0x41227384569778a867a9a612a06485384a96265013913023410, exclude, exclude, exclude, color 0x765420598073a6808654a159984167238791436113223974250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    reject 9,
    shareMany (0x6981983477b321423b2b56546a9056478a158964b703152028130, (packedPaletteRows 15 0x36801b1015802aa0124882a405110808821c122a084501286044a880d2114884)) [(0x2a9531704769534895b896317a60564876a278418403112627530, (packedPaletteRows 22 0xb0415440b9082c80ae221304898224c10920617014b8095b40258112c02b5801a88294056920b4845a412d204a884))] [exclude, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x83694a206958467b9071541789057625917687b134223531240, color 0x0872146a7aa903258495a985725694809347665132163034120, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, exclude, color 0x3651a74b5819638749a124530467a3873a4b1a8202168032650, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, exclude, exclude, exclude, reject 9],
    shareMany (0x23819036b967594a35a0514b85ba3b7a6741a2b95617224041230, (packedPaletteRows 13 0xf20208a0444202208d04868214340218816c0846015ac0254406910)) [(0x087693a2754b65b5a124507971b8aab96934261b1621334042350, (packedPaletteRows 16 0x8e00061022881140269104c40aa0294d0076014ac0214410a1085015244212114902))] [exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, exclude, exclude, reject 9, reject 9, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x14285954608a727a803469463570983a8912556a39112023140, reject 9, reject 9, exclude, color 0x439320a8a07498a5385a4951b3b780728a15956117224041230, exclude, color 0x26b8a5570a9375803b75a95748a0b8841a26946112442032150, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareMany (0x08397345b41826a2692948536a57975a90b498765617132024130, (packedPaletteRows 10 0x2f10018106a0454880e211503028095b100d810ea20)) [(0x085923b6b71870a389295a676b35a7a862042b585614134024130, (packedPaletteRows 8 0x6a04548826404711078825c210a0604a20))] [color 0x062898b7438b42793a025b5369195a0645a6956311452021430, exclude, reject 9, reject 9, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 9, reject 9, exclude, color 0x0187764a44972829ba80723b986b07a99483656312361031420, exclude, color 0x07299a718369b7823a0b5658278476093b59756414123034120, reject 9, reject 9, reject 9, reject 9, exclude, exclude, exclude, reject 9, reject 9, exclude, exclude, reject 9],
    shareSome 0x2a35984a45b685978101b7941a9b376a838b724a6402512032510 (packedPaletteRows 13 0x178401a041c80a62411108484204141e088701266205b00ad4212a02) [exclude, exclude, color 0x2688b274503717996b4a8173693687a9b684354101a24036210, exclude, reject 9, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x31a794a544567a75983966b523260792786a486012314032150, exclude, reject 9, exclude, color 0x156348b690b7334a9874b724a9ab69873912a9a201281021340, color 0x3696a795407a4268142652a189968a785a31945103423013720, color 0x47b358617909578508763b934807393281954a8611225034260, reject 9, exclude, reject 9, reject 9, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x513b82436a0487874b76a09146530a764a2768359b12512052310, (packedPaletteRows 11 0x2e802a804f210b9011c212a085103096013a88214212a02)) [(0x35716ab495682079b52057b84650b6894b2983468411332021350, (packedPaletteRows 16 0xaa8025022a600f220190154502a2415110a88254408a060ec4076013288294214a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a8724a9863196854098a465650a97a28351670012342162340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x180974a3b40576a86550896a98373089426381473926112472150 (packedPaletteRows 15 0x5e200a8053300a9102c8426404912048845c212a060ac40b6045b009d4416a02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x256a34b78401a676519b9a570564879174a6287303221915430, exclude, exclude, exclude, exclude, exclude, color 0x289a4b7643b50a75908ab58680a57673ab24556112412032410, color 0x173409875834a979601835495064782687514a9623221015730, color 0x196589a08638645372153a14a4987572834564b204312069810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 9,
    reject 9,
    shareMany (0x678529364b07a813473074168a15bb50a6996a38a415223015270, (packedPaletteRows 11 0x16401b100d8087a044d00ae208510248424c10ae0292d00)) [(0x3725a48665085719422b7016871ba405769b63989613b23013520, (packedPaletteRows 15 0x56402aa00f402a9802c882a2415110a8825440921089044b821240511a004c08))] [exclude, color 0xab523567b40974a057482896151085963876968211332091340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa93398a65206472864013184750654784a2878751213201a630, exclude, exclude, exclude, exclude, color 0x094385a16318a39629075a76497564089a78454213152026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35690274a710897986654385413b489a02836a794a12152032750, (packedPaletteRows 12 0x3c023c882e209708468285c1106084d014b6803310198116c02)) [(0x94b72368b4072468baa782127568a0795358ab165613153013420, (packedPaletteRows 16 0x9e004e402710018409c104e02270049402298034881e405108408285b102d810ac02))] [reject 9, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x056a6274b52a80798463953841613a9b0493251a9b11235084260, (packedPaletteRows 9 0xb440890834481e061101488093b40298812c02)) [(0x3a80b02945160495894a3754b177286a02a387956711423538210, (packedPaletteRows 12 0xbc8055022e6017140b8905c442e209710278422c12198810c08))] [reject 9, exclude, reject 9, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 10, exclude, reject 10, color 0x2a50745689aab0769548345779410a967421334112632062150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x63aa05b47089457627846382b73138750587b24a9b11224031560 (packedPaletteRows 10 0x1b800d8806c041d00aa440b202b8425310258112c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 10, reject 10, color 0x0957a468993878190752468537590a18573a465a22431041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x5449752a6a87012859928036a386530856467345061172134a720,
    color 0x739752a4453640698714689a8196796832a83157a802512032540,
    color 0x578402379630416a38489675645a597802385a9179121a2052340,
    color 0xa58741939a6075549a67837962336059418256490321821481570,
    reject 9,
    reject 9,
    color 0x600a359147802968947215527698375607843a56a613124543820,
    color 0x731a4554862329689182a3625944578903789615a806173015720,
    color 0x8a109373a9544576614703347a108247557418699622186052830,
    reject 9]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 1168] treecertify1060_1168 (by decide +kernel)

private def treecertify1060_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09a89136a713b47624b2678905b8974568b48b965612321041320, (packedPaletteRows 12 0xc800601224415090a8421c1095900ac4035804a8815208a848)) [(0x0759234a6891789a9562465a07ba68305a943b755612134014320, (packedPaletteRows 20 0xbc043520264047120888214241a10850501824140c220296c80b62012882d2816920b4825a211d090e844)), (0x015b93474388679728b264075957a9a5608a45836812321014320, (packedPaletteRows 17 0x17a001a2055008e6017210a901544092109104856405b1019281692044825221190916844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a9449a37987b637274308651ba58a9a287956013126014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a498a3b9810b962755b6788750574897958356412321014320, exclude, color 0x2144807793a9b3a5a834507978058479879255631a221014230, exclude, exclude, exclude, exclude, exclude, color 0x0a842733b913ba9268b0867a9278460a67ab856416371014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b23804a43575468a2528736ab698a87997a61255607115023140, (packedPaletteRows 18 0x2f8017480ba204d008e4041140988124242a1093012364022c021405694044905a40ad0916842)) [(0x13772046436b9579b5a8a93561a52257a6a83b47560141b023410, (packedPaletteRows 18 0x2e880f2208908045026241111088484414220612c40860122c0094404a0284a04248210912842)), (0x123970a44253b68b9677832651687a579857b6495601412032410, (packedPaletteRows 20 0x4c401500a6601120208a05c482a108704838221c10ae0616c40360122c015405494094905240ad0908842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b9378624565744ab77490635a3b7991325ab56122615032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1259063437a8948a277a6219752957748a56965301416023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06325784b6787594653b709a9a419a8055298364a411213023870, (packedPaletteRows 17 0x178808a2035040a420f12038485c210d9016b00b5015a502d209690264423a122d0884842)) [(0x35975270846a0184659b84356a9089b761283647b613221413250, (packedPaletteRows 23 0x1e0116901544079104c842a2813090a82834122a0895042080a4c04a59000c4096015ac02d4056940b48122212d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06325875688240465754a399a5149a70978a2a7311213043850, color 0x5146b32a929a044562a076536774697294813b0015331712450, color 0x784561765b209b94a68433a643987519234a7ab025112025160, exclude, exclude, color 0x09652a083a1b5646558749079aa49b7321b96b7313221413250, exclude, exclude, color 0x294597b5b60a4653876955a883b670a76329460013224143250, color 0x862003954972464656047399a51987a557482a7311213523860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398ab20457b0767a658963715bb64149680658344511225083270, (packedPaletteRows 20 0x3e0016400f10078083c024d20268813402a9803c882a421520228815c12220616b0095085248251208884)) [(0x31678a255a408684676074195a97445037825a43b913221083260, (packedPaletteRows 17 0x7a001a403c80aa281510468484c12199016c10b5805a882d4216920b4885a412d1214884)), (0x43a5910468908672859367845a8742b9570a4632b612123073180, (packedPaletteRows 17 0xba004c1026010e9003300590154409a109305098184c04a99012a2054905a410d120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x59367394a84764a8286a103577b428142857914011523053260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x047738465956748198a5306a64320487859a49a213125013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26754b697948929b6403875641456178b3152879a801213035260, (packedPaletteRows 19 0x16200e8057300b8a004442e2051048382153200d8214c02a5805288294208a02a4905244292054890)) [(0x184327a568b4a9a9b40394ba6525bb6329b76158560311a023140, (packedPaletteRows 17 0xf9006a4045101e600720278a03c4802220f104282423201d8044a2075081280a9204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x268943077a974a7381a65424568619163a92859031552021370, color 0x3894b079257b5947b613a4708a59a92a7163b56181663031240, color 0x3a268067459642b1879a5848937962b5892734a101324035610, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1673086ab83a585b3a549714269b3879b8a2656201215024310, color 0x9a13b2846576a45087b3a4937186752ab67816510422a013240, exclude, exclude, color 0x285a09434782b97b1b9857a715a56343b879265103412023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x290a7384697460b46513a09b8758ab4757581a960612123513420, (packedPaletteRows 15 0x16080b0209440a9101c409a108904236085b009d6016a0284905a410d1212884)) [(0x28475174439076586990618a546a60783395a247ba13229053210, (packedPaletteRows 22 0x22901140279101c8086241510448424c142a0896c80b6085b00ad6010a20b5085a809d2416910b4825a40ad120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x28376904455466a3796a502308a6374579183b7112125039820, exclude, exclude, color 0x17395b44790a7a97802a8b552a0b8984b2a9768321413023410, exclude, color 0xa97b509892a6328148623094067485583a19771325113065a20, exclude, color 0x4a37924294085682a0285a987a0896156834756317165013420, exclude, color 0x293a0b7508754624623895a87b386035b794169116124043720, exclude, color 0x2a9318764108685490a4951ba90b73375824b4b713225053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a782630b652495b9413589a79a05748638945629a01213623410, (packedPaletteRows 12 0xaa405500a2440d120b8485c210a090303076403b00ad4416920)) [(0x179340a56b5467927682913aa75b397a625a64975603412023410, (packedPaletteRows 23 0xf000704038088a0844840e4051110088244242e088504288184405220250c80860142c0214410a0284904241212050884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1826865479354759b94275153804926aa6473a9201317032650, exclude, exclude, exclude, color 0x8739561396a42752804791a45074866458973b7012123483520, exclude, exclude, exclude, color 0x3825968997a24757432a6ba8a7034941a976856103126043120, exclude, exclude, color 0x291068a9650b495a052834ba05748683a69b45a311223836910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1934509864a8673764807b2a4974bba562a891355625113032140, (packedPaletteRows 18 0x2690134402a011480822801104884854120e061101436085300954416a10a5014a502d2416902)) [(0x158b7906466a047ba526b0a5388973784a4321b70522115432160, (packedPaletteRows 13 0xb4405a014cc026281312098884c4126204d048a6201b008d4416920)), (0x8359b17446048a7a8b234a057969bb896a1b29385622113032140, (packedPaletteRows 13 0x18408c0455009e440d04808225c0515880ac0275805a8401220e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b372687530648a49940b879870756128659365511223031240, exclude, exclude, exclude, color 0x25649a0461896375163857983ab204a92853170014a27134260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034732b8461857ba1997ba08569870563a2894356511224034210, (packedPaletteRows 13 0x13410aa013c881e4051084a8214c050d4412a02b4a04a482d2096902)) [(0x25489601460a3ba865b738927369ba580358a9141612124034520, (packedPaletteRows 19 0x3e02168817410b90834441a208d10298423c122a0617012a6203ac01d440aa0274a03a481d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x058a257461340a719375a68689b9857079b849b211324035210, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x906634045807a78749632ba4289610328a79bab112327136840, color 0x61779284658a86535a6745a320754883241a9b4014321031260, exclude, exclude, exclude, color 0x2707b461359943a6ba745a5b8915a036ab2795a014226136240, exclude, exclude, exclude, color 0x0578129547696b836402749883750ba716598ba213431041520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b963077858076a75416a95b324ab5b86a036a589512321031720, (packedPaletteRows 13 0x98088a200d042e804d220a8900c241e108904846402310118208a10)) [(0x543b908a789476365410a752387a5827906264a96812113032450, (packedPaletteRows 17 0xbc00bd002e20129013440b9805c882e420520298a05421260911044b6405b102d820ca20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x26a34749bb79675a413485a0296ab74987936a8012321031720, color 0x415537a7838752b642a416796b8a64057684369012321031820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1733428426b85a8ba7078b6543a57976a6ab75325604112032140, (packedPaletteRows 15 0xe009a4057140984204142e0913044980a1320258812c1096012288254212a02)) [(0x17a652a42609578345b498653797aa782382716a5608113032140, (packedPaletteRows 20 0xbc0825202e8207402298034882e4217110b8485421020a17030b80a5c04a99016c4046085b00ad440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x234658875a8b9640167243b93543757b23549591078120b2810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19367b5b8a5a24604b2a96728b8673936712565403115023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2475618a838a23394696724ab3905467371a39656405112075180, (packedPaletteRows 19 0x16082f01058024a40451026820940299084c242a109105088240411260290c80b6205b00a54416a02)) [(0x713298b427a460657902863ab899025873a84679561a413032410, (packedPaletteRows 12 0x7c0434880a405112098425c122a0896c80b6205b00954414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x18265894b39594a3a7852a6b0a164978139a44b205312038150, exclude, exclude, exclude, color 0x183725a39b798ba79a601ab504b9a36a2394856421512032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b542378792970a8584ba2199487ab540638a5b71612331045320, (packedPaletteRows 11 0x5f002e900d40249102c8412404d102884234109a0256a10)) [(0x62a57487359083a405369b78b843108b414935628927612065170, (packedPaletteRows 14 0x1b01054802a200d00aa440310298244c112a0614c80a6205304118056a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x754b851583643301a645b89b6a8397a274b1896013221078250, exclude, exclude, exclude, color 0x136778b248593490b65786538a76035376192ab024112536140, exclude, color 0x23654839b049aa407b269863b7048378239ba9a117612067410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x154827b96823ba68036754a245667a54b39751b8a802113037120, (packedPaletteRows 11 0x5e0826900b44068824c24261081014b6402300a94412a02)) [(0x16857a835a75934749365b82ba3063847247316a8b0411202a150, (packedPaletteRows 14 0xb004d4802a0154c0164413120a88224241e0905042080a4b04218052a10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa69637b35482b460245891a5199456ab8a45385102123013620, color 0x6b4785513a628432047397a905748643561b839102123867520, exclude, exclude, exclude, color 0x825668437749a41473892b133579802783965a9105612025610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03858474751a6b764593a60b82a542b6a54b49756212123013780, (packedPaletteRows 16 0xc204e040300874809a081d00a2601321088904c24060a0304898184c051d9012c40)) [(0x3a952476a70648854617860539b897091544357a9b11223031260, (packedPaletteRows 9 0x59003c1035202a881122028815c1225900cc40))] [color 0x08574665743952941a7092618697820436978b6122513038510, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9688371b37a64072452549181a905847641a69835402123963720, (packedPaletteRows 13 0x178809c104e012e900f220a8a05c242e1095050a8221b202d8816c02)) [(0x128b40934962a8796a076a958a7a73608953874b5631412023410, (packedPaletteRows 11 0xe081a88054102a0124c01e440d048682143202d880ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27b5057b9480364913564ab7a646487a03a642799711223035210, (packedPaletteRows 11 0x461022880b20218483421060a1104888214320218210c02)) [(0xa6b927b7428076b919470638435084b25325489b5651316034210, (packedPaletteRows 18 0x2b8015900ac405610070215808ac025600a2880d40229801c808a240f08488240c0c2d8812c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0936a7ab194b4275278a3906b8a84067b3b796845612123043120, (packedPaletteRows 10 0x12441512088825440a2108304236402b1015820ac02)) [(0x263a078510895b989648a35245684597039a564bba12123043120, (packedPaletteRows 9 0xf8806a404d042a440710278480c109d820ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x65753744370a43bb06921a792b08451394a652a113226069470, exclude, color 0x2697a810257b81486039a3a10936a783a296565415254043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0679b5842737b09846a49325678a5139680257a85614512032140 (packedPaletteRows 14 0x2f2007440aa085cc02a4217120a8880c412e205509038241c10aa0615014) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x9a8523587607b5a0a571b36365107a496b892b3214312092850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b56047a59908b7a4168a4594971b984021438673725612062150 (packedPaletteRows 8 0x8c1046022a901740259101440aa1093042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x1348a55970698747a0351a7906947823687a965423512023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b571084a96a784305367b9291789650a2ba3981a425112025870 (packedPaletteRows 9 0x78803c041e0112900b202484824211a090d042) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b360494904a695b2374856a8ab571680a56823b7825312032140 (packedPaletteRows 10 0x704038029a205500aa404d12098284c12160893042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7443a818a9073962a52685041935a90758a674535912126064720,
    color 0x9443619873057479283068742aa8909851a253695625116023140,
    color 0x49573069517368a297067198455685a02845319a2a12324041370,
    share 0x32a3596b8545907b436729388ab97a68464a9175260711504a130 (packedPaletteRows 0 0x0),
    color 0x805862049504196535978a64a759348a026a37817a13221413250,
    color 0xa32592668943814a1a89475379a567480345a8964701213056210,
    color 0x87a87516609a32682657043a9480a654953a94784912123035120,
    color 0x39426a569874147821a0376576a87590453497286a01213823910,
    color 0x32813637075aa85975a904622989065281a82593564411a023140,
    color 0x945a843808a429673097152aa76760a9882739566513412023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1288 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 1288] treecertify1060_1288 (by decide +kernel)

private def treecertify1060_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3247860989a1a7292a8a4207476b5057489b85465615331014320, (packedPaletteRows 19 0x1e40068805408ba0134c01e404d120688244242e085501496405b10094414940b4842a21290914844)) [(0x3158ab297b80974a4369b6a7476836079842465b58132210a1230, (packedPaletteRows 21 0x78806c020d20224411210890104502e2417108b88204141a089303056402b10158108a20649002412d1092848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01429387729ba98547986b781465810b8b47356312359041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x410a29305b887b7a8584769564b7845a34ba909212331514320, exclude, color 0x24875071368056b9a5a95b6941a7ab4067b2a56113226041230, exclude, color 0x3547b64ba8892027ab085a445783a054b665468123112025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253b73104a8057684979538b19b8364797698541a802112492730, (packedPaletteRows 19 0x5e800b10058025a400510168107300b9011c4812120d084a6405b0219804ca02b4a05a40950916842)) [(0x172b8073436245aa9458659b9a36b3b7665b91835604115023140, (packedPaletteRows 22 0x2f400f4407a043d00aa4401140988444240a0a0504828221410a20604c0826013ac021440e94074903a421d2048848)), (0x18798a5642504977a413a685b9623297663178595604315032140, (packedPaletteRows 23 0x5e0222901140899101c84022815108a8825440ae090f03026405b101d8116c02b58042880d4056940b4905a40910916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a3082731a994b6465b9673b68179130a82479a35010224143260, (packedPaletteRows 19 0x5502228057210b8483c21260911042b80a440495900ac4056042b0095404e90854422a1215088a842)) [(0x79508123a9b5b47465873a237a83a8509b4359126010224143570, (packedPaletteRows 23 0x3e202a90134409a045c80862103104b881442422024cc8066203302198050a0264a0324219208c9026442321219088c842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37652a58089746564758451619864ab24761897013223143250, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0653492a78ab40465a74887b4637b02a8b67556113225013240, exclude, color 0x239650374860a474687a678914937097531848a512812052360, exclude, exclude, exclude, exclude, exclude, color 0x418569797a6590408277361430a5848a43526a2213712063510, color 0x375a2b9b6976465207554a7b6014989a1762419013213423650, exclude, exclude, color 0x498a1065370765b8962b6179724b8039258a765213513023410, color 0x35674a841a7646529589582489a10472a419660013223193a50, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32947109b64085786452876a6a524846570a65749513123083120, (packedPaletteRows 17 0x7880ba405500866015202a8815c242e108b03096404b022d6016a20b5085a48292116904)) [(0x3b4962a317a07648b96b845a85374504389754b3a911221053260, (packedPaletteRows 19 0x16402e90174408a043c8082281110828813424020a0d030780952c0194410920a48402411d120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x8251034856b759251439867ab62476a57369aba010823473120, color 0x3958914aab870ba720724598b97052684258b52213134074130, exclude, exclude, exclude, exclude, color 0x93248717450768b95137956568b4068464538a5210123683270, exclude, color 0x59339251a6086b860b75986734a80b732b798b7711221083260, exclude, exclude, color 0x794632469b0854b7638798567420856452896a8110123513270, color 0x41a6231b930852637986a9b684804a7bab89468710923473120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x264560377a8a94b54117895391586893448a35763902712062a10, (packedPaletteRows 17 0x5880bc101600ae4415140b8905c0c119002c08b6015ac0194416a10b5011a422d2056890)) [(0x43572b34a9428a61a70837949a7848132172896a5606916023140, (packedPaletteRows 21 0x17900aa401d02068057300b8a05c482e2117104b88144210a090ac8056042b00894416a10b5011a420d2050890)), (0x43778014a3824a69a5b237548a59798ba15a23685606216023140, (packedPaletteRows 23 0x26202f02098083a040d009e600f220b9083c80a6109705028245c0c260297012b6043b00ad6010a2055010a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x39805a27458744a9b649379451516721689b5b7100223135240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b780a15695a1b94928b792a488b1a24698a565103235024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a496b574950765b4a10a3577b462078427613498a12123013650, (packedPaletteRows 21 0x7c00aa4055102a811540299802c882e2817104b8813421219010c0255803288214210a0284904240a11212884)) [(0x2531a4099b4076a765367859b98647580896534b7512123013420, (packedPaletteRows 19 0x160823004b4088a0124c006420320248905c420e120d084a8181b20296010a20a5085280991216884))] [exclude, exclude, exclude, color 0x8130579ba79686974268345456a907348257950120213423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x052693471597676898164465871405a3158479a210332425360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379b44208721855b79a95491a84056478284179b6a03132512730, (packedPaletteRows 15 0x1e080f0117300a90854242a06150142809332019810cc0265103280ad240c904)) [(0xba55604713b4833946284a9a386689a5381632957201221051b40, (packedPaletteRows 20 0xbd005e402f0417804bc012510268115402591004411a1089048680a3b2015810ec0275804a8811210e884))] [exclude, color 0x07b932ab89860a92836ab6a29b14b69048ba956124318034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0918a47487580a26971982635737a160943a565132529031420, exclude, color 0x601b950589a34325787a1456938b547a4638947102612869310, color 0x381675b5a77b9452186964810879644968257b2103223043510, color 0x32669171784958b45a68b7a55064877451968b8023132027130, color 0x39a50465246257642278587594418a76973a4a8101332071350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2839409a69786b3754401b58a5b84b5961a572395617223031240, (packedPaletteRows 18 0x2290154081a014c88022801104188124241e090f04438185b02298056a20b5015a50252412908)) [(0x2a375196894a50b74a30b69564b580b68986123a5614223031240, (packedPaletteRows 16 0xbc1045202a810f30079083c80862107030b6044300a56016a1055013a48252110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67193ab4651a569b375628756a05742b1579a90210332a2b160, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x947803769058446324a157a529587928359a7a6110223153840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x90752813a60678982074aa4758067543897565a113423643120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87357a244504a16a89369495478108657268953ab910223137240, (packedPaletteRows 21 0xf4809a043d00aa600b220590834482a211510438185b102d810cc02b58052881d4056940b4905a422d208c902)) [(0x283695ba4604a1ba893b959546810857676b5238a810223136240, (packedPaletteRows 17 0xf8028a404d021e804f20258a03c408e060f01256043ac01d4412a0244a03a481d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x375a79b4665a58660898241390851b1853a972b012327137560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x469278ab5192403a46105a8773a560876a2a79565613531021430, (packedPaletteRows 19 0x2620130097480898014880a4053140889044422e121708498283c12260892c8026204b022d4416a10)) [(0x0198a4694b27403847657189b37597285a0a59625613631021430, (packedPaletteRows 13 0x178082a205500a24057108488234241e1085048a8095b2029440aa10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x28980b6543426ba34085693a5847810aa69b2561135a2021430, exclude, exclude, exclude, color 0x259a0414a4837b956306b58756ab86076b79a56812421031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182562837b63459a430478954839bb5a3ab936827501612042610, (packedPaletteRows 13 0x38201c045500a6440b202a88104142e029501226404b00a94416a02)) [(0x1b3789642604583a452795a8698b3a76385231765604115032140, (packedPaletteRows 17 0x17c00ba405d102e804f3007910148426281312098815421020a05014960452882d4216a02)), (0x1799a48b260587a86b84096757b93649a26a71453b021124a2180, (packedPaletteRows 15 0x3d2002880b40899104c8092240910888485c210d900ac4036011a880d4206a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387560824975349a47407396b6868350a1243568a912112062570, (packedPaletteRows 14 0xf0411480ba042c8826240f048480a0c049d900ac40b60152882d4216a02)) [(0x384790b2a7a8b945a6105679ba36745089256a435612312032410, (packedPaletteRows 12 0x3d004520228111402798024881e405505068220c0c119016c40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x73b65824aa4834719736aa6b50473b427369596012912052410, exclude, color 0x530a962747480b97aba9146513b9a7627b315a6012532152340, exclude, exclude, exclude, exclude, color 0x546037297ba7ab4a74b6946513b670823569196012532152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x193560889220b364457b987a5643845a0b743582a421712075310, (packedPaletteRows 16 0x1c045e00a290134089a015c80ae204909038423c121a0606c80b620530219420ca02)) [(0x29408b783ba07546173645795ab3591686b352195a10224143270, (packedPaletteRows 13 0xd8028a404d101a805730038823440aa0a15044a8213302118050a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x18456863b9a74207945a874b97b48a4593a78ba021321071320, exclude, color 0x350a25956198a467865a649578014982a967164013223173250, color 0x35409765a0768764925897411264984a86351b8210335124370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3955648683b82b490179461ab3689a453a2431957402112053860 (packedPaletteRows 16 0x6a404d022a804b220a90124422e0a17044a82104052a024ec8056043b00ad440ea10) [color 0x4895376249ab6480b6719a879b176b842b47875102332012390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x13924b2b69b579a4536b6792057468a3461796a702113034120, exclude, color 0x2b951683084ba0795a39a5b8508476a34159868412123a35120, exclude, exclude, color 0x4b832969797b331785a789b6057486b26487956104221014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3655807ba908357643a2639524b9a1ba8609a24b4911223061850 (packedPaletteRows 12 0x7c1035021a8051300a908444822204308478182b201d8808c08) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x4285767560613a2105379a3b85620a98b7a868b314524014230, exclude, exclude, exclude, color 0x6a5406ab52825438374013867404965a745a6b7112732016530, color 0x765046ba5436a42207893927ab185a044a976b9311b23071520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b769054538457a92606a72a836328a05786a4b95631419023410, (packedPaletteRows 12 0xbe000e080701174802a043c80a62815120882814121d900ec08)) [(0x914b839529058678a1a673417a367039826385493a02512672510, (packedPaletteRows 15 0x4e08270101440b9803c882e4049108a84854142a029501246405b102d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x08541a3a79340a975b1762769b76b4a94962a65123261021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9745057b6a30182418694342916a7689063849578b12523037520, (packedPaletteRows 13 0x158047a401d101e810d402a8820c242e1095044180a0c04919006c02)) [(0x483520735b7a2b13076849b17856ba205a8549639621413048270, (packedPaletteRows 11 0x26022a804b300a90134410a204d084a8094b200d8812c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x234658ba7194479ba95608b8715058467965b3811a02123873420, (packedPaletteRows 17 0x7c002c1016020e901740849105484162413102a8285c121e0855030a80a5404ad9008c02)) [(0x8ba416189b3a238636950a729b8058467597a418a702123635120, (packedPaletteRows 14 0x2e900b4024910248416405314078842c409e091304438095320118808c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x162a8a279726843852994526507486698415708350113934120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2539684a5b70431b89936714b7a580674584b29a8410221716230, (packedPaletteRows 9 0x15880391034421a2053090a8425c121e0853014)) [(0x742b1a9657a086b86353712932a890654789875a8910231521630, (packedPaletteRows 9 0xf8207c04352012880740829015c482a088b030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x12730464278069a9b73a9576ba398b65067345b25651412032410 (packedPaletteRows 10 0x70411440a9104450261091050882444108e0607014) [reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x7b6ab540a364371123549875304678658a2b758210512432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b56a4868305394b4079329b43a8304b625a39487a21512028510 (packedPaletteRows 9 0x38201c043520268117402a98054482a2093048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x51a786b430647b6521357894b150876946375289ba20312432610 (packedPaletteRows 9 0x138085c024d02226015220a9085480a22107048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2308865745907aa53762498137924591a37674534a10426136520,
    color 0x1a346974267598816a238507978541769a8752365604312032140,
    color 0x5775638498902a26958245676450416793a46981a810332124350,
    color 0x9a651374275680a94683417148a849a3628634953702512052910,
    color 0x7a80273496054a64324895a4916639a71563781a9810225153740,
    color 0x5680a147383634a8473592984370574861a265486920112725130,
    color 0x8a74a265384595a46354914968a501678267891a0710223136240,
    color 0x3465823882a7174356790271954496a38a8732549a01512046310,
    color 0x9036a29664707845538a19a738905748642a69578a12132512430,
    color 0x6506897373893147a072451943a54a60348732698a21912042610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1296 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 1296] treecertify1060_1296 (by decide +kernel)

private def treecertify1060_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2136709643478ab9ab37b9a536ab476b5a449a275601221014230, (packedPaletteRows 17 0x3440690144500222170848828441222084f030780a4340219006c0885802a88212410908)) [(0x41375027837b895a96368b4937984b7b9852546b5601221014230, (packedPaletteRows 19 0x26202b04034406a0854881e4055120088834241a0a11042a818340529a014c80360452c0154414908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4963573469b72a2385857034b5a763b946465a8102112026130, color 0x4187a3b93958a7a21603b4867974a1ba6248956201926014230, color 0x3147a28629a869a7b3034b6a98b59ab86925b56401231014230, exclude, exclude, exclude, exclude, color 0x937204287868a72b7683a691349bab276b9a256401136014230, exclude, color 0x418a276957a8a3960469a37859a694752675956301221014230, color 0xa42907536833968b794751a83736829ab6645b6102214024930, color 0x296307393ab78595baa7548368ba867945a2956101224014230, exclude, exclude, color 0x2948065b517aa79498576437a486598a8672964301221015230, color 0x241ab769276287290a9478ba3b6198a6476a956301134014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0372573161a88505638b4895a746598a63069ab7a921291021350, (packedPaletteRows 19 0x1d202e8207402798014840a404910878825c242e0a0d042b8185c051d9008b0045102248112088884)) [(0x31774903a2585468a540582b76465b9840aa9b78682123101b350, (packedPaletteRows 15 0x1e080f0083440aa014cc01e441314098904c44262117104a8215b401d900c884)), (0xa105637486580598b9a27b0965465796b8ab97249821331217350, (packedPaletteRows 17 0x15c00ad001e402b1003440ba011c408a120f08408225c108a0605014468022882d2408884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2433865932910179279b4653857a3b9606427b5641571014230, (packedPaletteRows 18 0x2b8015480aa20550422811540269015c41220905044780a43402d8110b00a5104250212414908)) [(0x473a827495910b586233850b67b95670b89967826521134014230, (packedPaletteRows 17 0x15a00bc0415401e9015300a91054842a404304898215340298806c0865105250292414908)), (0x473a927485b102a9a2538504b7b85370b8a8a7656521134014230, (packedPaletteRows 10 0x2f010f480989014408609070306620330225600ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4731820a354a958927b94a5a75b109b79856265321174014230, color 0x39845147240236b93a670547ab84a5788a63957261281091340, exclude, exclude, color 0x087358596a293792b47246b056454069ab83454131112028370, color 0x4908a349baa652284a358466581956073628b19021113b53240, exclude, color 0x084138675a9376b3a784305375a1b08642a5765221164014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8733988a61934b64704659739756a548a479266401221015230, (packedPaletteRows 14 0x2f04155001a205500ae441712038844424161081050b8185b202d880ac08)) [(0x43269781a7108459582b7a386483a9715a9257a95601634041230, (packedPaletteRows 16 0xac405d041a601721029013c482e221709008281410ae06170142640131029810aa20)), (0x4136b7829a2029a394bba93687a5b6485b4245965601631041230, (packedPaletteRows 13 0x35001a403cc01e280f10878815c2422108105076403b100d8110a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073892a36b4a569517364b59aa7193904975b56141226014230, color 0x43895842a967267219097a48335727966785a56101a34014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x298a7639b46530a715374a596397071b4572a56141226014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71009358a489846264767a45084655a0679895a2b521331291340, (packedPaletteRows 11 0x3e801f10035001a4034840e205304828185b202d880ca20)) [(0x61735948a3808367a9b2570496465b0354889b575b21221071360, (packedPaletteRows 12 0x6d00362006a00348039101c80a62095090a8425c112e0288a20)), (0xa97043152951046869470b9485465580672b27896521331872340, (packedPaletteRows 14 0x2b8015a00ac4056102b04158049a045d008e205704278185b202d880ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57a69b4a3793202437349654b9065478a51649b112152026730, exclude, exclude, exclude, exclude, color 0x3185b7979b250a842b248ba654408a95a983797021331a51320, color 0x3a495b7782061494592047646520369ab769a67121531052340, color 0x3866a70941905786725968a456058a7429735a8121331452360, exclude, exclude, exclude, color 0x0934a758385b27b842809a5b1989530bab9345612142a041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0564714ab392536a3726049864a78985703875343921112087560, (packedPaletteRows 14 0x2f100b4808a01248822404310898825c242e1085042a81833202d8814c08)) [(0x03658459634b5a67b2960b78a4b18978504874a91921112074560, (packedPaletteRows 17 0x17840ac041d400e88054103a041d0096440b202b8a01424261085050b8225c10a9880cc08)), (0x9145306968a70358a32875a9257484a87b0a8439b721521014620, (packedPaletteRows 14 0x27800d8809c044e0106880b202a8811c2412108f04238181c05119016c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025a6179631730b786b394a4863847a0743a849921921081720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x086389474145719635897a347627390452b8319621521058260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3954817369178546a0658793a73648695a424756ba01221041230, (packedPaletteRows 10 0xf10134089a011440a2108f044080a5b20158110a20)) [(0xa564519389138648ab7643a573a84076498247569801221071230, (packedPaletteRows 18 0x2b4015880ac022d200e88174105a045c842e2205102b8485c141e0917030080a33200d8116a20)), (0x9a3658131a735b7847946ba356ba90476b5247564b01221091230, (packedPaletteRows 17 0x13a009c104e0122a01540269105c48222211108888214409e0a07048080a1b200d810aa20))] [exclude, exclude, exclude, exclude, exclude, color 0x9263714ba273b45350a234943b950574865466b701112952730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a3714b79b978639309824ab893a05748652b544011128a2730, exclude, exclude, color 0x413a78799836b475436a9b56a3a9b460247955b601221017230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0257a24639a1783856380497b497a48970a974855631125014230, (packedPaletteRows 18 0x2b20178086a085d020a8055300990154482e21151026848341406090d030680a5b40159016c40)) [(0x056ba598437672374947b5081437b2806438b36a3921115025670, (packedPaletteRows 16 0xac805540168055300990854482a2203108a8824c24260a1104298181405299014c08)), (0x385704b569420799a49a378b18a65a782b0b287a5621134014230, (packedPaletteRows 12 0x3e001e022b008d480b90114501a120d08418245b40159014c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0967153443a7566882a7504347a98069a86935922111502a670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a45a9b39688b924650a64b1a2708435483219321115025860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a9366581037a93b04b89a7b85a6870ab64b7295641221014230, (packedPaletteRows 9 0x178087a400d101e811522038881c42220886c40)) [(0x4a75137680918859a6980a7338694b079a4247659a21231046230, (packedPaletteRows 15 0x26080f0117804aa045500964203120b8825c212e0885042680a5b202d880ec08)), (0x213a873b90986963475436a8b76936a05b9549a74851221015230, (packedPaletteRows 13 0x18401a205d022a440f2108884444122204f09008283c0c1e0296c80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b4679872876a59343809563ab29850796b4256121134014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x213a8359974a7985437a69867370a8696492557061221018230, color 0x023376781846754a9672503a25894902a8a5756814136042130, exclude, exclude, exclude, exclude, color 0x058276b212ba9a2369a57a79b673549b3ab6756441631014320, exclude, exclude, color 0x347296901a17a64b60a79a87b305746869b4256821281014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075827439481390897bb09a752456ab8574354986521321b14320, (packedPaletteRows 10 0x340018041a203d0096441709098425c142a0891030)) [(0x6354738a95717902a960a62458456804a39a4398b821521014320, (packedPaletteRows 13 0xd8806c021d2006880f30059013c481e220f10878823c40a21095042)), (0x30846910b79108226a754ba27845675ba49a56399a21331745320, (packedPaletteRows 14 0x2340178806a805d200282154028980148816421120268883441161215042))] [color 0x814a315bb362074a786b57864689b978786a556042213023140, exclude, exclude, exclude, color 0x4735289769a780b31a0ba48695903ba7a496b56121624014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19a7634345872951712569a5864097a88497565023613023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b368723741a257b8540936a4396495207769485621158014230, (packedPaletteRows 12 0xbd00560222821540869805c842e404d10488480c121e0851030)) [(0x0962a8b92741275363540b8a8463b495807ba8465631251014230, (packedPaletteRows 14 0x2b20134809a084502268055300791034842e4055140789054422a2087090))] [color 0x41a2907868982b91a4b3a9835a477541254ba56031259014230, exclude, exclude, color 0x0425743a9760831239654a76a1879620a789656121534014230, exclude, color 0x4173208638a767294859aa59488934a7974a356021551014320, color 0x086534a2971972189437a06a81b770684ba6256231984014230, exclude, color 0x670532824b96b96a53749813b9718196b064548102532152630, exclude, exclude, color 0x49872b47b82815374b506b8a65605478a729b56331261014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0328527519657397403a8a48b589a40b79a2b56431281014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07972536586aba4b148a0739b317918430b6b3a73921612082650, (packedPaletteRows 12 0xac105e0212821330049084c808a220510248482414220911042)) [(0x085795a674618b31423804966493b18b90aab9253921532012560, (packedPaletteRows 12 0xbc1025101a8111402b9105480a6240f09078422411120857030))] [color 0x049725635a67083a9964a85648138794738a919321112082760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0937635a657083695482b3a7481983a02647819421112082650, color 0x06a8546b7683934a4a92607435870a432538a39121112072860, exclude, exclude, color 0x0318596765a45327309a893a71574a0664a2349821142012580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x048659658054717a32548a31871743a0276a389321612072650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a33b89a1078785a43605a997563057468b84295641221014230, (packedPaletteRows 11 0x56801a90034409a0435009e441520238904c422e084f030)) [(0x61a9057b89074583a35869a484673b79680246854a31221016230, (packedPaletteRows 10 0x170403440a9015c410a204709098245c11260857014)), (0x2a387b8931053b7a89b405a36395b056478475a65641221014230, (packedPaletteRows 11 0x5e082290034406a043cc026420f11078844c14260613014))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a342b25984547a88790a357591a9704b85a256131278041230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2135a578879b656589304896b306845ba4b2674431221061230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07416a8129ba83b79b70a9ba863a0b4868a3556421931041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4231590643848a736972587693a78512856796a55601129014230,
    color 0x5438419656780293634570469a785307548729a8a821112027360,
    color 0xa1347307272a598845964859035986a08a5475649621231017230,
    color 0x045a8628979231a1a739340a753497874588a2595621661014230,
    color 0x894a320854759a732860364a895637a9605629a55611124014230,
    color 0x49215804a396783a87678543635917a28592a6795601124014230,
    color 0x0658432498a1370a976796a5839a3567850285795641221014230,
    color 0x98743124a6a0438a5835706478965507398365976a21112052340,
    color 0x0418976a759a8355348687310a347269a06745642612221041530,
    color 0x5197237aa862084875634687a946395a4759a8266401231051230,
    color 0x012397857496371a56486a9502654580a979483a4a21321068320,
    color 0x312540738a90986469556748976a57546a064793a821321017320,
    color 0x5a87909a8621376a33564a099738a027598468526421441015230,
    color 0x613242758a99837a495734a8456a750974674982a801231015230,
    color 0x68340265a791028397a94876a558a394a98705467521136014230,
    color 0x012529586387a6397a6a0792a894584a906349785641321014320,
    color 0x2a3740957841a8357073a65834687896a04958265661221014230,
    color 0x06a943854321597387986305a379818079a4857a5621264014230,
    color 0x4a1532785647860974a0379248a386180579a6456921132012530,
    color 0x3482209a9a76528a816769480275a09761a4a7395611334014320,
    color 0x8a270465358923a73a837a0519735a09718658275641264014230,
    color 0x099582363a4806387a874539746a94758a02a4965611221014230,
    color 0x83a2267570981357a6540a799463a704958546924a11231086230,
    color 0x2358036483a78856a054936797645796508a47294611221071230,
    color 0x148532a968373609a1649a8753a98517986256495601224014230,
    color 0x8364a6754952790387101a8645645509a377a9389a12412026310,
    color 0xa85406597348097136382945952a1198530367454a21726016720,
    color 0x73342a1916983a87545a637985649670548945865901221071230,
    color 0x530527a186908a4859130a46789314093a8367458a12226463510,
    color 0x76a28564a1329476225738493896a894356948765a01001318025,
    color 0x1305483256a72a8377a5983697635896704297a85641291014230,
    color 0x38027a6931093a76886547a373a989a6470284565641221014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2066 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2066] treecertify1060_2066 (by decide +kernel)

private def treecertify1060_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8934a207857a0657b94186397aa9b643a686439bb614221013270, (packedPaletteRows 19 0x16401710118208c042d20268803410791014409612070840828541202088303036401b02154416920)) [(0x324794a3118507552699842a67a7684604889563b615123073120, (packedPaletteRows 16 0x3c4015021e404912048814c241a1081050a82453402d9016c08a5805a88292416908)), (0x824a94236b680759a8775193641b6846b78397a85710123013240, (packedPaletteRows 11 0x5d200a8049300a90804502e1206d0046405b02154404920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5147b031ba60766285829a35ba8b74183859646217a230831b0, color 0x627013688a970aa865517b682546971b38b9ab9120332521360, color 0x674582044b805697686917485914179823798a9310223153260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3548047a07682a479138561687465983589ab5210123613270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4852b1a4993b07579ab3182764a36b35858a37496720214083510, (packedPaletteRows 15 0xe401310134808a043c880a404114018900c422610970446640330099440ca02)) [(0x2381b074663a9ba7983a27b8368624928b472861561014a012430, (packedPaletteRows 16 0x9a201d0202280d08498284c10aa061501256802b2015804ab0055102a8095240a902)), (0x4621659a37580469a7b3952a74258a768b3794518b10124013620, (packedPaletteRows 15 0x26200e820d402b901045016240b104384854112e085701286401b0099440ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0957374839783948a528905a3a136a804a26756121245021430, exclude, exclude, color 0x7a21840935806569783697a45756a8867a3419a210123413820, exclude, exclude, exclude, color 0x2797480a36406585673257a5a963a8a35b6489a110124813620, exclude, color 0x724639a5607552a8135286468a964838517498a410123013720, exclude, exclude, exclude, exclude, exclude, color 0x87750229a5843a4869a37054650786a64893293124213067150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23478ba4a980a2893a769135b28b56919b74b65a5610632021430, (packedPaletteRows 16 0x7d001d022e601322079083c8082281712068480c211a0a090424640231015810aa20)) [(0x0798b364a74128bb368237ab0968b79906a429565614132024130, (packedPaletteRows 14 0x2b10154807a203d00a2421120238844c4126108d04828182b2015810aa20))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x23978043a413b79718684932b8b769a74298756110662024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43a89062690567b1a825a83581936a89a8b499b120512452610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4568a95791038792341652787a361ba92475956310642021430, exclude, exclude, color 0x923a918780a37328087639a273aba0926947256414168024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2346ab7495a09baa375152974b46283177b9165a561023b021340, (packedPaletteRows 14 0xb00434103a0134881a420114088824421220888c80862043009d4410a02)) [(0x147650b4349b28979858297564a5498b728671535630112023140, (packedPaletteRows 16 0xbc201d202a810d30069100450221207084b82854122e084ec80a6205300a94414a02)), (0x43768b54958029783791628745245a3167a156895610239021340, (packedPaletteRows 19 0x26201304175003a015cc01a440321008a05c482e2215104b88154212a0896c8096205300ad4414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, color 0x02a8438a4367940b2639b58a7b658a98b542656112913023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2697a4893a0a367495172965848783195172a56310246021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25870a364b37391646291bab76ab39783642556110254024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71b863a5435097659294765b954b2b974a2674b36410213023150, (packedPaletteRows 18 0x23400f808ac011d4006805130089101484224041140b8425410aa0246c8086204302218044a02)) [(0x2143803467a85794678a2945a3586563ab9657139a10227053140, (packedPaletteRows 19 0x36200b01058021a405d00ae4041140a8845c409a121104488213c0c2e0248c80b6202302198050a02)), (0x7365805295bb9864669738258a7b41965231987aa2102130731b0, (packedPaletteRows 12 0xbc201d2012440b20208a05c1412060d01246403302118048a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x4a1570393873b8917981a5b645b79a258ba93891205230b7210, exclude, exclude, exclude, exclude, color 0x37958846a3b72089a46325b4567346241b698961205120541a0, exclude, color 0x36756a82598025a437a9519537763a481396294021812073850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26576105b8a0897343b9a528a13845647492a7618a30112425630, (packedPaletteRows 14 0x2f10058204c0135201e421312038485c212a090901256042b00994416a02)) [(0x4b77a1496b98a95b636584baa985703752153a695602116023140, (packedPaletteRows 19 0x2680130409808ba801d042e810540279803c881e4205202384844110a0846c8036043b00a14406a02)), (0x23665a848b904978b4b19523b9536564714295867a10132025830, (packedPaletteRows 16 0x3e0046200b0415500a98034882a2415110a88454412a2051084b824240c19900ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72890346829b4a969453582b1aa13864b6516a8956b0132012430, (packedPaletteRows 13 0xfc007c803e201f080f8207c045d100a804114048425c120e0614c40)) [(0x72a90257397143868a3863b2a7b38a946a7a94655610152012430, (packedPaletteRows 15 0x3e022e81054029980348822420114088482421060a0304888092b402d9008c40)), (0x872a63879451064294a3490a76473590b78ba2585615126013240, (packedPaletteRows 16 0x8c4046082301134807a011c841a204709098420c1406091704238095b202d8816c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x9385027687134a6541267548374a85b5a546b4a110223037180, exclude, exclude, exclude, exclude, exclude, color 0x3795a6797328ab85414563809a618765189676b0212130532a0, color 0x238a09793ab7234938749680a4560b7881a9b65161642021340, exclude, color 0x071945a583674995287045ab5a32a6703b7a946123214023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1832049693847b460b48a977ba3697b0b297a165613228013240, (packedPaletteRows 13 0x158407c0435200682034083901342122084ad0056402b1015810ac02)) [(0x2a81073945970b4b5843ab976318a9b3839782155641225013240, (packedPaletteRows 13 0x15c00aa4035022a80411106884044122120d0487822440c159016c40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x91732058683a49476745a74a358a71a29567156013226013240, exclude, exclude, color 0x093a5434753186788b703256829727609745a56124195024130, exclude, exclude, exclude, color 0x2817374b4a0759a3259b4589a49b7a394a82746150213023150, color 0x963b24a4ab45a75a4b6191693836972b1956375010225013240, exclude, color 0x02563854ab7469a2908a592ab18a30183b45656391426013420, color 0x028a33796948a71a90b7474b6192a082139a656413628013240, exclude, exclude, exclude, color 0x7232a696450ba70ab49561935a80a195ba36156413926013240, exclude, color 0x485568690743346378a21915282b4a7324a65a9120713075410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2376a5792059843769a43875ba476826414829a65610135042130, (packedPaletteRows 14 0xb0107408990804502a2417108a8823c212e090304298185b202d880ec02)) [(0x127a3a65880b74985b420957723b4087a985b12a5643115023140, (packedPaletteRows 13 0xd4809a01548826404710268483421220a1104898215c0c2d880ec02)), (0x23b6a5897056b43769843275b827a72b417a29865610135042130, (packedPaletteRows 15 0x2608268207408990804502a2415110a8824421260a0304298184b20118108c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x241a053466786814986754a7a965a757382a185130224013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89303738166a97968a43247ab8a9671246897562401a2024130, exclude, color 0x17a654405689b5b380a94936a809b3389217556242115032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19890437436782a67a93b26548b2a85a5762619a5650113023140, (packedPaletteRows 13 0x178084a403d10268213408890104502e211508478283c121e0847012)) [(0x1b2a04364368ba578499837542692873a76ab1965650115023140, (packedPaletteRows 14 0xb400f820ba80252026821740879104c840a404114098484411220855012))] [reject 0, color 0x42560a8b723a1b5ba9a94583846993a28326b65190541013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x735a67381a0569287aa14873693847426864564120521051230, color 0x782a957a4908365b38348b5979273b6545a7265110214024130, exclude, color 0x7869190946057613484538958143a3793874646220512352710, color 0x50973b87682450b43954b784276967588b962a9110213623140, exclude, exclude, exclude, exclude, color 0x6098593627807a6919248358247956744ab67a5310251721630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28681b9a43505a6b974a3b762198735797ab53895610612023410, (packedPaletteRows 11 0x26200b04058024a4045041e804d20208a05424121095030)) [(0x13790493436ba87a2868a215679a22579652a8435670416023410, (packedPaletteRows 10 0x2f0803820ba203c80822811090b8285c122e0897042)), (0x1768841343607259a5723ab561a983679b287a495650412023410, (packedPaletteRows 13 0x13820bc013d042e804d22069010450222411110888254122e0845030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x035b48a4a1924723898293b0a7b8a08b8b4a565191732021430, exclude, color 0x745b483a692360917661a9872587593972a84b8120314024310, exclude, exclude, exclude, exclude, color 0x18204674892b4997bab8761a1773ba6974b8256330216023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87235975207449860349867389a038618375256145216023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8573493a948061562294537ab2a753058a7b98416a16721013820, (packedPaletteRows 13 0x11a008c105e0212a0054105a012448122109104984204142e0915042)) [(0x2893079865ab5a9b44763891713ba1ab8381a26b5640225013240, (packedPaletteRows 11 0x56081a901140849084c8082280909068423c12060895030)), (0x82410956659b712ab93b4a15371a673b5a3b52965640629013240, (packedPaletteRows 13 0x11a008c8046202304118088c01550092440114078425c122a0853030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13852b19403a664b579645b3a9574ba6996b38725720712032140, (packedPaletteRows 10 0x234003820ac040e008e8111220790804501e1217084)) [(0x315b8197404a5a63b286459779b63b2689732a6b652051a032140, (packedPaletteRows 14 0x2320158207a040d00a2600b20208a04448222111102b8423c122e0895030)), (0x1a9a04674634539587382594b859a2a68859217a5720113032140, (packedPaletteRows 12 0x6c205e021e82174088a0104502e210f090682834121a084f030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58a48b24304a27b170345981ba7862b31857a9a021315735240, exclude, color 0x35a94154768a65299853797a85276018762948a021314034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12950642639a778ab68725498a79bba78a79b1635640112032140, (packedPaletteRows 10 0xf08074402a01045022211708438241c111a0615012)) [(0x1265b8426083a973537925488a576a67b73ba1565640112032140, (packedPaletteRows 12 0x9c1045020a805730069103c80822813120b8885c422a108f042)), (0x27680a4359584a97539576a28a267b87217a93685610613023140, (packedPaletteRows 11 0x16801310058024a401d0402281710448485c21260913044))] [reject 0, exclude, exclude, exclude, exclude, color 0x182b034369b797582895b783b53672a27618356650119023140, exclude, exclude, color 0x264799850127a96337a54827386a8a765a89656140135024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08415496685a91aba8706a519270a92a9b64556332416023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x8a6310234678497a465479a55a1867638239a7169510229013240,
    shareMany (0x3b87629638ba0759a1743a0768679840468249aba411225013270, (packedPaletteRows 10 0x1780078805c101e022ea00b4805a085d02124209090)) [(0x307b628b06b30659217a953876591647a98a279b8511523a13260, (packedPaletteRows 16 0x4e0026801320098804c1025401290014104980248812420912048881441121209084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1238790864a7465654a74936a8a95477938a21955602113023140,
    color 0x902813697a430657562280457987a4078675a8415a13125413620,
    color 0x2839730944a6457158223857a97616a7978a15695601425013420,
    color 0x1874902154663549586a9385745a2789a3842a967620316032150,
    shareMany (0x5a9839246450ab1b6987ab822b87635674861a936110124034520, (packedPaletteRows 10 0x17400b8405c102e008a810f220790104501e2113104)) [(0x321a8024645b6916a59a9832958a4476589635ab5b10321038620, (packedPaletteRows 13 0xfc007d003e101f04078087c013d100a810f40279103c8082280f104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x02798364a9142a8867573596023a5795a764865a6511432021430,
    color 0x7a8843599560274615a4326a583a4788929138675610216023140,
    color 0x73893045a69027a8973428675a45659382a167396511642021340,
    color 0x793562678a230452541586a3481a9a89614839726901712038750,
    color 0x2915834a64a075859a34952779854879a3a726984610213023150,
    color 0x8375614862aa993472679438748a64695195324aa500112032180,
    color 0x27a501865799835634731726a889647491665a49a410223031580,
    color 0x18340a754792064a971198a598267783965a2387563241a023410,
    color 0x2a4601756514398963674a58785915a7687342a99a10223037210,
    color 0x0385278196a48437595a3206a726570692964a175614138042130,
    color 0x26590348719a4859a4737a16288739646a787a956510231021430,
    color 0x93620147589248a86a93598a7176975464a68352a510213023410,
    color 0x1a720469435a897965885647897322a75578316a6530116023140,
    color 0x283a709456a1aa4950183457173898630935127a6549225013240,
    color 0x689302a44a598475634715697a694576321365788910221031240,
    color 0x32064a79587a06a872839a64457639845a1452975810312932160,
    color 0x2398064157a6985a45747328193298a8a67573467a10124093520,
    color 0x0245a37857484907861269587454669a139876219610332125340,
    color 0x57890235456789a6431a78656a895967424a7819a610221013250,
    color 0x0a9314783583086796953742475a856477124568a820112625130,
    color 0x576a091847596835a43925869265a37642687431a810221031750,
    color 0x486429859073473569a87654a27592a7839578625610113032140,
    color 0x5306a7724a869976439826158a7354857298a5476510132012430,
    share 0x970485436a52728413489a67897a46398723a6955610512023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2068 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2068] treecertify1060_2068 (by decide +kernel)

private def treecertify1060_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x083583972279650465947638b4a89a6b540764a51521213043290, (packedPaletteRows 16 0xbc0456012290174088a014c840e2055084682454112a0296c80a6044ac02d208c884)) [(0x5178620916380569a546375879a8438a170a2739ba12425043160, (packedPaletteRows 13 0x11220490844808a210510448095b400d9016c08b5805a422d2096884)), (0xa341883b46ba79046505798b572a8b0254a265739512123013480, (packedPaletteRows 16 0xad00362022a0074807a200c8422240d09068422c121e0888c8076043242192092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x9308b284662b6bba92508a1539065487481a95a153132912630, exclude, exclude, exclude, exclude, exclude, color 0x01389420687796a610598256744681075879697312523453120, exclude, color 0x23915b6973a746568a3b5a857950a91781729970a1223b13260, exclude, exclude, exclude, color 0x018a676399404658693575738679185035894a5221214043260, exclude, exclude, color 0x6489102a7359654675897257645896b4a8b36b7312123043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x718a902373649a4465674a588459656a92a91873b501223013240, (packedPaletteRows 16 0x3c403e0206880d4101a04548802220d012368033202d8116c02b5805a80ad2116902)) [(0x21a8908639675944653b4a876389aa736b73a2197401221013280, (packedPaletteRows 16 0xbc012d1022441720208885c40a6108b05058242c1095900ac0856015ac0154056908)), (0x263390a78845146479b964a797835a57878152935601221013240, (packedPaletteRows 19 0x35202e820d4086a0124882e4201110b8485c142e0297012a6801b202d8116c02a5802a80a92114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3624593a8a4714a9b07385994a753b179b58a56201521013240, color 0x25b34698486735a7b08275b97894b6874b32965101215024310, exclude, color 0xb4a7376a65b27358160a5a15b6987b362958758102312024310, color 0x41a6783439b47ba07894ba357895838293b1a562012a1013240, exclude, exclude, exclude, color 0x21ba9864a89546b034ab69857ba639736921856301221013240, exclude, exclude, exclude, exclude, exclude, color 0x2415766ba72848508b43aa86b192868312a6756301743013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba251374789948465a370b561b5ba47937589a28921213023410, (packedPaletteRows 15 0x6012e880d408ba0154841a21150905842334019900cc0245803241192048884)) [(0x21857a3b036597846560249bb91096b5875689238041213423510, (packedPaletteRows 19 0x56402aa007480a98054502a2415110a88454411e204d05008223c048da010c80a6013ac0294054884)), (0x5266439088ba156ba5a8b46049b0814729342a857021335124360, (packedPaletteRows 15 0x2e201a4413202a8280c10aa029301276803b201d804eb0075014a411d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54899014237065a72b847197b7a9807a25349483215130b3510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6179a29347480574653ab06454b6a08b5b265a17ab31221013240, (packedPaletteRows 19 0x361017011144099101c842640571028828441222084701296802b101d8110c0255014a50252112902)) [(0x274b7903489198656b453a70386540756a61527b6531221013240, (packedPaletteRows 16 0xbd0056009e811540299805480a6241311098844c41262049090a8215310298110908)), (0x063249826a789b4b974a3087379511a0975813265621558013240, (packedPaletteRows 14 0x1a900d4404a0835020a440f202b8904c40921216c40b5805280ad2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x01497837a3a59228ba834504935809b82591756721541013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13a67583468572992875aa97622a90829a17354036115023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086677255419573b96138460a349638b9472b3894912521081560, (packedPaletteRows 11 0x56020300934408a045c881e240f10838425412299014c40)) [(0x0a557478634268576b19ba708439a9805b4b29783912112024560, (packedPaletteRows 12 0xae0035202a804930059102c809a121308498225b20198816c08)), (0x0854752663116a0a5934a759947352849707b938b912621084650, (packedPaletteRows 10 0x2288074108a041c8412405512018281c050d9014c40))] [exclude, exclude, exclude, reject 0, reject 0, color 0x635570612b748ba484289607893a80a46b465ba123132052130, exclude, exclude, exclude, exclude, exclude, color 0x03697b8b4a15475b9a75380738a683a981a9b69421221018270, exclude, color 0x0863724541457019b38616347978396029b87a9912521083540, exclude, color 0x0853668b4a71a544ba983934b6683590134a629521221018570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a6554225309834b98a683497376890ba4836912151207a510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61987234a4875684650a376b5346ab748327a9149a01221013260, (packedPaletteRows 12 0x8d002d02224411202a84204141e0910c8056204b022d8056a02)) [(0x31008b855b6a4209b6749a3b465738a76279a3686a12312728140, (packedPaletteRows 15 0x1e80171017500aa200d0082421312048845c4096120b084a8245b20158112c02)), (0x31598a235b80a697b8b370a44675387b9249a6856912412045130, (packedPaletteRows 18 0xf1001840aa805d0406805322078905c442a210b08408221410a20297012b64053101d8108a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06a3297a386b456b76058984b78b0a57183947b241241013260, exclude, exclude, exclude, color 0xa905678b645846558376039a1bb1a926379148b031224143250, exclude, exclude, exclude, exclude, color 0x86732a559a71589089645a45833647629a78347101221036250, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb068037625417ba57862b4a54567a5b48a312b879421331a12360, (packedPaletteRows 11 0x468002a0014400a082c881a120508466404b10258052a02)) [(0xb2518a05861709656404985b465649b8139a4b269a12332b21350, (packedPaletteRows 20 0x7c201e00a2900f440a980048406404f140a89054442a2087102782824121e088f042080a3b201d804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x594628a8750279a5736849a945785460476856a131231014730, color 0x0427174758a8504a63985a2989a67092a384756631215023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa758219728356465643a929384a06357839a5217b701241063540, (packedPaletteRows 16 0xad0056202b00835007a403d0222601122089014c1202028d012b6405b022d8052a02)) [(0x6035838485927465b5763a92678a4179017429587901213a23460, (packedPaletteRows 17 0xd880ac025d04068057210b88854410e2057090884214142e0297012b6405b020d8056a02)), (0x835577946ba1b46506ab589a435b368a4291ba63a601221013250, (packedPaletteRows 15 0x47002340118082c013d400e900f12078883c421e20851029824040511810ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21373a608955b094650928baa481690ba866b723b851213423510, (packedPaletteRows 10 0xb011540879103c8412240b04466801b201d880ec08)) [(0x0a6715868396743b8452b048947a2289607457a33921315025610, (packedPaletteRows 14 0x2b8003500aa4055041e441712018842c2426090d042b6805b202d8816c08)), (0xb845a81495369b0465057382269b51064a93a9467a21213023450, (packedPaletteRows 13 0x17880bc023510228111402a98054482a221510876801b201d880cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x0a678523b3483b5845a073487567a8034b62829112162017650, color 0x014b4327b9a83593a57904636a19a90865b437522161506b210, exclude, color 0x087b5303855a98a8b60479226a4741670846579123215624130, color 0x0a6351753427839b48590641438987ab7b96349621215025710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8353bb8a157946509475a975847419082947a836b01223143250, (packedPaletteRows 13 0x15808ac021600828205102b8483c210609030423640331019810cc02)) [(0x2785b3365a70846506479585a9414a7689a476136b01223143250, (packedPaletteRows 19 0x1e200b00575007a044d00a64057140b8905c442e2103104b8810c212a0a13042080a4320258810c02)), (0x2b478a9765871465a596803597b63b19719382a40601224143250, (packedPaletteRows 15 0x5f0022a017480ba085d009e4415210790144480e2111104a84834112a0288c40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x527418463780962b878530644675360a5879537ba312312095140, (packedPaletteRows 6 0xa901722099010c48062091012)) [(0x6474109a35723a7956b09468a76b5085467863b55921312b24310, (packedPaletteRows 11 0x560206a00940879103c80862111102b8481414020897014)), (0x798916802b6b5744655b3280341a808756965937a021312432610, (packedPaletteRows 13 0xfa007c401e022690134405a084d02224411202b8a05c122e0897042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x590730726519ab465805a947ab954607a847b6b221331412350, exclude, exclude, exclude, exclude, color 0x61484039a805763753058a751350a4977684ab9221612a72610, exclude, exclude, exclude, color 0xa05367067a502446558478b61a74a1602798ab8112332421350, exclude, color 0x52a0486514a7956684a30a76230854677685943312321018520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71463852258806798a045962b496904575479613a32133101b820, (packedPaletteRows 6 0x1f400f88049101c42220891042)) [(0x018327546a83861a96b479509a445097854768937921321035620, (packedPaletteRows 15 0x36200690174101a0144882e420b202289014442e1209084b8281c122e0297012)), (0xb96913573a708162ba5ba267845a6059847a5b397521321084320, (packedPaletteRows 13 0x178800c205e011300535009a4025009a4409202188104142a0889012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x61939565783460a840472687a9547928743154a821321015360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4593a358071626b69b2789457b0a9418b4935a6821321014320, exclude, exclude, color 0x09a3864a395076924856a47b6ba4708453b6956121321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b2483737a9279ba935401589689021b2371ab8564155a013240, (packedPaletteRows 13 0x17a006a8035201a82034082a0124c012240910838425414220893042)) [(0x0863283797515a464a9087b574879a60332189a55641221013240, (packedPaletteRows 9 0x178089a405d022a440d21069015c42121217048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08749b3ab53a2b754a0899a34841895b895b265123a12024130, color 0x03a287b97210b9a783549459389370831792a56241551013240, exclude, color 0x745631729362a46286938694104583829357494051712083760, exclude, color 0x285837a1534657946a89748aa0964564a92b3b9061223043280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a172360960b4465b04967749810b7a953619a825921332812340, (packedPaletteRows 10 0x230095440aa083d022e4217110b84834121a0897012)) [(0x0a8b2783539b6465675ab0b614775061913579829a213a20123b0, (packedPaletteRows 10 0x23400d410aa04550092441121019015c421e108d012)), (0x785816909a30446507a2453b1a8607598246387bb521312432610, (packedPaletteRows 9 0xfa00ac203e022a880b202984834211a0895042))] [reject 0, reject 0, exclude, exclude, exclude, color 0x3828162ba7a55647396745a969078445978619a012341031820, exclude, exclude, exclude, color 0x3604847a9510465702a64567b8057b17983658b221331512340, exclude, exclude, color 0x0243867a39a2571608591857654709579836486142312094310, color 0x3680679a5a465792864b7816982b10241a39519021334542360, exclude, exclude, exclude, color 0x5878aa109b46567903a93567047862761a98bb9221351012850, exclude, exclude, exclude, exclude, color 0x35847a6b514658402977593419670a267498397021332182650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96a5062a9742838958473646753173509835729ab812412045160, (packedPaletteRows 6 0x2740138086a4054c00e4401110)) [(0x02693857b94a7154a54630467537ab6588563a27b312312026140, (packedPaletteRows 12 0xc024600a688094088a01548426281509098284c12260891042)), (0x5607931897486465358260863bab37a19a2b51942a01224143780, (packedPaletteRows 17 0xb8805c202e0217008f4406a014cc02a4053120888454408e1217084b8223c10ae0287012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a5787433a7624a9563a0164b59647659348243021b12059810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x3268aa15774a570659049836579249045879863a4812123063120,
    color 0x769942083a5384a4560584963a195358a82a17935611226013240,
    color 0x07652873464998a4653570a6a19a5180913a86529821213023470,
    color 0x37625108a98aa5646539748914764978aa2483955701213023610,
    color 0x0134a826974a6505649a5387697a88540258371674312210132a0,
    color 0x3275165a8a809148916705964784095787856324a412332026310,
    color 0x023587493a9867aa7578406549a6391840a456296512612024130,
    color 0x38aa923464710564655487a978694538626158739701221013240,
    color 0x8310956776950246a99a50474564a31862346891a712732821350,
    color 0x194568a7a9720656435863478693a9847752348a8302112027160,
    color 0x51936a54976038954280a7a471680745978496236221312034510,
    color 0x93428619a265946557a43273a286035781753a698a01241073640,
    color 0x2175a98083540675640975a89a3657639a44a2166831221413250,
    color 0x59a23604846278a4657936a957110894a63471927801253123450,
    color 0xa170390846878a250246598254654790a9346a176521331914320,
    color 0x258939956170a465348675847167a8190a6372896001223143250,
    color 0x05a72398698861056447963a9a675185a7021a987431223013260,
    color 0x870523976451680564408a9595aa067937a138429231221413750,
    color 0x243796708a360a14654a6873689153749a958273580122a143260,
    color 0x34521630a58984658a7492687a19a715027589a37001243123540,
    color 0x3a7420769175948a039458a895485370692138675661221013240,
    color 0x294736952805a79808a73664759a807293a659745611413043210,
    color 0x8668903a5410598496a731847324a372960a75392912521071580,
    color 0x12480163a5890456a92a57387934689a08759a265634712023140,
    color 0x8a583519a79462074605678a64560a184234a8919412332021350,
    color 0x1998263734a6446578405a6a59883a679a2738965701221013240,
    color 0x36479083225415a7678a90749630857a383a1274a912162048160,
    color 0x5714a865879613962473958a19398724643965a8a601005348017,
    color 0x37136569825a9564402a76a64788a017992578137801243123540,
    color 0x32903727a185669808a5978364a79a306a5162935641241013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2096 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2096] treecertify1060_2096 (by decide +kernel)

private def treecertify1060_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x295a80927466b3364b1036459887a65b8077835a5b31129017240, (packedPaletteRows 14 0x2b40058204a403d00aa6015220190844121a089701446042288252408910)) [(0x02387745946572b5489841a503198346087a926b3a21135019240, (packedPaletteRows 16 0xbc105500ae441120278903c421e2053090682234052da016c08b5803288194216908)), (0x34524092a967a8675410967b4ab875686b5ab7325621331012340, (packedPaletteRows 15 0x5e021290034104a0404502e210110478220c0c220290c0895805a88252412908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb43528397b075a486541869968746087897a319031221643250, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x843502a911860b49690a45865a820576956b2a6321143235140, exclude, exclude, exclude, exclude, color 0x4152879357ab8791b345b7aba8538a0993b4836012294024150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95a40369bab18ba8012465927856689b3b82a56421331012340, exclude, color 0x25749a84ba0978410897b4a48b590b85a9b2356331221013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x568b78371a9134394a243096945670654874a8957b12162025830, (packedPaletteRows 16 0x5d0006010a820d402b9805c882e42172028890542106090104428183a88292406908)) [(0x61778ba344506184b62490879387430967aa96835b12231029640, (packedPaletteRows 16 0x9c045d4006804521079015c502e2217108b8825c40a9a00ab0055102a4815210a904))] [exclude, exclude, exclude, exclude, exclude, color 0x862a30494507675b8a05783b5119b654587199b312238124630, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x137b97a83a560528b961a98a63065487627988b235112027530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0661295a48b3837b1a4570654674051b574319b1322730642a0, exclude, color 0x3679854045927b6625749148b65b1670a763890012332125340, color 0x079563a729084b2548967a9b84481570764b336121336045120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x432178156b4076784926a9385b9a824b18459847a901523073120, (packedPaletteRows 12 0x3e001d200e80432206842041426091704428185b2019820ca10)) [(0x713862599540766a78b9643851a8b74378049ba75b41221013260, (packedPaletteRows 14 0x2a811120208a05c440a205709038425c142a0917030b80a1b200d8114a20)), (0x42659b383580766a49134b275872514968a89a56a8011230439b0, (packedPaletteRows 16 0x7c045d400a804b22019085c502e240f10818484c21020a13044b64033021d4416a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb27433a8067956a13498b5262514478679b2aa9501123043750, exclude, exclude, color 0x5a962487350756479943a688b3643680463a7b8171221013250, color 0x4a68249a79696471387065a39684847957a3470051221513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x872a0b476584053689193b026759b0764852598a9b31132612830, (packedPaletteRows 17 0x15a00ba803d201e880f4087a0154c02a4403210b8905c410a204905048245320114408a10)) [(0x124655b9a6345039b7907a4b3286b0764857a416ba32112026130, (packedPaletteRows 16 0x9a0845020e440f20258902c40a612150849828241226029301286404304154410a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x526470527383784393079854a6488426b983119912115065270, exclude, exclude, exclude, exclude, exclude, exclude, color 0x263787b8613a9a968a91b8454610a9b798a2345017223031260, exclude, color 0xa6710b898308b362347019a79406748548ba6b9312162a27830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12693498795307874553a84268435056487a8619b402112726130, (packedPaletteRows 8 0xaa014c8816420910258093320298106a20)) [(0x2a51838a8624967462b475239367a075486574ba6901132015830, (packedPaletteRows 17 0x15c003a8055202e820321059012450262117090b8282412020897030b80a5b200d8110a20)), (0x2a98510938b057b4a2980a675628460a9847346b4a31123653120, (packedPaletteRows 15 0x5e082a88154087a010cc022440f202b8903421260a1303098093b201d810aa20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x932a501549067467567015a1759407847a649ba231123463250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95780436749067b763091a58168542a058432597a521123483260, (packedPaletteRows 13 0x11a009c044e012e4411202488134241e108d030b6405b041d8116a10)) [(0x729180a75b3a544630849a75b47599ab4828453b6521123083170, (packedPaletteRows 12 0x7c401e040a81054021980045002208b084a8241b2019820cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x0738746a65195a92a4309789453a97a53a19656112246023140, exclude, color 0x514279853656a463947a589745a069787a83668012213023150, exclude, exclude, exclude, exclude, color 0x0614658a4b927572b93075194b7a65048a546b5123312036a10, color 0x2174a43395068a8089a5153964980473b372484751221013250, exclude, exclude, color 0x9a34043b59765460784956ab74379ab61576356212215023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b5173aa570658279b40375685247046824ab689a61123083150, (packedPaletteRows 13 0x540219804488124057110a84854212e0a17030b80a5b40259010c08)) [(0xa20319645b774393ab480a6284ba9065487b56896852112925130, (packedPaletteRows 11 0x5700072015804b9013c5006204f0480822240c12024ec80)), (0x7a9b20384350655b971b69786a894364780876a39841221013250, (packedPaletteRows 12 0x2c802e081f0109480aa200d042e600b220b901144086060ac80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a5b60a5ab0674b6887395a182547684634b272201123813650, color 0x92774033160856298416927546569a7889b75b8103342521340, exclude, color 0x8077295658460463469759653853879123a78a9101224143260, exclude, exclude, exclude, exclude, exclude, color 0x284a96563559196780738a5a467504863482984117223073210, exclude, exclude, exclude, color 0x2495113507649586904575762470468282793a6381123073150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a743591641582ba86394507734892809719256a1921536074230, (packedPaletteRows 16 0xae0035202a8815408890824808e241109028422c12220611012b6805b20198216c08)) [(0x0279154ba46b9a8646a8370573b266802793879259211340841a0, (packedPaletteRows 11 0x56200a880740219803c422e0a1704448092b40298206c08)), (0x037a15962486209bb6a1458373185582a7045ba78921634074230, (packedPaletteRows 14 0x2f0207500ba082500862403104b8485c141a0913030b80a2320298216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a34795b9431a247623850a85b395401b95649a112772025130, exclude, exclude, color 0x475932458623aab74196819a6b8072936b38536021175015240, exclude, color 0x5467719645b8b908a425623958182967a286339021334084150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384a695ab7629b6a120436a7473b9067485b28492901132714830, (packedPaletteRows 14 0x23800b8803c104540169013220190854809a210d10208225c04a9900ac08)) [(0x7945ba6533604ba62a0b1943a15470674851b4578032112725630, (packedPaletteRows 16 0x9e003e201f04135009a201504268113402b8a05c422e208704828184320218210c08)), (0xa273167385309854409836b2854b9067485b54876b92112027130, (packedPaletteRows 13 0x15c00ac405608130215808ac025d008e441720258a00c40920a08c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0759a894567375446219b08189344683834576b221137012590, color 0x3452698a071791878a035916a88079a6a395456142263034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0458b53794b3a623697691230a1aba7065467a4b8921129017520, (packedPaletteRows 13 0x17900ac0225101a805730059102c80ae2417104784854210e0907044)) [(0x0518b67284a345735425630ba8a96673209936a44921174012750, (packedPaletteRows 15 0x5e402ea00b4809a015cc0064213202b8a05c482e2117104b88134210e0905012))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x54a8b06464b53239a6a128b19b0759a33958489921126016520, exclude, exclude, exclude, exclude, exclude, color 0x2790697456308b3147483ba6a91837a9a8b2189014224317260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x294764bb765806a7153a164194a0347b3ba2849031225153260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413a29686b807556b4840a619857470348bb47a5a531221013260, (packedPaletteRows 12 0x2c803e0126811740259101c808a204f0849824440c1e0291012)) [(0x23437019187085b65aa78b64576346b437084b239451221063250, (packedPaletteRows 8 0xa90844809e240f102184854142a0295012))] [reject 0, reject 0, reject 0, color 0x9a743286479758619190a6465174a485248a758031223013290, exclude, exclude, exclude, exclude, exclude, color 0xb1682409480768945438a51536745b8923b96a6301221513240, color 0xb2703588574095ab66a0b724650741a838174a8112332421350, color 0xa24b046346085b5725b74675847295605783686131123073240, exclude, color 0x72561a0b96464b9472a059ab4505748615469ab332112957130, exclude, exclude, exclude, color 0x2983a6450761a74a483598537437098648a2779501221613250, exclude, exclude, color 0x0581b464517264a3708919452b895604a9385ba621b21098620, color 0x96b4608a085784a2935611267485247052794a0371923513860, color 0x2940ab36085a65b4b8169579343a69708b69369151221043250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5826637a4ab0785b1097852a9ba2607568435b96ba21331019320, (packedPaletteRows 9 0xb8086a800d04228111402291034482a0883030)) [(0xb080965447806ab3147a256857a84387650237a9a921132612340, (packedPaletteRows 12 0xbc805e041701078049a804cc006421120298a04c48262113104)), (0x908053a447b06a59147a2568a756838765023789b521132612340, (packedPaletteRows 7 0x4e801b04138089c020c84162055048))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x1290365b6bab864483952a56845704864981b89032112425130, color 0x0a842319795451a3742058b9a384860a58a79b9121735042130, color 0x0a455132276397b76809296b7a63950ab96a57b124431045320, exclude, exclude, exclude, color 0x25b374891363965827694456378694036891b7a014752028150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a72114907686453948065a98a74409782b86477a31123083150, (packedPaletteRows 13 0xba005c402e021a8117402a98054808a240510828811c24260907012)) [(0x2194a34780765864804a735176a943a098663729b951221013250, (packedPaletteRows 10 0xf008d402591044842a281512088885440921091012)), (0x89b938a3807656797b31065a15674605b89256a84a21123013270, (packedPaletteRows 13 0x118207c0846022690134409a044d00ae600b220b9011c409e1215084))] [reject 0, reject 0, reject 0, color 0x839a4375476b749149b0a58a957435972a7835b021128013240, exclude, color 0x45769467370139501a254a263505748624569b93a1221016730, exclude, exclude, exclude, color 0x49670b510762694390a265b7b2540987a6b945a131523473120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x38057425395a7619a8a81906576a3746974248a37401221613250,
    color 0x3927449362a84086a510a8295385a057486a69875761132012430,
    color 0x32089a2811794576a94563a858347650487964724a01132762130,
    color 0x4687a391665570971a23908a6482a540487a38250511223473160,
    color 0x0368a531745a89916a7420682596179860a679454812234025310,
    color 0x69a24038781089437539657a18a546787a6405645112231046230,
    color 0x24874031135067a982372a9654857646780695489a51123083120,
    color 0x6309428075456728a54a58310979403498782396a911126763250,
    color 0x2147a038468056a9548a937663794357980893249751221013260,
    color 0x38670578493a064601423a95271a49807565a4976a12213523810,
    color 0x9a536145678348732304897a8a76950748616a957402112925130,
    color 0x315704266a84a556479865370182496a084727a47921331012a60,
    color 0x0289364863a57075a249a56887614a27480934574a11123093260,
    color 0x73a889646385706a20593468a59240415879475a4211223073160,
    color 0xa4832989506717466018435a953a43406872a7897651221013250,
    color 0x5a24432787908aa986706185933649191026a6546812735015230,
    color 0x965742131a46807569037a68518a4a05374254898431221073260,
    color 0x374012389a6580249a57936876254a865748467a6901123543120,
    color 0x935038a6a4656782754108691657482457a284934a01123713260,
    share 0x034637b856807a15287b6a548b6a4541870a45239211223043160 (packedPaletteRows 1 0x17808),
    color 0x3a5924a57086781940967352862542401786483a9711623083150,
    color 0x569082a74a307619647804365a67914078124359a531225193260,
    color 0x5469087a438936a541201837a9947879605367547a12213028610,
    color 0xa460130a379065798439647296274452a802849a5281123783160,
    color 0x3564897596a7607a201a3758578140a6584a98464812213023910,
    color 0x36400a785a05835925871496574687836409164a6412231a21350,
    color 0x9385575866423629127a3498a7285746280286454901139017630,
    color 0x344021138675276a92673408a958406958a89a757851123063120,
    color 0x951243a3807647a870a6945138574540783234a88961221053260]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2114 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2114] treecertify1060_2114 (by decide +kernel)

private def treecertify1060_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26b97107b4581ab3193a4506a98670467749523b5615223034210, (packedPaletteRows 17 0x158084a4035100e820d4029908445006211105088214302118050b0075104280a12410902)) [(0xa133b2567458b1794b079a4557983946bb6a5973641022a03a210, (packedPaletteRows 15 0x16401290114401a041c880222051029842441416091104286014288194050908)), (0x38297106b45715a529276a0bb6974046969ba325541b335026310, (packedPaletteRows 20 0x8e00560822a0094808a20450422811140219800c4806210f042280a130221600ea2075014248212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97671a458a6a3153894065698107652a65937b5014223437210, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x826ab9864594b5432638509359a167b2a91841a013124036250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41a7b698937863b73a023a4b963847bab472b4785610216024130, (packedPaletteRows 11 0x4e2022880520208884c210a084ac8056082b02154404a10)) [(0x23463b98ab87238596096ba5839a546156447a925610a12024130, (packedPaletteRows 15 0x16082ea0074803a0424809e281712008885c422e208f0507824232015440ea10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x31784096967a3a83723ba962a48694a8682b756410217024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21450569a87a989a7874526679a5a8694698a56310214024130, color 0x2635a898b175695074b35983a972947a472a656110236024130, color 0x8247813a93772350568372a3a568a98467a5956410162024130, color 0x34620b749798a581276a8315ba718b152956485210634064230, exclude, color 0x4a1509689772a93a7284a6567435a8492649756310132024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a98096a94867b35a1b3485964533587648b25a561021a034210, (packedPaletteRows 16 0x7e0016800b100f4801a083d021e805322099015c4802221104818185b040d440ea02)) [(0xba41a08252b2373589980b475a45675a66915a838710243931240, (packedPaletteRows 15 0x1e081b0055440aa04350082600321069013440a6121305028214c0519900ca20)), (0x2177b3988ab9a4a9670549a62b465b617632a5b15610532021340, (packedPaletteRows 17 0x118802c101d4022900f202389004440e209109088424c121a084ec8046081b0091440aa10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x387a8a27a9429541467935a4565760652937896012113053240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a561682b894b824a327689b839a047561b3724a703112035180, (packedPaletteRows 14 0x1740098804c043d101e810b300590134108e060ac8056042b00994412a02)) [(0x27938154b63968a76908952485b7356474125a766b30112025130, (packedPaletteRows 15 0x160813004f4804a011c882e121708498242410aa0612c8046044b009d4410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb250394868b874a930436813a9564776915a8a9120152612530, exclude, exclude, color 0x042276b3a193a586385360b7ba82a0426b45a65141785024130, color 0x271564897806aa846327a916ba73b84ab328685104312032470, color 0x267048693ab0aa68b39768454689ba793524148101223179260, color 0x24b03979a670556578364375696359b935241a6101224143270, color 0x23405b46172a9b64075989765b57467b5196286130132927130, exclude, color 0x74b38076a523538ba2384a683b564792784a614010112627530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3958867957b45460382a4952759a138772134866410214023150, (packedPaletteRows 20 0xae0056802b10158023a405d100e81171400888444226109705028243c10ad9016c10b6044b00ad4216a02)) [(0x23468b848a11674b0b57634997a52a9b875913b25610293023140, (packedPaletteRows 16 0x3e0016802701175007a0134881a4041110b88454412a0288c80b608230225804aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3628704b45798a46a375b59b644a68281a93495110321036270, color 0xa24b35661891785396a04815794b48a78793b7b12032103a260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb85a419b291650378a24974a8557469821ba5a6320172058130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2458b32797a6b47845043b8671ab8651a59379a55610623013240, (packedPaletteRows 12 0x9c4016082b01094804a045c48022217104b8813410a99012c08)) [(0x437903868527526ab7b8a14369a14582b6516ab75620143013240, (packedPaletteRows 13 0x9820bc085d040e805330008885c2422108f04818214b401d900ec08)), (0xb635062719a3b198454596a78b74895a462278938210123036150, (packedPaletteRows 15 0x5e402f100f8084a0835021a805322008882424120a0f04848095320158208c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0372647b924899ab253180ab4465ab1979a3665112563031240, exclude, exclude, color 0x27963274b1a5a4897456ab1b651714603b962a4015332052370, color 0x8270345a283a85b79a92573713a54b789571b65140192012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a9049b8267535b3ab75398a7361485a19457a26510142012430, (packedPaletteRows 13 0x118802a8045202e821322008885c242e0a17014b8093320218110c02)) [(0x738a02a96954182a54193a68b3469953781267b55640621013240, (packedPaletteRows 13 0xfc007c403e081f01174083a01448082221710818185b40159010c08)), (0x437902a5754897b1836148a9198b5a895285b9175630224014230, (packedPaletteRows 16 0xbc1026008e90074406a081d0202220d090784234141a060d014680953402d900ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x473a082469b8a3ab61678b97a993748149b6a56220138014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1439b79584527a380a68439578a36a692692a1875620114024130, (packedPaletteRows 18 0x2f20175008a402500ae600d202b8a05c48022217108b8825c40a2108504856405b04218116c02)) [(0x14790897a4823a31b3a569787ab398b12692a5145620664024130, (packedPaletteRows 14 0x780178104a805c84022217090a8425c140a0917030b8092b2015810ec02))] [exclude, exclude, exclude, exclude, color 0x2a486957361750953462b6a4b7ba1714b275a563102a5024130, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8ab02893944739aa4587b165465b892b9a58376110223015240, color 0x798328495b03b67069358a4568406b286b59456131229014230, color 0x2530387843596ab9845737869362914975b8656110b64014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23761971aa5b89570528349b43ba798bab8415275640132024130, (packedPaletteRows 12 0x2c105e009a440d21069010c5002220f084a82153202d8110c02)) [(0x1b7603754286892543978a5b92674a98638591725640115023140, (packedPaletteRows 15 0x5f002ea0174802a205d022e804d220390104442a208f0849824240c098114c02)), (0x1248b592779a462809867325a8325396b57691846530117043120, (packedPaletteRows 14 0x2b0117500aa042488164057140b89004442e2117102a6405304118114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x30591a7626b4ba54860538a7455647613574aa9220113437120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0382735a69aa8969a8701175947095921538656441223013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3674028a264a7bb85717983b5495b6845768642a5b10231016230, (packedPaletteRows 10 0xf0407808aa205c881e404111098840c14260903030)) [(0x3785026b965ab3b79818a37b956b8a74576279845910221016230, (packedPaletteRows 10 0xf10078203c044d2002220910448420c142a0843030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2467017a455a8891668943798b57a96b7b29ab5130223034210, color 0x9b7a59437623656370375a98264a37ab466544b12011202a130, exclude, exclude, exclude, color 0x7b28073931a56454237ba0659a4b057831a7565161246023140, color 0x26a6547583a73b81783049a847a54675b82769a310221016230, exclude, color 0x2778453a83649394a38092795a63b1754278656110258021430, exclude, color 0x2973765874b398504358167a8693869b4b25956110224041230, color 0x19a2378a4845687697843051ab483a6bb157656620127013240, color 0x123046b675495954a8a9427794368736a917556320115023140, exclude, exclude, color 0x2738bab883a37851670349a6ab47467556248b5010221a16230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3649b198a74275842a023a468797476891a2736b5680113023140, (packedPaletteRows 12 0xbc801e202ea015480b9805c502e2401110b8845c412a1085048)) [(0x9876049a68aa32b3863ab1897545617b625691b45b104430312a0, (packedPaletteRows 12 0x7d004e080b00514402a013c880a405712008880c212a0907012)), (0x347ab874ab61a9826a048b63579576281275836a5610b23013240, (packedPaletteRows 9 0x94804a201500ae2801110b8845c40aa1083042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x783a2478694419a17b046a851895ab3719261a7b5630226013240, (packedPaletteRows 8 0x7c04452022804720208885c21120913012)) [(0x1387658ab39274a84702376b4a2989b8a72ab1585640113023140, (packedPaletteRows 11 0x5e201aa0174803a0134c01a2401110688434411a2053014)), (0x873a1b89649456b74a024a9829457a73b91683a75630116023140, (packedPaletteRows 8 0x8c4016021e9005408b91004441a1205048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x37a4258b68347ba148a5787b364073195368b56021625013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x129735839b3a8b1036759829ab6b58451a98256740714024130, exclude, color 0x28904a7486156a7682a859325a73566a3194756310428013420, exclude, exclude, exclude, exclude, color 0x73124a86a97a549075496198b58371925b61856430226013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20a6148974938735396405a29b4a7564761a5728ba30112726130, (packedPaletteRows 3 0x4608224409042)) [(0x3818b139a725965702a74693597684a7827948656540132024130, (packedPaletteRows 12 0xbc801e022ea00b408b9800c80ae281712008885c422e2097102)), (0x378504399b5128174267a89569ab7a83b172b6a35610942023140, (packedPaletteRows 9 0x7a003c045d10128211202088854211a0909030))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x8546a96b7853a58273189b542a60541b3a46524013221031680, exclude, color 0x47870196567381535ba976982bab5825b943696120443032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3281b75468a76b4ab954894a8ba067895732150015331621340, exclude, exclude, color 0xa293b658479567204561a89934766a577482378120331041290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb15708a8338493412456397849b7a69b0719362a8a2571205b140, (packedPaletteRows 12 0xbd005e042f00554804a042c88164041140284834210e0905030)) [(0x785897b9562a154202365ab8a6b354b392ba36973a10612087150, (packedPaletteRows 12 0x7c403e022288114088a014cc026240111098842441121089014)), (0x9b048b73a32942532643058a6834556471b68749a750112926130, (packedPaletteRows 12 0x9c404e082701038027a405d102e821740888904441062045012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x76851021689b9bb385357481a965497a62437a6b4a10223037210, (packedPaletteRows 9 0xf880bc1035202a440b20208884c412a2051084)) [(0x27b470a69563a7a95313584b674988549984625a653022a014230, (packedPaletteRows 15 0x5f0007020f4801a083d00ae601722019085c80ae2401110b8825c40ae1211084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x497b1593a8a879b027a4835a591879581279b65320214024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x902a781345386a368754306948a63654714769587a20112524130 (packedPaletteRows 19 0x4f002740179009c405e08270117802ba805d202e8117402b98054882a4057120b88444412e2057084),
    share 0x23176a4539649857810a4978269876ab3832a9156510a52023140 (packedPaletteRows 14 0x2f8017a002c105e042f0117802ba205d040e8111402b9105c841e4041110),
    color 0x361a80276459818a456974535948a796a2735a484510223036210,
    color 0x039523484a187098a574a96832a72952750687256511664024130,
    color 0x41983a76a582a9927430428675672387a783a1695601649023140,
    color 0x237418459a2a9686290319754a4657a18598a2366510583031240,
    color 0x7153a398694485a167867a292476991738239a655600215023140,
    color 0x2516a397a73925850589a67489a46789334786a24610612023150,
    color 0x1069a4586379425a27a3058975394574689271a4a830112427130,
    shareMany (0x2b370126a4537556474915ab8375a868416849a76a10923031250, (packedPaletteRows 6 0x2f80058209c085d402e8817408)) [(0x3ba52987546835a24b0156a8436894b46a7b23697610123019250, (packedPaletteRows 5 0x139003c405d202e8213408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x9763024aa82293379840958a8537a654741a56725a10162814630,
    shareSome 0x278601478463a8796315ab944596795a7a9342585a10223036210 (packedPaletteRows 9 0x17c00bc805e022f00575007a405d102e810f402) [exclude, exclude, color 0x216034997a1568a4578a67a9848569596a27165340221013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x73491a9628654a87025738a9a876459a413958766520113043120,
    color 0x3607247a6534989a6381a9073459867754628965a810221415230,
    share 0x3862a6585a99728759713a0b54546b1492ba9738491021303a250 (packedPaletteRows 1 0x7820),
    color 0x28170a48637495a9474a98617516892a781a93755630523013240,
    share 0x4538a23b897767980194635b93b5674682b469875610221014230 (packedPaletteRows 4 0xac802620130117802),
    share 0x97a50267434a5a3141a085696359175632b36497b610224937210 (packedPaletteRows 4 0x8d004608230111802),
    color 0x3584966a4497287a027a435997356a35871a98265610612023140,
    share 0x36a27a248499a823956983072a574b3b935573644510116067120 (packedPaletteRows 0 0x0),
    share 0xa8962765ba381343a9659408ab5465a71324b8977910223015260 (packedPaletteRows 0 0x0),
    color 0x19370a457384a8a467786495683929163816237a562021a023140,
    color 0x532a06183947a56468047a95426389a73a5739428710215923160,
    color 0x24923580546aa841071864596a7927462539678a8910335a27310,
    color 0x8306596a932a42832473059a95684574679a5468a810112427130,
    color 0x03a17458932545782463079a9a537764512459a88760112a26130,
    share 0x72658398a274ba5143980567a9578897a376ba525610216023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2116 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2116] treecertify1060_2116 (by decide +kernel)

private def treecertify1060_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9631005a95b24687a346082179a58b705347518a7a21134245360, (packedPaletteRows 17 0x13c008c104e009a900d408b8825c110a0849030b80a5ac01d440ca10b5015a482d2216902)) [(0x4951960483a2637b2a58ba170487b0576ba36289a621143095240, (packedPaletteRows 17 0xf8202a2045021e440b210190134481a2107090b8212c04a18206c0275804a881d404e902)), (0x324b008a715785675145092768596a90b89763419621334142350, (packedPaletteRows 17 0x17a002a041500ae601722089013c11120615014a6805b00a16014a20a5085280ad2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9732814578a863652a41357a9850764726a5965021134094230, exclude, color 0x0a52694579618b31a48370a5698386a97684254112234029130, exclude, exclude, exclude, exclude, color 0x96a15432352489bb346985aab8567026985318b0211430a6240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x345008b785a9597b159ab74782190849783b1b6221334142350, exclude, exclude, color 0xb73056a56874a8312658b478ab710a54b723998031224145360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a539b7467b12094a3634a9b8790654875b971624a13152027530, (packedPaletteRows 20 0x2c1006012a90154406a0845022a8057300b8a044422e208d030080a4340218050b0085104280a12410902)) [(0x25a483487977368659129057b4207548665b1a94a931123014820, (packedPaletteRows 18 0xb04018045a402d021a804d20238905c420e205308408223c10ad8056b0065104280ad2416904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4321027a968b4794698b5948560487a86b3918b031123713620, exclude, exclude, exclude, exclude, color 0x876470a8a32016935209a5890564871b9a7589a313162527630, exclude, exclude, exclude, color 0x36a9947bab0414b62359a7565604871794a36b5212153037420, color 0x816b5947450764a32a84bb83970685639815775212331021940, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3427954506475a36a4059a9690a67356397828a112231021740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036582a7842ab9736b15920368b5367853a9837b4912119065720, (packedPaletteRows 7 0x60116600b20228905410919014a20)) [(0x05698ab713884074b535124a69ba94786902943b6912251021850, (packedPaletteRows 14 0xe820b408a9801c842a28151203888544112109104238181c050d9010a20)), (0x09657284732b3aa46b154298074b3680543873963912119065a20, (packedPaletteRows 13 0x158209a402cc02a440b20228903c212e0a0d04488215320158216a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04597692431a3b35a61a709864380954a739579212261054360, exclude, color 0x06223a5a79b39457618792503b79025a9517656341146012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78853a9524967ba74065328a969549ba07654a4213112062130, exclude, exclude, color 0x08578746340348a15a39862a3526354076a3449912119025780, exclude, color 0x57265748b50139880a3759ba9608b3a29b83669312617027150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12667b348ab085a497329a174b4a65476984ba257b03112026830, (packedPaletteRows 16 0x1c011c841a4057140b8844c408e120b08408284c108e060ac809608330095440ea02)) [(0x51024a30b7906781697943185a3a4458063795429a62217523610, (packedPaletteRows 17 0x178805c105d2006811530089105450222415102b84824211e0616c10860122882d4210a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x71896385466943a759748364568905a34597225012213078160, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08238473757b6496565710a83b6aa60b4ab5256112245021430, exclude, color 0xb62a94663a07547911b756a51a1784a95734274302213023960, color 0x8593a47b9a67148427a9306592387527863516a104221013840, exclude, color 0x866499570453a5727ba439845658767192ab5a3102213026140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14396b8227aa09784a62893b897056487396a1745a02113736120, (packedPaletteRows 17 0x9c004a80251012811730099105c502e2117104b88134242a0a15044b6405b00914416a02)) [(0x370642b7976430852452086bb58065487a8456b31912113837420, (packedPaletteRows 15 0x1e082b00534807a043d009a4415202a8812c2426108b050a8215404a99014a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63879b3a46594562589644a801987393125878b102215023160, exclude, exclude, color 0x83470657a992a6524a3072b8a074594359b7656121163013420, exclude, exclude, exclude, exclude, color 0x7024187a370656584047994b410685891534258362213923170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034289675a7a584673b429056a419037ab513a9887122150b3140, (packedPaletteRows 11 0x5e008ea00740899801480a6211704278183c04919016c10)) [(0x748243965b30679b13a7285481a6ab780b673849a912219043610, (packedPaletteRows 14 0x17100b4804a045d008a404114038841c41161097042b8095b2015804aa02)), (0x6804ba322a7068ba1340965771694087a39b874257122139b3810, (packedPaletteRows 17 0x11c006d0036011b0055500498024882a2815108a8814c2126089703056402b00ad420aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2300658a45714a376408bb4645760a68a52b389113228735210, exclude, exclude, exclude, color 0x946b8347b110639382a9ba9860597424a67818a012231724630, exclude, exclude, color 0x75953479a7065463a06b5ab98064a9163ab9464212213023150, exclude, exclude, exclude, exclude, exclude, color 0x283596a8375466a4809b57a31985a3ab3928150016224143260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6412a36982087437582a307563587045a9a9b615651142012430, (packedPaletteRows 12 0xbe004e202f04178107c0235201a81112102881440c220291012)) [(0x0788a345b9a4509276173628952686594703976a5641123013420, (packedPaletteRows 17 0x15900bc403d200a811530089100c842a2815120a88454412e120d08418095b40299016c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a28634b583502a4940126848a06548716849b0351123916520, exclude, exclude, exclude, exclude, exclude, color 0x8133259564ab491a3a8b375b9a6087342ab1949045221018250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73bb08949384722467a6378565b8956b0154369b5621157013420, (packedPaletteRows 17 0x19007c0155040e8117220190104502a2213090a82824112a061501418095340299014c02)) [(0x8937406527aa8965b2023b7917bb9740a34b9a165612163013420, (packedPaletteRows 16 0x8c8046202304118048c01254026901340849803c881e404914048905c110d9008c02)), (0x275634699ab530a65b12a74389207548643a1769b901123417520, (packedPaletteRows 9 0x58207a0454882221130845821434015900ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x071a69439b83058132684579474751904526965132276024130, color 0x069ba878427422746a709859ab5706185a96b56421158013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0651a286794379859435780aba347058628974515631129014230, (packedPaletteRows 15 0x56401a900d4406a041500aa6015140b88454412a205303026805b202d8216c02)) [(0x02563749539b728b193b07a44659ba2567281635a8a1143016240, (packedPaletteRows 8 0xc025d101e404712098225c10a20608d00)), (0x9257034a8a9a72571436850b465b0928737816ba6b21143013240, (packedPaletteRows 10 0x2310138109c0155100a8057104b842541129900ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x37498026b86152a594726489194568675839156012337014320, exclude, color 0x02946a385a78031847956a759378208765b9256121536024310, exclude, exclude, exclude, color 0x432656a294879a37183659a8702619185972456013854014230, exclude, exclude, exclude, color 0x8204a357955603658947a69b972a83a349721b6021134714250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x169b8a27875395a243296a08a4906748554361973a02113756120, (packedPaletteRows 13 0xd4806a045c8812420b20248884442222049050481843202d8216c02)) [(0x73ab0549b84a6ba21268350929890b86aa38569b5641123013420, (packedPaletteRows 16 0x7e003e201f040f8107c023e008e900540869100c8426208908418095320098210c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x283a79540543a459a832bb7a48167094b28a557101235129430, exclude, exclude, exclude, exclude, color 0x4697438550b5603829b749b6a15986263589187102243123540, color 0x178928ab46328243a0769a6406748559a617847352113065120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23765974a59840b79310a3289495a086475458b66413221015730, (packedPaletteRows 10 0x2b10178203a4045102e440f202b8905421060a03030)) [(0x063776b85384359451254ba608ba31804a7a24838912216026150, (packedPaletteRows 9 0xf5005a401c882a404f14078903c421e2053030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x042a351b4658aa15495704897878950ab971287132231029340, exclude, color 0x068768554a35773a9953206a8a93830423a9749112216026150, exclude, color 0x589734ba834a9b9424b158375a208b7a1853936021123015240, exclude, exclude, exclude, color 0x07865a4538a5784a1638a09b691706949634739212213026180, exclude, color 0x0386054aa8b43a1259736488ba1743906b73ab9912216426180, color 0x4207a03879086514b3ba914569954a7067542a8132218523710, color 0x027659884553743516a034994a184605a438239712213026170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a7a1026b75347584925490a6980654874179a568532113036120, (packedPaletteRows 12 0xbc404e01130055480aa2035021e440521028485c210e0845030)) [(0x73ab91472a8570635886273b46508a6b51658b4ab50211323a170, (packedPaletteRows 13 0x139007c104d400e805330098a0344826221310898824c408a1091050))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a1a26806549b9677059b468465074581941b3728b21332712360, (packedPaletteRows 9 0x15500aa2055042a811340219103c2402088b042)) [(0x0617b934450a356773902568875ab0691241867a9621432512430, (packedPaletteRows 15 0x56012ea00d408b9800c882e2817120b88844422e204f090a8422c1116084f014)), (0x073746a1913b834725ba8401a63b80a7964825a35912285026710, (packedPaletteRows 9 0x178044a803d009a4049140488424412e108d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x761420538813ba667b8a4a4958a64345387629a012257047510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76ba451508b1897076b94b4995084a263485149812276026570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95148935867bab5707b83a59465b8a906239b6a17a21123018250, (packedPaletteRows 8 0xc081d2012811522008882442222057084)) [(0x5374629a807489b3b345a687465187560a75683226122130b5140, (packedPaletteRows 14 0x2f0207480ba085500a2441520208a03448261213084b8285410ae0297012)), (0x1987ab256345b4264836290a7b406748553841676902113537120, (packedPaletteRows 12 0xbc10152026880f4089a0144c0224415140a88454412a2057030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x537a99b8074b48334ba874652a8590785a13989121123075240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7534829073a86a8653241859924605487147a693a501123914620,
    color 0x5a7084265a89083947749a053184a69a823591766011223135240,
    color 0x7925640714506823759a4678a838a96506548a923811132024570,
    color 0x27147065863a893a8794a23706598094a58849256513216024130,
    color 0xa6218074738049356a54378a6945696a0869a3719721123018240,
    color 0x0412a736a69385847a69758301595086a53689a27812213029410,
    color 0x8360749365a250a95820936447a50648771265989a13112827530,
    color 0x0987565263a47946213807a581aa97584376a8595a12213043610,
    color 0x4302919a658a98427345826aa6556748017586498a02113735120,
    color 0x079584311652a03a85a364987248a576480247616891132029530,
    color 0x2458a61934956079a5083574837074a89937624a6a11225083210,
    color 0x245798763a90359a7015348656484076a6384279a611223014250,
    color 0x084736a8369075683a15978447519a67092517a65621243013240,
    color 0x39572459817067684a403812a9983760485a2846a512231061730,
    color 0xa4583971976086627810a648255860a794392a577521334024310,
    color 0x25461075a783a99478a9645356489a601639a2787801223136240,
    color 0x085426787965a739139a087645392a5048a214656531126014230,
    color 0x25903807902a7a1684751692465679a80538647aa611332425310,
    color 0x89170663558975a33a7584094650278469638471a421123016250,
    color 0xa678507323864994620592143845a3785063548a8912119065720,
    color 0x3a48724a279675846913290685a6384a7958164a5601132012430,
    color 0x23784152857a9767a8a4623596a56048734869511902113034820,
    color 0x8724a0357850a96439476a855679a846063981724612213023150,
    color 0x6945803a501737652387146a7499846505a72689a612231029530,
    color 0x342059a52690894a480a263757406748573a56499a12113635120,
    color 0x258964368547746a41382a099a16704851a95367a802113753620,
    color 0x96319a856240a93878254396457576480127456a6403112825130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2120 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2120] treecertify1060_2120 (by decide +kernel)

private def treecertify1060_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x538b9916489420a45224a75b675a8057616728597a23113036140, (packedPaletteRows 18 0x2f4007402b9805c80a6281312098844c41221209048080a5b402d8116c0295103280ad2116902)) [(0x3b925680a7a15246899714b55a4780576812736aa720143613240, (packedPaletteRows 22 0xf8009820ba805d102e811140229104c841a211309018244c05220250d0046044b00ad6016a2055015a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x65a2743596418831737694a78962b05824875a5110234026130, exclude, exclude, color 0x1b3878765496446595483642ab05763b9215775220113032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a6b569746240a7844a5b148277386953186780021135215340, exclude, color 0x84620185394a59397b654476b8b96829587b156130271021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01492396a877a5b9372654b8673a88a05674572a5613214024130, (packedPaletteRows 8 0xbc105c88264213202b8904441119016c08)) [(0x014823b9a93795b85728b4596758b9a0b874672a5613214024130, (packedPaletteRows 11 0x5e082a900f440398044808e24071086824232015810aa20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x593270a5a74163819a864978963268956487274110234025130, color 0x023179a4497b389b7890a487baa5870bb6a9756312182024130, exclude, exclude, color 0x3142786692879a5826b49785b3905b68493b556012314034120, exclude, color 0x32447b8a957752a98b473b8a291074858395a56012913034120, exclude, exclude, exclude, exclude, color 0x35744ab897587a18929a3b797382065498564b8120231014530, color 0x0314795a976a0958335b8428b98246504892a56217137024130, color 0x248306597a38968a32a35a93857546a84592656110241021430, exclude, exclude, color 0xa82431739b0721b09674539256809b126792b56413687024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17a87346435b6aa245032b689b275672a28ba1975604113023140, (packedPaletteRows 12 0x9c043d1026811130098841c40ae088ac80a60443009d440aa02)) [(0x1ba97a36387069793528075a6598b5476862a1594b03112528130, (packedPaletteRows 14 0x2ea0174800a205d042e8051202a8a054420a0614c8046041300914408a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4935a381860257924a4769886a97651259783672011430a3240, color 0x261a4976540944892ab56375a656b4b623159891033210312a0, exclude, exclude, color 0x31756a72a978ba84238b789b35b309452389a94012512053170, color 0x54932542a3b89468172b5986a209a6a1b86436b130251083450, exclude, exclude, color 0x783934ba42065657259b82198b459a98b561356102183013420, color 0x7486295397567560543896a18486979237486a4101223013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2497835398574b3676a4258456069a377263a811510112062340, (packedPaletteRows 15 0x56802b040548089804c88264213202b890044116088b042b81823202d8056a02)) [(0xa487587096563a2386129375b91075486316b95a5920123a17820, (packedPaletteRows 18 0x138015880ac10560112a0094404a08250212804321079014440a6108d04886404300914402a02)), (0xa827343569b359589a29a734ba407648595748211410112027830, (packedPaletteRows 13 0xd880ac02560092a00d480088234240e0905030b64033008d440ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x764a820b83ab874637469596ba40b87a11a573985910223143260, (packedPaletteRows 12 0x7c0435201a88074109a0454882a421310828810c108d9008c02)) [(0x8375909a6341864671489596574b537962a67453a410221053280, (packedPaletteRows 17 0x11a008c4046022f00858023a0404410a2057084b8220c109e0617014b6405b02298052a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x89637634a4a724518567259803a84714a289359210261073460, exclude, exclude, exclude, color 0x7895618956276a447213b578149805612359848023312035670, color 0x4821806597ab73954a2a13570574867a5984167230132415830, color 0xa4b6267b917a3548754ab6759105864128a5698110223056270, exclude, exclude, color 0x5397a13664146b7a925945782689747ab4623ab020153243650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3bb190498552a428b28536983a6b0654876489a7510132926130, (packedPaletteRows 14 0x2b1009820ac023500ae420314098422c1216084903028093b401d900ec08)) [(0x1b07836aa6967958623410794537a07548698b152942132514830, (packedPaletteRows 16 0xbe005620070115480ba205d042e8111300791024422a1215084682404111a0847030))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x972a3ab75ba15486234967b4128058961439b57a6710423013520, (packedPaletteRows 10 0x27010f4807a0404412e09030422818432019810cc02)) [(0x1873756ab432a9ab9214a669527038765489631b5620154014320, (packedPaletteRows 20 0xbc400e022290114408a08450212804f30099083c481e220110478814c242e1093030980a23202d810ec02)), (0x1384ab97b572409470a28554a890754868ab91546023113537120, (packedPaletteRows 15 0x15100e8051202a8a054482a2097090b842141226060f0126680332019810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0399346478619a82a70b6ab274a6098265ba456118238024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x437743986b8ba8a6351a17b50567a2286a54756120413023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a8654795230b2599076b3356a70674858a941524034112b26130, (packedPaletteRows 14 0x1f10178207a4015102a821321069015c482220530148809432021810ec02)) [(0xa6089776924034b5120458b7815056487513786b4b23113537620, (packedPaletteRows 16 0xae0056202b0415808ac025600ae811314098904c4426211310498811412259010c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x394640b8026589bb308948ab950576196a385a6221143513240, color 0x13059775640859690847a2450654874867195a9223113837620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa32195686727b90b82579b6505748681695b7b8203113539120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa585640a39a143b84778b25146987075486269a49210221716a30, (packedPaletteRows 11 0x1e202b04158046a801d2016880b40889015c480e120f012)) [(0xb69572a03ab143463853b471a3567075486249688410221715230, (packedPaletteRows 13 0x13a00bc805e082f01178046a404c8826420f12078812c242a090b012)), (0x2b38640a5b6173435785b231a6384075486769a49510221416730, (packedPaletteRows 9 0x5808ba805d1022821540879014424220611012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb98349354b3866571246793586b960757925ba2110224084130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46720358ab327991ab3a9186176ba65878796a525680213023410, (packedPaletteRows 13 0x9a004c8026201304098044c0135201e440110428245c112e0287012)) [(0x3594627828a79a496118549aab40754868547923b610213035710, (packedPaletteRows 8 0x3c10354016900d140688404411a2045090)), (0x9a7123493ab476854b13ba92b890754866b9a7145420123013720, (packedPaletteRows 10 0x2304138046c0155101a804f22069010441120911030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x79422869a76b034a7041ab5b4a0576a53612756113253031240, exclude, exclude, exclude, exclude, exclude, color 0x379276849569456281a34a950458a958a432686110273023710, exclude, exclude, exclude, exclude, color 0x46a8081bb3a23473472699b4076485a65b4185b120123836120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5647893b3102b437245089a1b490654879ba86417823162915630, (packedPaletteRows 9 0xb8080c022e00a2a011120888454120a0605012)) [(0x9526026761844b838791ba3a48774a9b3b73a924a310231059280, (packedPaletteRows 12 0x9c042d1016820b4085a0124882e4041104b88134241a1083042)), (0x18940736b74843752514a658ba635b7a8a6782536920132a12740, (packedPaletteRows 9 0x38081c01054002601322099084c80822097090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x458a3679374674a894215426a69805783152629021153018a40, exclude, color 0x7610579ab43762a4b75549a79845a0364825989021162512670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8456079ba654354676831aa3b292a953414935b2b710821081560, (packedPaletteRows 14 0x2710118082c02460092900f4104a04544202208f09068243c0c1e028f012)) [(0x38560768aa7497481483927532942936a2493657b910521051680, (packedPaletteRows 14 0xf040d4808a2045020a805322059085450022083090484254122a0843012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38279b120a8798245309aa837990583759a7856142154034120, exclude, exclude, color 0x38568492795954ba7b11853bb098a4a7b3248240123120a8910, color 0x28418a755b95639761498a7464097b7649285b9130223043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6382a4178295a0957601598a746a805768951267a713243031240,
    color 0x3591042897660774633809957a40654878a27654a821132412630,
    color 0x05a7943641986a9385345087a8295278596682796512134024130,
    color 0x82665237a944953a485a8126178a343a771534699300112062480,
    color 0x0385a479471860a9132a769869a7386909258a746511234024310,
    color 0x7329810a635293a468637989a7605647816859a24a50112725130,
    color 0x295539848a467546317a65763280763484168392a810221073450,
    color 0x42689583687337a99a7134a394750748671546981a02112026530,
    color 0x802a436975a5709648290a6331476605487782a5a914132512830,
    color 0x3869420897527aa479a36575369605487182a7495a01132416830,
    color 0x174609374a628a2852a69798521a3579887a94316530154014320,
    color 0x127a0873630a92644a095384937056487a9571426856112425130,
    color 0x2930a4685786a343a98045379a574750486852790611221715230,
    color 0x932786a4758a7051a30461398946054874a657383412213026510,
    color 0x218403a59a31546579986237628a97563489367a5670421013420,
    color 0x187567a38a1094a845019323795065487596247aa032261421630,
    color 0x269307a5969835747481564a735589a438154239a410221061270,
    color 0x431657a7269228a33804598a49550648779641a29201132584630,
    color 0x7a680752538a24249889a126926a7469a37473653910115065420,
    color 0x2a723145436987a96863a0578579267a81798a625604113023140,
    color 0x7268068595339749a326918754653a78487a3925a410112025360,
    color 0x577a0538896216643947a5a489796a34863492814810251013650,
    color 0x3694075648794378218456a293479a65365821a95810231021740,
    color 0x7281065789a4694a13a528485910574862a47859a430132912730,
    color 0x0835946a7261867a43a7859348757048679a8642a410132529130,
    color 0x2405836974969271735a8683297a8732937694a25610416023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2128 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2128] treecertify1060_2128 (by decide +kernel)

private def treecertify1060_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3167a2894b08a6a9645403792b8b9a4b09a95b366012315235140, (packedPaletteRows 16 0x7d002e040f010948079103c808a240b11028845c4116121704476202304198108a10)) [(0x84a935b6750b92297a350b4a16a469310a7b2a696012345135240, (packedPaletteRows 12 0x8e0046802308118208c0846021e900522038093b1019810ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4170967a9847638350841a293a5780396359750212561231640, exclude, color 0x31b94ab75850796a5a4912ba79235067625a320012341631540, exclude, color 0x49a7b53a9076ba505142b37238641059725b68031241b642a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0299b5a7468a327326167ab509b4530b4a7b59636512516034210, (packedPaletteRows 16 0x8c20451006820540288a0441422091104488210c0c258810c1086011a88214208a02)) [(0x325a4b76590a49879560358b7a465706919873249612113043250, (packedPaletteRows 16 0x8c1015402a6011220a9015c502e2417104b88134241a0603012a6204300914416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5369a764b23a9a475854a1374b6407b921a4617012153036250, exclude, exclude, exclude, color 0x32657064554928b74735689987a9046972a3110012113436250, exclude, exclude, exclude, color 0x93560578114967b9840712a855a309354b976b7212634042310, exclude, exclude, color 0x38846970274579290453b6a465b098193258775216113083240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x364b82a179178549639b7548a53b6089681596a25602134042130, (packedPaletteRows 12 0xbd0056020aa00d48029805c882e404510808223b10118054a20)) [(0x3b95a247178169a465482639962a7065767391a57802143032140, (packedPaletteRows 18 0x2f800ba003c105d402e9017440ba085d022e805114028814412020891042a8182b022d4416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa796436ba2549b89a530297b4a056716257385b413112027640, exclude, color 0x75184294603489a7b2935a4a6b49b739a276b65102315032140, exclude, color 0x5a8429b74075a46369b2529746964a613a294ba103215053170, exclude, exclude, color 0x6481729851390295369585a36805679576821a7342174014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a564273894918b8384a67099764570a55289a611613221053240, (packedPaletteRows 16 0xae0055200e821540869102c80a6210f044b8181c04ad8816c10b6045b00a94216a02)) [(0x7246b98557039ab940a3b916a954880b5351a2781612341035240, (packedPaletteRows 11 0x3e801f020f8082a2034c01a40531049881240c298214a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x237580499741ab40b736969a75ab0595632ba16413221053240, exclude, exclude, exclude, color 0x21746456a85939898372aa3587570638276457a014312026410, color 0x21745a9b69b8176382a453b9765670642b1899a031432042130, exclude, color 0x04532b65a692ab58146091675397b5a76b94384712314037210, exclude, exclude, color 0x5967048433087912a63189482b91756069245ab131224065730, exclude, exclude, exclude, exclude, color 0x088749b4a50613b2a9475a578b576024a5b18761314320a2130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x493b11a7a485764838792b4a2a849067557289166502163032140, (packedPaletteRows 15 0x4f002f4013480b9805c8816404b102382844110e060101438095b020d8052a10)) [(0x23a14a5b68b1936878692b3a459380675892a1645601452042130, (packedPaletteRows 23 0x3e040e90174407a080c881e421120298903c442a2115104784824122e0897042781804051e024ec0876011a8821420ea02)), (0x432a71a8655b965728463b9ab9758067581639277503112023140, (packedPaletteRows 15 0x26801304098083a044500a64415202b8842c108a060101486084b022d4416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b63ba743791537692b8ab4a3707658527ab456101452042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x684ba5391529013b8243260789589b606759b84a7012134a45130, (packedPaletteRows 14 0x1b80159006c1045202e4215140a89054422a20850482821240c1da00ec08)) [(0x4a3b2a9815560168953982074a87239067594b867012134642130, (packedPaletteRows 15 0x2e10130415480aa2055022a8057220b908144096090b04238185b102d820ec08)), (0x0489b537162751792a647a950b3294a80b2a28935613145023140, (packedPaletteRows 16 0xbc805d402a8057300690834442e2117102682844111a060d01468094310218210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3744862ba2960b89a093486a719401579873a65112376031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa4648757b2713107b6329548356bb1a759a089b015840206142, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42368061a91954b8a938b4067642a056791b87325752173032140, (packedPaletteRows 13 0x9820aa403d022e440d20288a0444222209509038184c04a9a014c02)) [(0x6833182a95b1404a97a93b5857b680567247b9a67902174642130, (packedPaletteRows 18 0x2f080d8205c0445202a821140219801c880a4057140188154242e0889030a80a14048d8806c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x054a837964980368a786585293765061a2574b7232114042130, color 0x24358978ab46056953b746784976a8397821606101223153240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x84240787596651b0958b497632a906328615756131245023140, exclude, color 0x7328747160935ba8b4a26a26350675b4a51876b501234824130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793614a8a5206b8742b908a6398570697b8729155651234024130, (packedPaletteRows 13 0x178021a804d2012820330069010c480e2109090282424048da006c10)) [(0x128b301a8707b86942385a6b9547376a0a964b275634552024130, (packedPaletteRows 9 0x38401c014d022a804911098245b10218110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0538649472a1098342a789b79836ab70897b665121634024130, color 0x314459b83a9216770b539482874686b76185256021573023140, exclude, exclude, exclude, color 0x2179137a88665302549ab754938ab649a6b2856034912024130, exclude, color 0x5a0217a7347839542659a3659a605819428678a032114642130, exclude, exclude, exclude, exclude, color 0x2869154b1701b8049a326a563808ab49a861556334952024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b2a24860a4984b847a06b37a4580675b5681325672113032140, (packedPaletteRows 15 0x1f00270413220b9014c48222215104a881341226061101496204b0425810ac02)) [(0x0b4a398a491863b72837b60a975a3706515782a45612854042130, (packedPaletteRows 10 0x2f8017480ba2015042e8117402691014841a240f044))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8643027203593679576b4479b8a970751b89356112845031240, exclude, exclude, color 0x2a56389980457960375861a64547a9398a274741012231a3250, exclude, exclude, color 0x164a3379056284796b81a78b450675b528a638b202143513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04b894918936528697a0b67293706515782a456312854042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96ab14708ab38227683847a1094ab9605767269b5012341931240, (packedPaletteRows 7 0x35202a4407210a9015c502e0887012)) [(0x783624989ba0631a76b8a90714497ab05766b7925b12341012340, (packedPaletteRows 13 0x7a002a80452022880940829801c80ae2205108a8225410ae0617014)), (0x35a42978641024975a45870a9176938057689653ba12331016240, (packedPaletteRows 7 0x2d20168105300a90114480a2049030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2638168494930ab79079a2494b7a05767238bb7813261021340, exclude, color 0x95603a7b828944a52347a8109a5497657865287012331251640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52964a7361870a76908b52173b890567852b99a412341015640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83b77a59469083ab510248b5a728b10595973421651321a024380, (packedPaletteRows 7 0x460826881720278a03c421e2093048)) [(0x36ba2976ab07a476185048361a456805b1234ab79b14223013260, (packedPaletteRows 9 0xb8105a085cc01e440b2105848441116060b012)), (0xa47b24b0976308162530a8149787b0675b853a265712314634210, (packedPaletteRows 9 0x15a00ac2056080aa0134804a013c809a0917012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x95724368a43621a955716a86a7a7842780b1336010253410254, color 0x02a957456b489653852640a92580374713a696a132416032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138460b7a6498527547ba4089543608a6b8561235623112023140, (packedPaletteRows 10 0x2f00554809a04344826210f09078285c109e028f012)) [(0x2598814046b52a7a533a7596a485769041974b320703112324150, (packedPaletteRows 13 0x178402c105d102a810f22088a0444822220d10488815c142e090d044)), (0x7538851046034791a42b9586a48266a941b74623b902315235180, (packedPaletteRows 10 0x1f400f8207c04550216805322088905412020885030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53770856bb96123460648318b1944a0747259961215230375b0, color 0x6b135974a702429b6861aab62950671756a828a932153013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x194a60738331b7982b45970373ab50576a5614985624162024130, (packedPaletteRows 9 0x114809a045c881a240d108a88154108a0605012)) [(0x0b67159487a72318348b0a5949a3b9b077845a125621592024130, (packedPaletteRows 11 0xd402e9007410ba0134c01a440721069011c240e0a15044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb839268921765b124973a08785b46547a198656031452042130, exclude, color 0x1a94857b9403764045a6965b97069779621b356232113032140, exclude, color 0x384797a75a85b204356899563b087b619845756124192024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36877a951980a51820365a4b487350b67b4156785621432042130, (packedPaletteRows 11 0x1e082f004d4806a045d00ae4043140789014242e0845012)) [(0x1385b29608577368402968ab67ba4a0b7297a1355642113032140, (packedPaletteRows 10 0x269007410b9803c88124211202b88124241a0909030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x387a5466498a73420b4a53698325a715a26b856012516032140, color 0xb78656b07369a47a94b3716564589032a7485431012231a5260, color 0x124567a085a628503b674a7634b06a398a12556843112023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39775b690a5192034a5b648a3506a764ba17956121432042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x26175382a59031a7896740858496507a9498357a5a13421046320,
    color 0x964273588970163517083a4526427a9a087a84595611235024130,
    color 0x1938a576566754a9383082a4957842a8724a71364602119032150,
    color 0x038827497646925a76a31405794a898062971a3865112a3031240,
    color 0x283a491864785037950a17689576407a51a672395641223031240,
    color 0x067782459881a7563659a1045a384a097241a3684913221063250,
    color 0x372979a5a9a885174038267a685340895241a6595611432042130,
    color 0x69355287847460a74630a61598291a50984a74324811223031760,
    color 0x80a04319781938961a2469056572a5067249a758a731224654130,
    color 0x479008375626093a12a96458a7451347095281a78a61532124360,
    color 0x08249a943a70457828537649a76497580639821a5611352032140,
    color 0x0a5628379539608734437a1859759a86570289a6a411224061230,
    color 0x039736a86825908147a87513494564970594a2867a12513043210,
    color 0x28671574463a90965838651a594a6a974843a2577001223134260,
    color 0x8a75697056412394102a8476479a835a9a2483959601832125370,
    color 0xa006395a723094784762158a58a49876021836a96513241921340,
    color 0x139492657860a76530276854857a4089a2a857395642113032140,
    color 0x800a2738364870536964a31598962a37560476a2a512114942730,
    color 0x839a092479a045456a286714397865670365278a6712113032540,
    color 0x43965271a634567853a39584178a980a725984716901224081230,
    color 0x947962548a0768874036971a357a4a058281a3955613221013240,
    color 0x1263298a7530875130a476599563a0698a8915625641482042130,
    color 0x698276987541a413483a52073a298289617a52695601534042130,
    color 0x650a43a798278469203a89474796a750632871655613152023140,
    color 0x891094a69a5365a737456908738a6087a41765825624112024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2180 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2180] treecertify1060_2180 (by decide +kernel)

private def treecertify1060_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3297650945a076b782160839958b20876456358b8a12113b35720, (packedPaletteRows 12 0x3c1025202a880f202a8a05414260915044a8214b10118108a20)) [(0x5638424a453b2079b51a7983a7b89087654985abba12113034520, (packedPaletteRows 16 0x6e0006011aa00d4406a0835021a804530089104c808a2405108382104051d810ca20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x570a8924527abb63463b5099426336483b69489012115435120, exclude, color 0x6499b208b1a05b8a9a7b6a36890574682768970312132862130, exclude, exclude, exclude, color 0x09762ab458a30b32649b7a46527946503b79665512113034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x91b6378545083a548124a96ba26b1365885942b3b601229039510 (packedPaletteRows 18 0x2b010f500aa0434c01a440d20278a03c481e220f10878812421020a0ec4076043b008d440ea02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x16a8327a309869ba89a3784b977546274b1a856402112042130, exclude, exclude, color 0x799483a672a64a37b34290848a6954762678a06101231821730, exclude, color 0x148667445783a23a9984bb782996ba3a6b127a9002113236140, color 0x9456a1945361b3779048667a513675256ab93ba001224734210, color 0xa7b12960ba5965735819a456b17564542a37663102332042710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x653a41797a90843865248039b6107845685916a74a21123037520, (packedPaletteRows 14 0x1b080b4802a085d022a6015220a9084c12260885030b6201b00914408a02)) [(0x608b9a45463a97974127805375184950a153a8495021223138470, (packedPaletteRows 16 0x6d001e101b040d8046c0155402e6017220b9085c80aa2411084280953100d804ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x038a9684586a595b42950485b36479033469aba121221031650, color 0x9a476393b089a8a35458027561b9366382b7920121254146350, color 0x9423aa5b55894a643680983b058467648b9a11b213112062530, exclude, color 0x405a679587a6a3824806b7619316871837649803212241493a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5246b76945301894a750468394507a6981987563b621321037240, (packedPaletteRows 14 0x23010b804aa081500aa420f10818815414260615012a6205302218054a02)) [(0x3261874545903a64876049a49650986755789b63b521123038240, (packedPaletteRows 11 0x56022a810540219800c80a6280f108b6205b0229804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x926a84145743b6b37490a8b971769813876a2ba021123038640, exclude, color 0xb761558ab5047463485892b62847966a8731294021123063750, exclude, exclude, exclude, color 0x679381a4510b602b548348952a46899864ba3ab521321039650, exclude, exclude, exclude, exclude, color 0x64570614bab169a38053875125a876a3587647b821324034210, color 0x053629559709878163a876a1a4756043278a96a112342032510, color 0x256084673a9b53b4759967b41765808b3721659041223136240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62b7453b8516b26a39a72493a14076485a97145b4501132027630, (packedPaletteRows 14 0x1b00514802a012cc016240b108982454108e060101486044300a14410a02)) [(0xa1b362a4450773b1837654578b49576b0b24856a648122a03a210, (packedPaletteRows 14 0x2700834401a041c80a620890849822440c22029701296044b00994412a02)), (0xa529647b3813b8a68b3a247b68407548625a41676401152027530, (packedPaletteRows 14 0x274015808ac02254026601322089084c8086090101488094b02258050a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x423396a58759a2807849587926a659838453665102114034120, exclude, exclude, color 0x28778a4ab6949676ab2134ba056478962b814b4301132028730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2357974463484ba9b83a8916168597798a215ba001223137240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3785173b4520188ba4a640b5b4a9505a649695a89a212310263b0, (packedPaletteRows 13 0x78203c0225201e880f4107a043d00a24403120188114140a0908c08)) [(0xb4370a8b1a9851a4833b5706852636025782654a5612164042130, (packedPaletteRows 15 0x4e102f0417808bc024d1012820f22039084c50260a1304898224c10a5a00ec08))] [exclude, color 0x6792a37a816895435a0b754a97075486b28a945012132612830, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x42653a674108797416b78a2ab7428ab431b498a021331026370, color 0x732a087870942b52a9654a74565a62702935161163113053240, color 0x37a802a561859956b390aab836065478298abb9612132012530, exclude, exclude, exclude, exclude, color 0x3175b4590a17ab8235a89b4832584670a97b489021231425730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a5318456879ba869407169727906a2358764a9721334025310, (packedPaletteRows 14 0xa804b300b8902c4416210b10478420c12220611014b6805b10298116c02)) [(0x375a04189a1029ba8475b96987527b58048953725621334024310, (packedPaletteRows 10 0x1e900d408a90854809a21130841824440c2d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x04398963b21657a658039a58398ab9029258b561241a4024130, exclude, exclude, exclude, exclude, color 0x0946725a5872986940b7518639065a423869556131824034210, exclude, exclude, exclude, exclude, exclude, color 0x7432579461950ab54a292b638015765397a6b6b061324134720, color 0x0a7547946566a94a30b392b4260587a796125b3121331027640, exclude, color 0xa60286bb501163a907558173705a8b27359a48b431224734210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273a1b49805769ba9a6037b58610895a4374529b5641223034210, (packedPaletteRows 11 0x5e0206a00f4807a044c842a4051140189044142e0911042)) [(0x267b544593081846396b4a7481a859610a9382b50601223135240, (packedPaletteRows 15 0x56009a880d4086a015c882a404b108a88144211e0907030880a3b102d810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x69a3145138082a60489655978a06577826493a7251324034210, exclude, color 0x16b92a858a773650a1b8a39b058467267ba9547302132512630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19692568ba5735b9706a8b31056478275ba91ba302132712530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05872514ba1648a3b7973b04748a338045a4a9786921992032510, (packedPaletteRows 6 0x2b040b480891014442e1083048)) [(0x0787354a6b5631a45929b07893874b86a0446b8a1921192082570, (packedPaletteRows 12 0xac105e011a900b440398024808e240511038821c4096088b042)), (0x0a28154b7b465a53a23859069476b870a2bb638a6921991081250, (packedPaletteRows 9 0x35003a0855020e420310238282411120847014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x68043a75b70184b85a0b297564b90a653a9569a121332562380, exclude, exclude, color 0x0698543137943b9386107a4b867609345478989212551061520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a50256b45148067a18b67a2b830846757914ab39a21321735420, (packedPaletteRows 8 0x3d0036081290112105901440c020291012)) [(0x718a609545398aa472243709b8508467553691489521321031a20, (packedPaletteRows 9 0xd9007c0134c022440d140689034441a2107048)), (0xa16892a7460491871b74b63a58b360578b97a4822b31224036910, (packedPaletteRows 10 0x30815804ba014cc01a405312058844c41020a0b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x087b946ab43609a522935a73ab67b45057a9656121321031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a56047846356b9a78a943984b617658089372a6ba01223137240, (packedPaletteRows 10 0x1740154809a0404c016440b21059010c41260903044)) [(0x27941068a987b9130a746265b9a37ab094823b955631552024310, (packedPaletteRows 13 0x178201a803d201e8109402b9100c5006210708488284412220897030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x04283a5798959a83890b7a6b7297b80527b5a65114234024130, exclude, exclude, color 0x975854a45378a69a943a462117869523971a662001223135740, color 0x67043979484563582944268a57681028b5a76a9101223153740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81a391746502b94b87a945b170a594b378542a7021332428310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8354294609a1b3a569ba487a4681685709286b35a501223136240, (packedPaletteRows 6 0x2340178207c041d041e810f108)) [(0x93a4594508a1836479564ab24a91586706a87b322701223135840, (packedPaletteRows 14 0x2704178089c0236008e82174086a0144881e220b10858815c121a084f030)), (0x93a4b54605918ab46a82432b4681685705286a3b7801223136540, (packedPaletteRows 8 0x9d004e082701138049c012d00ae2817104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x38047a56879565983049248547561a7935a4226101223143780, exclude, color 0x5b6059a702483423679856b935a98510756a42a112732076130, color 0xa98264563a43948470a74891051678127a58386501223135240, exclude, color 0x29646031758747805a38476567859439a5246a5101223436210, exclude, exclude, exclude, exclude, color 0x08417385992a57a3608a5784470825691527456231661041230, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x02479a95a857a496488530623217943650986a376511728031420,
    color 0x8736472a455061a28628753939a48a694964187a1501125034620,
    color 0x0276564745738039855649a74a99286508a91263a811123034270,
    color 0x5a7769244593413a963a64846a520568762917a51801123037240,
    color 0xa35230859658474669740576a92093768417829387122140a3150,
    color 0x21a75941456793a6368a94549718056a7a7392456801223035210,
    color 0x015842899773a5a93684a0973497667a503a31855621241031240,
    color 0x324568074516a9976a9248a2853701685596a4738a01324135620,
    color 0x36a6297545a0167854a039749180546788239a579811223034210,
    color 0x47930162384a8a6508a67997a86a2980515687235621351031240,
    color 0x23493687655a01785a94a023a4798805476524980711231624530,
    color 0x093662474617388a59a5809235a78a50354a91679521124034620,
    color 0x377426a0461849a56885a46a845801567925a7365901223137240,
    color 0x296816804575a3943a47988469a90a685753a2165a01223136240,
    color 0x435209619845a573876a043a97170856267582a91621134042530,
    color 0x2660a445193794a53a5847a549887160953792a67801223136240,
    share 0x5649278583302aa56b67805474a3b08674947963ba12112047150 (packedPaletteRows 0 0x0),
    color 0x28a57918451640921436759a83965a6785a762346701324038210,
    color 0x9685703a5469822a760594182873856074371956a712134014320,
    color 0x369770a2a505488581543a549326897a0438a6172912261017650,
    color 0x72831a6945a79815394867a5148240a95694725a5601326034210,
    color 0x741a5658806226594a7013a137407845665294a89832132017530,
    color 0x653a71784620926823a49513a95075486a9456175481132027830,
    color 0x7426a8461950a3593894a798457671580529a7368501223136240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2192 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2192] treecertify1060_2192 (by decide +kernel)

private def treecertify1060_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0799356a741269b35723b90665b488a065742b755641132024130, (packedPaletteRows 14 0x2f0411804aa403d02264413202388444412a121108428184405219012c08)) [(0x094385a69175b3a874130a96b3896476508269875621241021430, (packedPaletteRows 11 0x56082f010f44089801c881e281710878241410a98814c08)), (0x4697354a7825b8985b019673832761a6408b48955621739021430, (packedPaletteRows 15 0x2610130407500aa4035009e4041110a8480c210a0885042b8094b202d8806c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa4196829780255ab508325394a087a9438b7a7b172312034150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x026748b4aa8b337465102953b749082727b4a56831551021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096750923ab724836570b8a934b29187503a5b644921416365120, (packedPaletteRows 13 0x178409a404d0096600f20288902c420a1207048b822340c299016c08)) [(0x0b78725946a68359453a670163149180a292a9483921417087260, (packedPaletteRows 12 0xbe0056102ea013480ba205d042e8117402490854502a090ac10))] [exclude, exclude, color 0x07a384b831b672496053a4765885940b9475856231192024130, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x567a5974206839680367524439a78a493489ab9221115085170, exclude, color 0x217a4665a8063786821ba48572395874b38a754031241021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0948287b3436b9845b15026a89635574203a564b7921119352480, (packedPaletteRows 7 0x6802f10134809a015480ae1087042)) [(0x0b6835a53446809428153b962aab92748a08a7b47921115025860, (packedPaletteRows 8 0xba401cc01a440714038901c420e2089048)), (0x0a98546b47863043b765b73a28397278390753491921115025460, (packedPaletteRows 11 0x5e202aa0114406a08550092440d090b842441222084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2a57644b770239a3748659268536594a859a3b5031112026170, exclude, exclude, exclude, color 0x0584759388590a4396ba4787836732b0b39a53922111a062180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298a039b711026a318327a896985a78a9504a5965641634024130, (packedPaletteRows 9 0x178802c1016020b009748089015c242e1083044)) [(0x09b38b6347a83727a918590375a39490827689ba5621551021430, (packedPaletteRows 13 0x17a00ac2035008a4417210a8a04448222109104184824111a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9243756740568517b82797819336059485643ab102812932610, exclude, exclude, exclude, exclude, exclude, color 0x077aa2915279a262b049569b2a84970636ab756431163034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b29456491aa5934853079237a822975ba8275b5631184024130, (packedPaletteRows 11 0x5e802b04018046a404500ae6015220988434241a1089012)) [(0x08627939451bb57848a9075337ba9295a0ba45725631184024130, (packedPaletteRows 12 0xbc103d40228111402698034881a420d20248883c410a0895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x76b5861453797431a075b9b74a065842a23b95a201321431670, color 0x439392256b75880b6a452a8563795863648b956021114034120, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a735b64b892958280573b89657548b99842b56431112024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60a09a645a7039248469253727b5618764073b9ab521513438120, (packedPaletteRows 13 0x78209a8045042a44112107901444426211310488481412160851012)) [(0x937080640b72a7956382954b2564918765059b67b621413538120, (packedPaletteRows 9 0x158209c021d100e8051300a910544822210d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6828745aba3653567248b745621786504356a9b021413037120, exclude, exclude, exclude, exclude, exclude, color 0x48094a57652a3982ab30486b7908563768ba9b9321114634120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x41365b83962a7398278023a49ba796827b6b4a655601a14024130, (packedPaletteRows 6 0x1f010f4408a0834881e420f202)) [(0x413b5873942a9387257023ab89a859b287597a545601a14024130, (packedPaletteRows 9 0x17a006a4035101a820d4086a0134881a420d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x71a6458967a036897443910a56864057198349825221223031760,
    color 0x023989764a158a79a87529033a762a205768459a5641134024130,
    color 0x942a86757870155616740938639480486953596a8a21321034270,
    color 0x3941738a872865a920a954738956a4a7958725965601132024130,
    color 0x0a398676785249364a15783a097a1484801765649421235051230,
    color 0x3a250941454076896381a6977a658978a20687a55621431021430,
    color 0x0787345a51826036243698a5695a79a76104a2575611234024130,
    color 0x0195397478a6a395326a75086a892840159278945641237024130,
    color 0x3885a67625147057490931278a9643a7054966544a21132082530,
    color 0x3592647a71093a84391096837aa35780925475625621641021430,
    color 0x03873659541957a26884a7036a948740869489255621132024130,
    color 0x84a235763a909518708349a6273a60a9125496725611754024130,
    color 0x726489a50a85931220384975a946338041a4a3965611625034120,
    color 0x03798a4718a697533a527908658a282057629a545641134024130,
    color 0x788243695a1769a398392704a66a972a78524a585601134024130,
    color 0x4763062798942aa6831a398205958809a37357645821114047620,
    color 0x128743595838a66a2776a195a3692798602259785601441021430,
    color 0x87247a59350623846a13879545918a8927036754591231606a210,
    color 0x198246aa8787931834a70926673597a9165249a85601234024130,
    share 0x348906b5a01968579376a48b5a847478650794b5b512223034210 (packedPaletteRows 0 0x0),
    color 0x13768984608aa715025936783a7428907142975a5641236024130,
    color 0x8267a97a1065a359085734a6359827a0692286795641134024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2306 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2306] treecertify1060_2306 (by decide +kernel)

private def treecertify1060_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa49315b67b9b6883570478293b782952576b86455620114042130, (packedPaletteRows 12 0xae0056202b0815820ac0856020e600310228420414260893042)) [(0x3985b478b224a971420716345a197a849b8a36796a20513053210, (packedPaletteRows 12 0x3c405d402e6017120b8880c422e20410502822332019880cc08))] [exclude, color 0x7128ab6983074b576950b6848579078aab95756431316032140, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x21465838a588714706a35494937296a8a761256031275023140, color 0x17a627983038b4b89468297a2936264a8417b5639011b042130, color 0x72a41861702b945394568ab953a88517a5b6256130642023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2b7142426038a89b6b39567689b4379891a5872564011a032140, (packedPaletteRows 14 0x2b10158202a043cc0224413202b84804142e0297012b6402b10158116c02)) [(0x734a861b1519ba6893089645239b6495a9a2658b5620138042130, (packedPaletteRows 16 0x7e003e201f080f8207c043e008e821522028845c21020a0304256405b10118108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x091425276358068797865a9587759082467a956134312032410, color 0x2043877a95760566753a49b561a69b49352b1b6103224143270, color 0xa754a5698202674047598843965476179a64298330112625130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x125943ab9762897b03478ab6a8b7483a937981525640112023140, (packedPaletteRows 15 0x5e202b010d440aa041c809a2811084082834121a088d04256402b04158114c02)) [(0x3179a46856409879025a347669872b76828375a95641213023140, (packedPaletteRows 16 0x3c405540068045202a89004442a211708448245c11020294c80b6205b04298116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x14a63579b0b922872956b925baa374836714a56340116043120, color 0x4827376a195780348697229548956a683a92556150147023140, exclude, exclude, color 0x2730a56539024783a7985a98358a7018569a256441912023140, exclude, color 0x298a75537846903a624975826a76154a5916896110324035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3104203a78605885a77835924646753b5705769a9a21412642180, (packedPaletteRows 7 0x1e200f0415480891054211a0897014)) [(0x2b8778538506736a391349ab589b348574646297a410221061230, (packedPaletteRows 10 0x270117500ba204d0212404f12018883c42061201050)), (0x08976ab42635941847742a05b3b97582708a89765631513032140, (packedPaletteRows 11 0x5e0222a009480ba0434c026441321068a034481a2115042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13a658427049aa9477946587549395738526a56230112032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1272374436b7a99a5609b6a547a858762659a1235640113023140, (packedPaletteRows 11 0x5e100ea01322079015c50221081050b82444112e0851014)) [(0x013573a436927b8a26a927054b65ab70627869535641518023140, (packedPaletteRows 13 0x118209a20550406804f120788454242e108d0489822440c2a0295012)), (0x0a8b7464256439ba98382406a7928270b1382a795671613032140, (packedPaletteRows 7 0x552006804f300b89034121a0847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x783864425049b63b5b27659983a76825b698356110412032410, exclude, exclude, exclude, color 0x195678425096aa7358a467932887357a291b356240116032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7562683ba854393410746951437a64734853a62b710812052810, (packedPaletteRows 8 0xad004e080aa00f4807a014c88262401050)) [(0x3b56a5774305699a43480b358174a68472743681182b112027650, (packedPaletteRows 16 0xc204e080f0115500ba2045022e805530099105444222115102684204110a0853030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8157b84a836694136794876398a39021436759b02471202a180, color 0x865237a174381364b0643957b5865ba77b658ba120123057120, color 0x12837a4360ab89764652a82ab4a7686b8917356740113023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x738209a65ab6197840893b2aa364793072873ba6564121b023140, (packedPaletteRows 7 0x3e202b010921048483421260889030)) [(0x1958617348b32648034657a175396a68b87634524920512027810, (packedPaletteRows 10 0x701134809a083d02268057140384204142e0917042)), (0x134794a69ba3b53803895a72749b8845b28a51945620112024130, (packedPaletteRows 11 0x5e080e9007408b9104c481e210d090684204142a0915044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a56786947a9743517246486953a69148329a8a031512052370, exclude, exclude, color 0x39648785ab529460b25348154629a649849a667110523013a20, exclude, exclude, color 0x148669b922b590254b7837684b5476852b149a4330112086130, exclude, exclude, exclude, exclude, color 0x214b71ba99873057384263b678687b872561a56430162024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b59a76434597218076a458395ab786121b382a92a10423036150, (packedPaletteRows 12 0x3c2036021b0057440ba084d0216600b220a8900c40a21081050)) [(0x2984b69417083b15038a1569584797654695b237a510223734210, (packedPaletteRows 10 0x1b0057500891004841a4057140b8885c421e1083048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a7271b7a64582a31548a078943b418948926931203360612a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x298a67457a613a4a15031894764657985395724a8510223039210,
    color 0x27856a8394a0291743397852843766a34951324a4a01512058170,
    color 0x01774096295a48963620a894456738705938a527a821312537140,
    color 0x502a99828645936716432708873166475718569a4a30112752930,
    color 0x83952877144671a745045639a292a486597329585a10123063140,
    color 0x1248897a9303516743a762987582447a59261a745630169042130,
    color 0x23a595773984167a014638a9a97854a7556842976810223043210,
    color 0x17a292483048a53608672594692579653835916a5647118032140,
    color 0x23365a9815a7439a5708671a937496549859a2646510221041230,
    color 0x926853987a0692a528430a168746525793167a457a10413543280,
    color 0x19784359a40476652726a354372892789a359127568011a023140,
    color 0x1a96648a783a3547047a938278534547682671954920112026130,
    color 0x36a825755941471901a964859a38686376294a73741022503a210,
    color 0x3297a58406977a49a45027864576386a921a68436910312832170,
    share 0x7a4b349a899527b4825982b40623b866387576438610115053120 (packedPaletteRows 0 0x0),
    color 0x0798234a948591561a63857109564456a321a5747410223683290,
    color 0x143927442a6390a86985a6747a68487a9972a6835601312032140,
    color 0x852737864a796465039518245649a4586923465aa810213023710,
    color 0x75a883427642925701296384169a56475548719a493011205a730,
    color 0x435829a536a864970981647a957417645a2645938710223035210,
    color 0x8216a27593a469750538746a384277689a1768525640115032140,
    color 0x6a258428a547784a04279635837499768379518a5610312032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2308 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2308] treecertify1060_2308 (by decide +kernel)

private def treecertify1060_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x34950372a79428874210a6543b657754809ab968b821613065210, (packedPaletteRows 13 0x78803c100d04128109402891054408a1093048a8210c0c1e0292c80)) [(0x3265987759a072b84317460839654046a854356a8921113045270, (packedPaletteRows 17 0x7880ac205e080a901544099805c8826281712098824c40aa0917030180933202d8816c10)), (0xa74325817b093145679b670843897b0698a689b55613154042130, (packedPaletteRows 15 0x57002b1015840ac1015401e8045300990814440a208510268214c0c099004c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072964ab5638a98715150826ab6298407438275a5641375024310, (packedPaletteRows 13 0x178801a083d021a601122099011c501a208d10218485c21060a14c40)) [(0x0432897651a96597841b0725b74783b0632516895641235021340, (packedPaletteRows 14 0x2b08115004a405510264415140888854142a090f044a8210c05299014c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5943292a2640463791a56b1018476b368a947b105253163250, exclude, exclude, exclude, exclude, color 0x84a4653189570573823198a7520a9567297a569163241021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4355947892a072ba23860a977a80a864568945311621113035420, (packedPaletteRows 12 0x4c403500a66013120988234409a085703056403b102d8216c02)) [(0x08549473492738a6126a0597b7a78a60469a23585631215024310, (packedPaletteRows 15 0x452006821140899802480a62413104384214121a0843030b6405b102d8214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a364815990627671583987a297684382495656021573034210, exclude, color 0xb85524a340b683476098a4a607682528673a116721113053240, exclude, color 0x01493665a3965a775840987a480376729548a56231219024310, exclude, exclude, exclude, exclude, color 0x4870b6597099a876954a3a96657280235a87116321113035240, exclude, color 0x845793a4570a83016ab276ba0ab89417849b576221513043920, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0795467349a925b241274605898a61897036387a5613512023140, (packedPaletteRows 11 0x56102f04074807a045c88264049140b89054112e0605012)) [(0x0a675642348690948335b219a6b87187540459b87912219085460, (packedPaletteRows 8 0x5a8055200e821540839081c140e0287012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x48975a257b0a87829341b5a3b7197a28a8b3756021345031240, exclude, exclude, exclude, exclude, exclude, color 0x734095652878a95694a1803b76106b474789508213238541230, exclude, exclude, color 0x0a82b3b386984b61534027a97337850676a8969421112072840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0757248a8983a0964716549b45669a540b5639783421812062a10, (packedPaletteRows 11 0x56202f004f4807a045d00964417202288144122e0843030)) [(0x3956a546581720b2768ab9654650487912a7b3847801332124360, (packedPaletteRows 12 0xbc104d4012811340289082c80aa2815120a8820c10a20605012)), (0x837b458247609715a6a605b89b30a9657b7a52435621412032410, (packedPaletteRows 14 0x2310118408c0246009a8809300791054442e2055090a82834121a0843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb15938b76b0a98a62076985b45667018aa3685918a213320213b0, (packedPaletteRows 7 0x2e80128115402591024120a0605012)) [(0x2398a4654817754b635b0748465075681b67523a8b01223136240, (packedPaletteRows 11 0x4e802aa01740299803c88264213202a8a054482a2083042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2157983956ba543376251b37405839862379b74081612062810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0658637452019a52796a8a9737a95098a246556431214024310, color 0xb055768236a3994570ab2465738ba1172b496a6301442127350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b3b0724a049947a17a9453b68b258670739ab285921314038210, (packedPaletteRows 7 0x46802b08034106a0434122a0883030)) [(0x09265874a450b38467b4953a7693826708973b211521115036240, (packedPaletteRows 12 0xac205e082a8805220a8a02c481a220b102a824541122084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x56642783098a2432a4507699740896717865379131523051820, color 0x87a2094694b56b44865393b79b76011395827a0021318638240, exclude, color 0x3174a987a25675493670168570286a496253886021314534210, color 0xb4127880a6164a936590b42542a049b88b59a95123336068120, exclude, exclude, exclude, color 0x134846874ab91238b95a47ab85a6909a1523650026312632140, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x258739a9636048846392847a465375a961a79635a501112072380,
    color 0xa8375483650463941796082a5a760548348236a59221712075410,
    color 0x379843a6a224289790a78354456572986a5829711601113053240,
    color 0x3279097684943a7a4885a14903465102a762158756a1523031240,
    color 0x02939a465882437a95457a08479a8016937158a25611372021340,
    color 0x08586a29473210a9a369418579627589049238a75611354034210,
    color 0x0787695a6329a2851a49870635a2904858492a535641316034210,
    color 0x341570682908196748a650217946590a548a93645921332a42310,
    color 0x4759342a2610966a87961a0584508a97283a69477521334082310,
    color 0x6550348a49782a196524759a4659a086123879168701332124350,
    color 0x208a5a0a67977546179584a345668914093172860431223631250,
    color 0x2359978a649078a6308657a946505a684a6572318711223041290,
    color 0x0a658a34786489453257089a57a94370646937211721112063450,
    color 0x964865937804372a64834509175797085622735aa512123018640,
    color 0x72853a7a9823456a94176a9408498819598136a25601362021340,
    color 0x12973454878450296864a5276a77591a8a3817695601332021340,
    color 0x566897324335905a801a4769a4707854373845a24912219068510,
    color 0x2679605a898984a21748a5264565a714032748599501332147360,
    color 0x36489465058129a76723a49587a7a8630a3915485412129036120,
    color 0x240863979152672972915a08a6840786315394765683145013420,
    color 0x8765445604a898571396027aa8330a758793a2655621419032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2312 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2312] treecertify1060_2312 (by decide +kernel)

private def treecertify1060_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa984b37627175489b52a95633b69a05648772a9b5610132012430, (packedPaletteRows 16 0xac4056080f0115804ba804d2012441714088905c41060a030480822440c219010c08)) [(0x923b30aab670465a3945093b857190654871a4566172112972a30, (packedPaletteRows 15 0x46022700854808a041500ae600b22049081c422a108903018091b20118806c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x065876ab84a5037457536154977824606348ab4221113032850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x645516729392a389b9675a3a78407568471b4a62ab30112047130, (packedPaletteRows 16 0x4e0036020a901721059015c242e0a1304808224c10a206170145640131015810ac02)) [(0x14559b78b334a268276589a724b085764ba8417373201130a5120, (packedPaletteRows 16 0x9a80252026600b20238a034482621131049881142402089701266404b1015810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x76450989301469a380791a85436074855687424132221715630, color 0x2a969a4760b573b57136a85a89351b71b5289a5160227819260, color 0x1a541697b026869784a8493aa876397684a933b230412027610, color 0x39a4b664571251257869ba75759ba4564ba29ba010332724310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365685a27a12097984a39841ba937086457427a69510231716230, (packedPaletteRows 14 0xf04178088a8035201a810b22059082480a2281110888815c122a0615014)) [(0x1b8a7953670586a76b263a784b5a36815949b3455320312082170, (packedPaletteRows 12 0x1c1026022e9017440ba0825021e601120248841424020893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x258b65768130747473591653b8078456b6248a8310221416230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76398274250439a5811956a79a7b3675828a45635610412032410, (packedPaletteRows 12 0xac105e011f005150039104450222117104b84204112e0285012)) [(0x1b5732892525466a494a679585704768379631a2a630112043150, (packedPaletteRows 8 0xba804d202e88174107a014c21020889012)), (0x76288974270436a5b11a36b9ba89325a739ba4785610416032410, (packedPaletteRows 10 0x1f04115006a0114840a4051120b8844441261081044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x849b7163406b34229ba18679078456ab3648796120123837420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63b928a9a67b146749071885746076485a2179465b03231419230, (packedPaletteRows 13 0x38208c041d022a8045300b9105c842e404514008824c212a0855012)) [(0x18564a8734b69a47367942675b808357a24731a5a520112023160, (packedPaletteRows 12 0x9c1045200e821140259802c8826240910848825c14020897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2568716a39346437ab88b7a9072389682397139140b210412a0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa95b16778403293435462a45ba90754686149b57b630112a27130, (packedPaletteRows 12 0x8c2016082b00958029a80451026820b22069014450220911042)) [(0x1a4763578a09239739152a985b605847659b6218b620132815730, (packedPaletteRows 10 0x1340038086a8055022a80493004910248412404d120))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x276375a95a018646891345681375378964a38257a910224043210,
    color 0x2867350687425a689053a249a650574861798a64a031112427830,
    color 0x12a874a9386403a268354629473590564789618a8650112925130,
    color 0x3a84142275720949a636a26a9845074688165a379605113735120,
    color 0x89255a67a36472381572394981a067584a1643983720113045620,
    color 0x13795789a4802a7602a6199268760749585419675643123013420,
    color 0x645a980257015238757046a14736980746529478a913231614230,
    color 0x3752a906950847869420439545670845695673284a11213823710,
    color 0x1096a9823605768753098669853740893382a1474a52112372150,
    color 0x17a4438365906239096834936a45064878a491627825112025130,
    color 0xa2537a943964618228751a9836a078653457a1898610421037420,
    color 0x286588a3749351423479264369a09546aa7236589610712078510,
    color 0xa465218382927349375926487689a036987674538710514056120,
    color 0x75572169a8049883454382613849574396923475a610612032780,
    color 0xa863927297075386a47194856545a1896329586a4510312062370,
    color 0x43583928560957652173646a714a4678576a48299710213043810,
    color 0x23a589456a4a697336982a4a85907648592587647810132025130,
    color 0xa94386a53a45547971849a9784605768268251732610321031540,
    color 0x6382794745a9794a289a6337561084675a2465875610132012430,
    color 0x705439430586816a309a7467193430591a6951421928712a72580]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2320 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2320] treecertify1060_2320 (by decide +kernel)

private def treecertify1060_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97b5397638076a4620348a95b6a428a07b614687a421213023190, (packedPaletteRows 12 0x9c404e0223008f4081a012cc02e210710256402b102d820ac08)) [(0x65b73858972a40460862a49595a27104ab7a1763b241213063150, (packedPaletteRows 13 0xd8086c021d4016900b4409a043c8826211108428211b202d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x52600384573a6109a568463a7148690778463399121257152a0, color 0x96527a86a170646a983457483a38b157a459150031229143260, exclude, exclude, exclude, exclude, color 0x08a9a683446383b540a292497a17450371398b9621218027160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98330a5a75540b46148675b576a6a7b83286731a7601224143250, (packedPaletteRows 16 0x9e004e202708138089c021600a290114080882144086120d044180a1b200d8116c02)) [(0x265784ab9a180246ab6795349769301a856823710701245153240, (packedPaletteRows 14 0xb100d4803a0444c01e441110898825c2106090b04248185404a9900ac40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x374a34ba88b4669a41587ab4165978296b8a39b001223163240, color 0x2546058570697461389457869593a18798216b7301224143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6254a87b75306946137a08b589b5705b6897b6549b12321031620, (packedPaletteRows 12 0x8c0455400a8205408a8a00c442a2115104a8810c240e0907042)) [(0x92743a9a856780b5054b6329467531084578349a5a12312074160, (packedPaletteRows 10 0x2710138089c0215201a880f22079010c412a1091012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x65ab63357830a2b91062a17b85087465a95b890721312827310, exclude, color 0x849915830546a236b0a149623a078465b4a89a45123210b9820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06581479ab45833489a6032ba8bb6940521536947b32112056180, (packedPaletteRows 9 0x98406a401500964415108b8824424120911030)) [(0x01b664a5b8486097a358962b3ba845ab025743917a21331025460, (packedPaletteRows 9 0x34801a205504264405202688444412a0615012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x37989684678b51047a936a8965470849a376226512312034510, exclude, color 0x3b978b84507a525012a39a489507b85843a1716421321034520, exclude, color 0x3a96b5950b89b2783961a87974b860681a57416421321034520, exclude, exclude, exclude, exclude, color 0x46783a406737421a5094b96b504b97ab93526b9152312075310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3907248b63745046a431855289a157a968a756126801223153740, (packedPaletteRows 9 0x178803c014d20268055210a8885c242e1095030)) [(0x7b820354a629ab5634a9089b465a09846139b4626451213023150, (packedPaletteRows 12 0x7d003e201f080f8087c023e00ae9003402898044808e1205048)), (0x46580972377a3594163408a98643746898543267b621512082510, (packedPaletteRows 5 0x154089910544202208f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5327059437a4b4849a36256948716758092186577801213623140, (packedPaletteRows 12 0x5d002e0222820740209805c882a281109068245411260851030)) [(0x07623a8a5920b9483b97568754919587093157825641213023140, (packedPaletteRows 9 0x158808a0434c012420d202484854210a0909030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8273952684673604a1514869960158b53827909501243173240, color 0x324079364a9574a389b4269516758098b567205801213723140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57860944240bba3b69257467b831876509317568a021312538140, (packedPaletteRows 7 0x2e02270041300b9101c841a2105042)) [(0x0678ab0434069a8346259bb974a17865025139ba5621312938140, (packedPaletteRows 14 0x2f01155008a0835021a804f30079103c841e405510488481c120a0851012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3865695a47a9758143649756248670182349aa6012321038250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47b690598a437a9246b8a64318567023167a896021312832140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9381249537564660173a9584a71a689742795a487a01283063210,
    color 0x35852379610a454664930785a96817063912796a8711224043250,
    color 0x5a7835a2396240464391758a649107486968721a7901253163250,
    color 0x56324768a59012094186351795876095a2485967a831274034210,
    color 0x25458a63879a46187369057a63530786a93a82146901224143250,
    color 0x5a94645a37465078078a3429286a9107586269758931213023140,
    color 0x63249a5a78026746809763455897a0581394825a5811213043260,
    color 0x29850a94687a545a0759289748618670aa3127946431213023150,
    color 0x3a47638748545618602a94264988076a59275a63a901223153740,
    color 0x94432757058456386709a48a596706a956298a71a611221083240,
    color 0x29387a7854684683704195964a71a3906753421a6001225153280,
    color 0x76480466418539a350a718499387a27390625a633912521057280,
    color 0x953a437a382749866278540a746a8876318a26595601215023140,
    color 0x8657038345752a9360a41795794285a03a3924684912416068210,
    color 0x4736257a9682045819386a1389a9a6572649a8377801310209412,
    color 0x38a72699275a5615930a84791366a839783a27464601215053210,
    color 0x263a47958046965817043aa48590786a97398a166912321037240,
    color 0x53902a86254a46148367058975136718a72a83696701294143250,
    color 0x3729869858744673a064958a37116a308a2543619401225153270]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2336 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2336] treecertify1060_2336 (by decide +kernel)

private def treecertify1060_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x1a649575382b328b682b379479385076485b716a8a50112027130 (packedPaletteRows 16 0x9a8055202a881540849801c881a421312098824c409a120504268180405199008c08) [exclude, color 0x73a9686a745846a1038955384108547629764b5210132412730, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4a9386517256749b63a1975734a8857a40564a9120231041230, exclude, color 0x735316694071249470b9385b7440b716a94289b21883202a130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x943a1b6569267ab830589464a970574868154a37b820113735120, (packedPaletteRows 9 0xf8209c024e0092a0054408a0144808a0907030)) [(0x8a495b47a86223b830159416524056487b195a364b20113635820, (packedPaletteRows 12 0x7c4046009e90154403a085502266013220b8215c049d8108c02))] [exclude, exclude, color 0xa6470853526a98a27939b8a208547617396a5b9201163738120, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73a9428658b95a840a6239296b706748513b69a7a820113736120, (packedPaletteRows 16 0x7c400e0092a0093004890244206205705028245c1122061101256402304298116c02)) [(0x9483152b2662a82b794a8673a9b01687584167535650314034120, (packedPaletteRows 14 0x2780138807c044e0127004948089010c482e108d048281804051d8210c08)), (0x1048b8a29b6335a39b48269652a57648048a91b57520113634120, (packedPaletteRows 16 0xac08152012405712098845c412a120b08498242c111a0855030a80a5b20118114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x13aa846b77242306849926ba067485b84a13784270113b36120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97a4293583364a6513a087498647a076485b5a266510291817230, (packedPaletteRows 12 0x9c044e01169005300b90124482e204305038245c10860617012)) [(0x874a23835954163963a04718948a3076485a65b9b91022151a230, (packedPaletteRows 11 0x46201ea00f4406a083d02124409202288134241a0a0b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27a9a56381657639087418637908647548256a5310221918230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8327148658079a5773a4095145650978bb459a38a912213034210, (packedPaletteRows 11 0x36202304178026a405d008a4057102684834212e084f012)) [(0x165842783b74a5430286b9a7913b68a932493ab13970112062470, (packedPaletteRows 11 0x56082f008d4406a012cc02a440b21059014c42122081014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x758437b478a6549961ab3ab506a34512435679b210b12027480, exclude, exclude, color 0x1678758398a450465a271914a84953524376949230712032810, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a5738679694264908143a6814a847a694573a26b320512028510, (packedPaletteRows 12 0x1c101d4026880b30038901c420e208f09088424c12260841014)) [(0x23579b8ba586684a0678b37983a45693a16a3279a310221019280, (packedPaletteRows 14 0x2f10098049a801d201e810b30059102c8416404910448422411060841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8523a06572ba9767981a3b3597067485a659297101231825630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6587173b2894ba03642957784ba35874aa1359784920119053120, (packedPaletteRows 13 0xda006c1036021b008d8025a045500a24415202b8481c210a0901014)) [(0x258ba96631ba9819b038a79765b067485718ab964830221716230, (packedPaletteRows 9 0x5802aa802d10168055108a8821c121e0843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9558a1776a9046b37816a4198ba945483172937210267045260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3895467541a3974501562a9876a856a1847249632810223031450,
    color 0x3485a0816776297443952a6a53950748692a15478701132925130,
    color 0x94581855273aa6730a2894672940674858134a76a420113635120,
    color 0x403896a8268965152479a397a485684707245198a130112724630,
    color 0x7304896527244693316a48959a85665748098257a810231517230,
    color 0x7a2956098504316946071a385876074858375462a412213835910,
    color 0x97381876a923536420356986a590564877164958a440112527130,
    color 0x4126368793a73513970a4885a9760748558794169a02251416230,
    color 0x275874aa653576016285a449352a4178386a13799310246021750,
    color 0x26389937a8895704a758327a93550847617546296541162024130,
    color 0x72a923635698538a075298466897246893a475638a10115047120,
    color 0xa93540a96524649882361a0751698647518745697a03112825430,
    color 0x278a96756945694a05398a17456a4278632861747810123043250,
    color 0x5983164a8372376a0a36944a89606748561498a79420112725130,
    color 0x89342679746165037586947859446385a5238471a510221013290,
    color 0x0a56a795384316673854197491a854670296784a9810223435210,
    color 0x0394672a27a975346a25188a5395674806728a594510132916730,
    color 0x3884a138236a79a29435089465705748649216575671162024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2368 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2368] treecertify1060_2368 (by decide +kernel)

private def treecertify1060_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2b8052b7b61084684747593a6b38993a870a76585641125013240, (packedPaletteRows 11 0x16080b0097440aa01348826208909098420c14060915042)) [(0x796437835b16a089a22059a847b69085476a8b535421123093120, (packedPaletteRows 11 0x3e2012a0074809a0124c01a440314048902442122057048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9273aba5807b448a5490257b89802b1a359ab56112335012340, exclude, exclude, exclude, color 0x83913743702646785058672ba92905837865956154416023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82379b56591074a2960a3b68435899b0385b82595641126013240, (packedPaletteRows 13 0xf9008c4056081a900f30078903c441e210f10478810c14060917042)) [(0x16a7ab856830462963430b5a8354a075486b71289825112027130, (packedPaletteRows 10 0xe880d4086a013cc012420f11078845c10920609012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x71309523b68a22798ba01a568409a516836b556441893013240, exclude, exclude, exclude, exclude, exclude, color 0x15967b804a7374b4709388a91b60842b93481a8262113036270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x47a379b98b60b57120695a848934203a197186a35612245023140 (packedPaletteRows 10 0x2f040f4807a043d008e6015220888434121a0897030) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x08432927318b98a2a09656895b95640ba5b9856341152012430, exclude, exclude, exclude, exclude, color 0x7320989570782a48634a943a5869a810a865756141527013240, exclude, color 0xa4495291738712538076a7653409a1846425997801632a62130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18b4067325ab974a097a364bab2596a9502731685642113023140, (packedPaletteRows 6 0x22a0114408a044c8812210f042)) [(0x12a4b83382a0b749709b654a93b7608a693631b25649112023140, (packedPaletteRows 10 0x1e820d402790824421e120f050882444109e028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0547315ba437687430965a68b3983b02b358a6a221145082140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x934102375046b4638b0a9637a8579068475764826725112852130, (packedPaletteRows 13 0x138809c105602270087408b91024842e2415108188144242a0911030)) [(0x0a537b854a70254613468a97749519b4750639b589211230132a0, (packedPaletteRows 7 0x3e022e90154086a015c24261089042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0472694788a4638a5046ba52431ba8076b7a256213316032140, exclude, exclude, color 0x45873546a907645061a5391a2709a24717439a7232113062450, color 0x07438b4a692ba289a05b363b98158a04a8b2656314612024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x247035a69aa1649a7883270535879806459729865614132012430,
    color 0x076a438274891236419a08353a576589607985766512254014230,
    color 0x094738a2516843753958a706a27647805a22a9746516139042130,
    color 0x79930762654582634851389a07a841904a9765648a12235041230,
    color 0xa95718a26508323576936804a1456409a756a4978712213034210,
    color 0x085827649a93406745a74863245a7a61780369a27511223031940,
    color 0x3874a9664760574190a52376a2589057841243588911223053460,
    color 0x9057258a68433574439a0876a471506a791236a58711223691240,
    color 0x245673a70934674373a60485a89579086a186a594511223091270,
    color 0x68782519a2a139476323790645354a8786a1a6785604152042130,
    color 0x5972a16a6840383847037594a16578705969a4686412213035210,
    color 0x5239786837690a2a53390526a59430654787615a4018112a28730,
    color 0xa0729605638a946597853a143578664785041a760813221413290,
    color 0x734a109586438436398a47056598a0754861a7529026112527130,
    color 0xa8743965604a26470425168a9a685870a29315975912331021360,
    color 0x24005a6860a449879237851a18597576480872967531132612430,
    color 0x410899537a94a87604783a2569a7583a706365895621162023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2562 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2562] treecertify1060_2562 (by decide +kernel)

private def treecertify1060_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x758408639714939547269801b23a708546767254a613221018530, (packedPaletteRows 8 0xbc04254016901740899104480922117048)) [(0x5b6826aa6910433a5b4805919b5480854762b95a7913221016230, (packedPaletteRows 10 0x2a9017440ba0844c01a405112088815421120609012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x476136a398804bb584930671a82075ba828a476b5612213023410, (packedPaletteRows 11 0x26202f04098047a404d041a441311098284c0c260293012)) [(0x748160b618935a24575b2a43a98085476356a817b920123736120, (packedPaletteRows 10 0x1f10095009a201d0086601122058484c14020893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0942a4ba86b7327662890574a918903a717b83645631126014320, (packedPaletteRows 8 0x7a044d008e4405108a8485c142e0911044)) [(0x9573896637ba87b2240859a42b10654871b647934a01123813620, (packedPaletteRows 9 0x138809c044e010ea00b4805a042d00ae0a17044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x370629ba795b889230667a9104568718493b556421153013420, exclude, exclude, color 0x8a906737a15426a3507b372909b47a753b4a656241125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89109b37a701437554293635a78b4a59821894576a20142582130, (packedPaletteRows 9 0x11820bc021d0202208f084a8285c112a0857014)) [(0x28a170b3657843757b9a465894b96a405b4562910910221461270, (packedPaletteRows 9 0x178026a204504228055220a9011c240e108d048)), (0x65b90683238189350746911843774ab034539268ab12256074510, (packedPaletteRows 9 0xd8207c024d402e601722049014c42262085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0679ab2318b027853825a6a5967498a5b83a57695641143013420, (packedPaletteRows 11 0x5e202b01018046a404cc00a441314098901c44060903042)) [(0x14964538329089b7203746a43970784657625a89b058112625130, (packedPaletteRows 8 0xac040e00aa8109402790134422a0905030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5894b9a0685a198a576786133b0698279a64b6a120712572910, color 0x341962915a472743809b93840764858ab14729b206132876130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x806928073915a49724350a4a2575064873754a68a461123713620,
    color 0x748293a68037653802396a135699405a829a741556a1142012430,
    color 0xa679274398014645a32a0591849a3605487768545813221017630,
    color 0x364713a28702485a79a5436175965047889a62579410213863210,
    color 0x0748259a59198468a707a531a677a38099437a515623125013420,
    color 0x4792354856076179a407857a98608a45939856a15612331014320,
    color 0x6440265a7389357483a206a978250184728a97549711263031560,
    color 0x699153860587746a1342684a18383049a52a8649a720512492510,
    color 0x9364205a85268157893a8172842a90579a6673547910443163520,
    color 0x698917a4352485a8263406797a24687a212a63985605113023140,
    color 0x2aa036894752018697685a9254649a57138459a77510332124360,
    color 0x0325983a766a9064471825325a886731a98a76437410254123650,
    color 0x0a4932639894847523857a724a557048665781a9a810123573120,
    color 0x96a5809443a6824737251a278a90416787a534896910325135420,
    color 0x9386976a3270253452394864879075486a9468574810112526130,
    color 0x69087437785a859409562a27a34391a08a2386975614215023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2576 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2576]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2576] treecertify1060_2576 (by decide +kernel)

private def treecertify1060_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3507694248602ba8170529ab89657950786b93584812331719320, (packedPaletteRows 7 0x2d202e404f12078810c141a0843030)) [(0x370b64864a2085a7170a92b5596278507969b3a84812331916320, (packedPaletteRows 10 0x2f20175002a202d022a2417108b8824421060a03030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa62096313a95a349a670179b3508746529b78b0817221518230, exclude, color 0x56985b379a074b745382989215260487476b171032113423650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379283a47604b665b086935257a16058789a5471a521423013420, (packedPaletteRows 10 0x2f0207802b9084480ae221709018225c0c2e0297012)) [(0x2946ab73645014780456398a85b150867b385271a871223013240, (packedPaletteRows 10 0x2f004d5003a404d10268057202689034421a2057012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x83625b8274aa114057a8b4569582066a574b370012713635210, exclude, color 0x3b42a8857a06917763a59968680971793a51856214523013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x256953a47604967bb923188a27516058739a4876ab01423713420, (packedPaletteRows 12 0x8c041e00a2810b402b9084c48262113104b8485c142e0297012)) [(0x934739a85b5024160983646b817260487b846592a412513023510, (packedPaletteRows 13 0xf9009c404e0227008f5006a041d009e601720278903c40ae0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5b3845406818724957679b654706286328a91a1102331624350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x263072974a9886b098435aa583b18a90649ba5615631524014230, (packedPaletteRows 15 0x5e042b01058042c0135201a8109402b9085c441e120f08498240c112e0617014)) [(0x4ab0793183983a237654098926a701968658142b5612554024130, (packedPaletteRows 8 0xaa4055041a805730078423c11260845014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x86175b62035908524a6a5b86046897165a9737a432113034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5ab097a41068867a4925312431938467062975489713225035610 (packedPaletteRows 9 0xd802aa2055022a8057300b90834809e120f030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2584b047b5a65671538a52683a76021734269b0013421631450, exclude, color 0x179a90ba18b276b085343756607549a5b627456324132042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x945078472a34a21096528778a96358904678439ab213612065310 (packedPaletteRows 9 0xd8022a20250216405512038423c120a0843030) [reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0xa3195021a876729083545a6990147a739a85456241663034120, color 0x952bb1a07843573b9152a4a9358574602a894a4108231791830, exclude, color 0xa54774830b52b5609289758a08ab93b1a49878b123412037450, exclude, color 0x14679827125578934a67ab93948a50a86149206303162524130, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x729a66570189374837095aa3457804a2694a58625612139024130,
    color 0x34261a75a6a0844909783125723858504767456a9816231021430,
    color 0x36828a06784075599a063518546097a84a2346977411223913250,
    color 0x7a532768344950a90746a864857068a192594a639811223013270,
    color 0x4883296a740a687159063a956480a785429a45685613221014230,
    color 0x95603674a08135823a49762798576a59048729655a11234024130,
    color 0x35916786a0926524709a538a2765704861934a780642113834120,
    color 0x6738537a42264096501a263473a9508a719864a74912584017820,
    color 0x3786249a584057950396a4177918a076828613955614223013240,
    color 0x377541685903626aa985064147840829726a49539812513037210,
    color 0x43601a7a588059761956a81963297834038924675624215023410,
    color 0x6a42649a92705790381524185a9075486719685a8532113036720,
    color 0x4a7a31660759652485071a8697290458635248695812331024370,
    color 0xa455a78283169342637a053798525167916729486901894042130,
    color 0x681a7a59097376348906529a548405867176592a5623112024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2592 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2592] treecertify1060_2592 (by decide +kernel)

private def treecertify1060_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x0ab182373790496b85497163983a47456806792b5612251041230 (packedPaletteRows 10 0x2a9015440aa08248822420714068814424220611012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x95473b4746082ba10582a39a5905891bba987a7213327015420, exclude, exclude, exclude, color 0x97a26259014354089731a8372a0784656a94258316281017630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb72a357a82951674648a130b9840874653548b724a10213523710, (packedPaletteRows 14 0x2f1017840bc021e009a820d210a8a054481a2213108a88254409a120d012)) [(0x572633b942a51948a3491806b4908746584569729610213823710, (packedPaletteRows 14 0x17100b820ac0835401e9015210a88834422a12170488821540c2a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1389bb292370642876284b578490674854a57163a805113435120, (packedPaletteRows 11 0x5e200a881120268904c4426209310278485c210a090f030)) [(0x17694529236034a282a649b8a69068457a9541834a07113837120, (packedPaletteRows 14 0x1710178087a4015101e810f40269103480ae2113104584814122a0851030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x064293857139a9a5607b7a197905a2a56294356214413032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x03746b48a9681a9523068729a8683190a17985345612554034120 (packedPaletteRows 11 0x5e2012a0174803a043488264217090b84214122a0853030) [reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x58049673641687839251a2987467548027954b4103221517630, exclude, color 0x7a188b404594749257b4675395678a2196a58ba620112596140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20575ba4b243761689a7056874997ba84859217b3910261481260, (packedPaletteRows 8 0xac2055101a811120298824c212a0915042)) [(0x2ba739347b4376074918a5685a9158a0686a19235910264841270, (packedPaletteRows 9 0x14106a045d00aa440f10898421c120e0891042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0a9675b19687398560428674840b12452718b56312735042130, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a7945894130359a047a3691a3657607485742588916221016230,
    color 0x87a439582490518903a4127665a7064853a478696912213073810,
    color 0x20518a756a40896740592a786930564874127a989633112a25130,
    color 0x1770828642a946830945a2624a75074869a581674635113a35120,
    color 0x6745957a3034762069a4858943203874192a8753a811265021760,
    color 0x8975a70458a3473042a6759783646029812685a96521135042130,
    color 0x896374767801529aa548912626a899a6850574630310334154720,
    color 0xa56144a978698937932a074524385653831875a65602119032140,
    color 0x83a259a6069769543406871a46557184942789357510223138260,
    color 0x7349819251623584a938476845a076485849a176a620132579130,
    color 0x7452aa954a8165650a38943897593810782379610710224143250,
    color 0x726401395338599a3728462568a576480a6897158901123a57120,
    color 0x3962458479483556a91407a7863037618926a8537510225136240,
    color 0x49835178a0897a0a397245a756960571814782565621462042130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2816 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 2816] treecertify1060_2816 (by decide +kernel)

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
    color 0x3a25a6776480746418485901277960915a69835a1521334029370,
    color 0x024154943779689a86267504682a4a706288735a5631513023140,
    color 0x69230a82a94218597536481a438565764808a759a901231417230,
    color 0x85a40696027a14853756241a93475698740a43897521331016820,
    color 0x236457a81043a796835a967149a85587460682949501221718230,
    color 0x5281574934a283463a7a3601983798667456a9728901251021430,
    color 0x605831228a59304736904a76817a4a49372374657612518952310,
    color 0x467123875a9307a694836145396a5580467245898401221591230,
    color 0xa04934756927058640791a82695a1780465358968512332624310,
    color 0x6a5974016508536a3082174974a360854768465a4a21231721530,
    color 0xa0650935471824878301a796987136a2804374657912325465210,
    color 0x92427a648309478a32854769687541582707365a5901319632140,
    color 0xa24598599043197876380a144267808647554a626731221015930]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3074 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3074] treecertify1060_3074 (by decide +kernel)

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
    color 0x042915a34786a47a96750692a8728350a59687236513416023410,
    color 0x01483576a789295a973a650474aa2097135a92185641823013240,
    color 0x938408a5639217267a691405a7502567884579a35621314034210,
    color 0x9481a6720584837620569a34a291205783a198675674913032140,
    color 0x6082041a3796077453859461a235447963059a83591282a381720,
    color 0x2a9713648505741285906587246a9068a87a29635634917023140,
    color 0x58729437484860651a34765935aa6853112756989a01229017240,
    color 0x4836019578096472285a71347589a84703574a16a412321035920,
    color 0x69a87524878013690497163854670695a3648a75a921213034210,
    color 0x497205463671643a7531980287a08694a53a6894a912125035620,
    color 0x85867463a32837429176a24871964375012a34752905112056380,
    color 0xa6187375954072648073546a2980836291968a72564311a023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3080 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3080] treecertify1060_3080 (by decide +kernel)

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
    color 0x21773a654805a184048a653a79186079398532a16549225013240,
    color 0x3a9528448650658741a5739a7647196a828a51360710223631240,
    color 0x056a772369581349380946a761394580785734a24821a12062510,
    color 0x86852a0394a476754123851947293064897673549310325178620,
    color 0xa75316943562709a8423a687892548759183a7955604116023140,
    color 0x7543a96694062182a5a9278664548057123a87949510332184360,
    color 0x485236a398a690646974857a581589a4192a41530410223153260,
    color 0x7891357346246749420795a248525a98691a56735608113023140,
    color 0x864254a54360568935749aa978107165872396a19a10223137240,
    color 0x3a5268969a50647953427a4675307a46923897467810112432150,
    color 0x825963749078a1846a051979a360376481869a535642521013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3088 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3088] treecertify1060_3088 (by decide +kernel)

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
    color 0x902517a848347623a407956a397874a567548321a610231521890,
    color 0x483a278520a75610674a3959a8606748592465a86531291014230,
    color 0x4055a262378794a8a9380612768123891a7673546710594143520,
    color 0x873075465396498230a98415a1798a806182a3575624125013240,
    color 0x765286059435a381463a981754684a79092847a50710223134260,
    color 0x2718294697a6485740529a96a315704861589a470430132612830,
    color 0x8784230a545165637598a496a8737a1802a637410410224163250,
    color 0x284983557a3276536a042946a19057681a7964186910432125730,
    color 0x4679876353834518657492918473a6840297318aa402112026350,
    color 0xa406784902183a351a87967983661927097285145623554014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3136 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3136] treecertify1060_3136 (by decide +kernel)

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
    color 0x13a0964206967429a075838493a058476a7251947853112425130,
    color 0x948a07668649549205321a787385a3789045732929126510416a0,
    color 0x8a724765365a9a5815a90487634975643723819649012210312a0,
    color 0x657201a87634a49345a3890146808945693547a23912712052710,
    color 0x4531098a078568733478698462376a390957a6413921521041520,
    color 0x58920717081664346798a56a9534781909385a72a512342032160,
    color 0x7851239454637557830964386a794678a26a4731a901221081250,
    color 0x6a23491758358923495a077a8634873a654731288601265024190,
    color 0x7345960a8793a225640738584a9806a29493816aa712153084150]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3200 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3200] treecertify1060_3200 (by decide +kernel)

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
    color 0x4846395607312a795290a78638276734a9176543a610825185420,
    color 0x932184367a8668592739054a89a72a758a1273965604116023140,
    color 0x79526625072889a5a4907816645481a653684a925a10332194370,
    color 0xa5617395479021451832679846a63975485634297402812083510,
    color 0x58523697946765a73015847389538610942978160610224143250,
    color 0x978158a54056343084769aa4683076485417a9526523112027130,
    color 0x784265489163a439a754085a4760586719285a36a610223135240,
    color 0x46383732907a942934a56818694567480a4258719105112825730]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3328 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 3328] treecertify1060_3328 (by decide +kernel)

private def treecertify1060_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6146 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6146] treecertify1060_6146 (by decide +kernel)

private def treecertify1060_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9258138734686742a49473205a6a946557297156a98650113023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6148 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6148] treecertify1060_6148 (by decide +kernel)

private def treecertify1060_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27a69587543604348563954081a64502a69773912868a1123017250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6152 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6152] treecertify1060_6152 (by decide +kernel)

private def treecertify1060_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9563186929372803a724a7569467535437988125a43a70112045160 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6160 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6160] treecertify1060_6160 (by decide +kernel)

private def treecertify1060_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0387561069842a764a04937652a68975a408387a952941213523160 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6176 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6176] treecertify1060_6176 (by decide +kernel)

private def treecertify1060_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4891340a827925a8913a759466937a756480a764852260132517830 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6208 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6208] treecertify1060_6208 (by decide +kernel)

private def treecertify1060_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9648201550a49391a538a741684a67754680a276839671223035210 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6272 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6272] treecertify1060_6272 (by decide +kernel)

private def treecertify1060_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52a0047161896846929a87503963a405847667891244a3132725130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6400 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6400] treecertify1060_6400 (by decide +kernel)

private def treecertify1060_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3279a69a8489057480359267a26751a0475884653a1651123013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6656 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 6656] treecertify1060_6656 (by decide +kernel)

private def treecertify1060_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x82536434a7a90a97840759682982a406782a2786153651513023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_7168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1060, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1060, 7168] treecertify1060_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060 : Classical.choose (branch_form_goal 0 4 [524, 704, 1060]) := by
  apply from_cover_form_goal 0 3 [524, 704, 1060] [1168, 1288, 1296, 2066, 2068, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [10, 10, 10, 0, 18, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1060] [1168, 1288, 1296, 2066, 2068, 2096, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 1168])).mp certify1060_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 1288])).mp certify1060_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 1296])).mp certify1060_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2066])).mp certify1060_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2068])).mp certify1060_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2096])).mp certify1060_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2114])).mp certify1060_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2116])).mp certify1060_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2120])).mp certify1060_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2128])).mp certify1060_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2180])).mp certify1060_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2192])).mp certify1060_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2306])).mp certify1060_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2308])).mp certify1060_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2312])).mp certify1060_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2320])).mp certify1060_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2336])).mp certify1060_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2368])).mp certify1060_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2562])).mp certify1060_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2576])).mp certify1060_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2592])).mp certify1060_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 2816])).mp certify1060_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3074])).mp certify1060_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3080])).mp certify1060_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3088])).mp certify1060_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3136])).mp certify1060_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3200])).mp certify1060_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 3328])).mp certify1060_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6146])).mp certify1060_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6148])).mp certify1060_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6152])).mp certify1060_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6160])).mp certify1060_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6176])).mp certify1060_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6208])).mp certify1060_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6272])).mp certify1060_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6400])).mp certify1060_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 6656])).mp certify1060_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1060, 7168])).mp certify1060_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1060])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 1060])).mp certify1060 ht
