import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! Separate one small part of the outside-star certificate. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2576 (α : Type) (reject color : Nat → α)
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
    reject 64,
    color 0x6274945897aa3861508a397a69210938647375464801215365120,
    color 0x29175a856649038a64528137a9827364859473567601021391420,
    color 0x69705645808318a4592789a39a453a2697037456a412128036510,
    color 0x541370a726a9229a68938798657768a9051374568001213563a20,
    color 0x482056956734174a0387a96a7985697a02437456a912123036210,
    color 0x265694387979365a1429a87a283a4506873473658701021314620,
    color 0x5026a186a9789635780531a74914378a029374569012426534210,
    color 0x4a9425912878326556289197486683a4097376547601031514320,
    color 0x731425a34296a678498a09719a3789874a3473565801216063420,
    color 0x54670589798a3a49321286473a77549306a374650321021615920,
    color 0x9676035a8a479658231789491a583a59074374650512012423610,
    color 0x2a8905573724a58178394665a78146a8590374659801213463120,
    color 0x0425614839074a38a79815983a75687a493374566a12062532410,
    color 0x96844928372145375637982649a7a31649037654a801215056120],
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
    reject 64,
    color 0x097448665702358a71658939a54891360a1862935612427031240,
    color 0xa862054165798392a428196778a939a8063673450514021371420,
    color 0x25710994589753897a628145546a68047478132a0613032421350,
    color 0x76014884540953869a976529873a2987095246785613215032410,
    color 0x8657097190a54573271864394879a5863a4852194312031a62570,
    color 0x290867672094a853192a56a17587a961089564a75634342012430,
    color 0x3651694a50729753894526965847068434732a910812031421750,
    color 0x2a7874a9035687423605a9192670196a883159475645123031420,
    color 0x806a952863420571484719a393a27a73895473567510216346820,
    color 0x486a3576927805379806159254697416a38269a7a910432124350,
    color 0x805a9474239604736178a5a756828946348a62199610251312450,
    color 0x17836a475396185797035a3892a25a896a5284715604261012430,
    color 0x2902875a49675a698714024a3583467856815a395910321431620,
    color 0x2aa99588a4648965167a527238934607864581395601325031420],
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
    reject 64,
    color 0x7629a3754a39a386208975456394a5071852319a1001612542360,
    color 0x67017827995a2498a356a8323568a04576946987a812041561420,
    color 0x1790a58596487291640726a8a817645a1486a3955632329013420,
    color 0x049176a95349025473876a8a767254a9078a94255613281021430,
    color 0x5a715938786a0374692135439940a2768276381a0912051462750,
    color 0x074839a95508765119786236864853a909278a455621312023410,
    color 0x780487920a3563a9961a78356a84679204176a826a12341021430,
    color 0x490885a3795a8432259607718031a745819854635662126031420,
    color 0x7608533a98902974262698a15a1458167a337465a612049175420,
    color 0x7a613784642852814919057a38aa439789748a625605312023410,
    color 0x95a0428630713867206589356486925a764578917512341a12430,
    color 0x6713499435828a1737a519a598a907256492a6785601263023410,
    color 0x75431788590a46286395a73560a4697522659a419712031a21430,
    color 0x6aa48393971782362571a94565439a0189a813241501652024360],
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
    reject 64,
    color 0x75528a393a1376687105469a828036749197386aa001251692350,
    color 0x0453807652a47374a06985687a98931a067759629512132621340,
    color 0x261570543a863374742a0596a879a74688a249564701312562130,
    color 0x568651a9440a737406a7258957a30596121753689712432021340,
    color 0xa387a5539107647348562459378602953963a2816501241812740,
    color 0xa1983a492613742871a687a546390785454682797501032462310,
    color 0x76903530a86374258936897a5a491875045a82975812142071430,
    color 0xa54263a493737612a9658251a2593804776839549801016452310,
    color 0x76951387956a0374462185248a70958a4673579aa812021461920,
    color 0x532845957149a473680375a769827836a7a346518601261012490,
    color 0x6505a1a797a093742134863644978165a84567299612032421530,
    color 0x7426855a3433741904a563a97872a95639853716a901261012840,
    color 0x7415238a860374547396639a50638475a87a69429421012562810,
    color 0xa574742695137593a846469372769584085462a71a01231062530],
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
    reject 64,
    color 0x039587aa065471127598928a7789324a0437985a5621435042310,
    color 0x84a179263053942879283a9a86457a09814473656312013547120,
    color 0x0934686952a75912130758a827675806983a59765641243013420,
    color 0x3456a8748072a473a619485469170a865683a9528712032521340,
    color 0xa6058a7893923791750841567806435a997453825612412024310,
    color 0x56065a21434473971865a76894382976078249138910251372450,
    color 0x793a65657a54780915838924a23804967613892a4810231a21650,
    color 0x088595870635792967514167839746a80a7463985612412024310,
    color 0x594a78896723825168041725a980736159a47365a610234154320,
    color 0x64a2393851085274275a899387696471379138565604125013420,
    color 0x46a230279785689702581a5468a69153735781a69810432162340,
    color 0x5625707688647306a39543a979824a36737948a1a910251312850,
    color 0x683a76595a6274018675458965730428923951847810231421360,
    color 0x26a9381a095738067a827286480437569479a5615613421041320],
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
    reject 64,
    color 0x9624474092839512865785763369758405784169a001321531420,
    color 0x6727a830a69847a6903682a9357438051978542a5012142913460,
    color 0x265a794369894a761805a2a5627846537873a1467001321531420,
    color 0x940459a738a873a2263709562607891543a487955612153014820,
    color 0x8407599698aa297418053a62570a8543615486375621321031420,
    color 0x5438569706235a0795428a4196480a59326374a8a912132078610,
    color 0xa8658946712573721598947a138a06294239a4565701035624310,
    color 0xa993320977456a8607426572808a61395473a5695612154041320,
    color 0x9a5986823017649a673a823762948a06731374650a12045175420,
    color 0xa6859a45647243561805977863a7462833a241869301231021450,
    color 0x4a05a8376326372421398596a5781a09684619579812043571420,
    color 0x57058a32603489a746926492a971684a383a41754812015375120,
    color 0x864a57293a32981695475472637409568763418a98012a1061320,
    color 0x1a67389407153a0298166591a4083679598a65375627452042310],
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
    reject 64,
    color 0x09826651aa1758781506194574720a83938576425623436042310,
    color 0x6386289038271395571a984a297976a354057346a910218576320,
    color 0x08a942675303974129854a9857a36795061a52835614712032140,
    color 0x39455890271a95737684924656539784026a87458710132426310,
    color 0xa96725306754195a9786748135360a97489563423712012a42510,
    color 0x98655860173674498753a74292387965035269817a10241312640,
    color 0x98011a91aa87356a72017518940836795235a9485632452042310,
    color 0xa527408457954a8a15929538a32946780412a6376710321831450,
    color 0x8026486759336259574a019718263519a7847563a910214374620,
    color 0x8a6574a489735784130569275a36825a793462a85601219032410,
    color 0x4329a27853769a540215975647365901858973169610462182340,
    color 0x79362518a59674481a03573a40827465964a5217a910231482630,
    color 0x27088576a381659a7602a259740869375679a4815613421014320,
    color 0x28695054859847491672387a6a735496096154387410321631520],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 64,
    share 0x792832a1a170436850a298765894305789a68947635561462042310 (packedPaletteRows 3 0x3e201f0113420),
    share 0x625213689a35904a73878a142a85970467385937465971021451320 (packedPaletteRows 3 0x36201b040d808),
    share 0x4390162a6530745984a2a7956874592978307a95863651816032140 (packedPaletteRows 1 0x9880),
    share 0x2736108493938a582677a5649546a46980318a91372061052421350 (packedPaletteRows 1 0x5840),
    share 0x73a024746a986539758950a1a863501a846384531a6652129031420 (packedPaletteRows 5 0xf8807c203e021f008f802),
    share 0xa74294a928630547382157651689769048533856749051012362410 (packedPaletteRows 5 0x15880ac2056022b0095802),
    share 0x19a0846567a737a89715806945284083965a8367a19652231014320 (packedPaletteRows 1 0x3820),
    share 0x63a9107447a8394858245672a569528360a97895a21051031621340 (packedPaletteRows 2 0x1b040d802),
    share 0x28a769a2803946a73092715517867360849a39485a6651452042310 (packedPaletteRows 1 0x5802),
    share 0x593a2066474a3723a48784915962188769301a47356081025156320 (packedPaletteRows 0 0x0),
    share 0xa83493765424501764581679a9a7189a8723732a865560215023410 (packedPaletteRows 0 0x0),
    share 0x52a460389a387a2a6796975184569781304a7539824041042125360 (packedPaletteRows 0 0x0),
    share 0x056426853a869547323a1769a8133470915878239a5a91042172460 (packedPaletteRows 0 0x0),
    share 0x6a274289231a378a9846752a875213508769459738a560164014320 (packedPaletteRows 0 0x0),
    share 0xa57248a439608374653964146978620157989826517071023135240 (packedPaletteRows 0 0x0),
    share 0x257a94796374924863826a58a17214658079a936187560153031420 (packedPaletteRows 0 0x0),
    share 0x7039868540a714896a3296589751951a4870376a458562123013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 0 4 [524, 704, 2576]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 2576] tree2576 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    share 0x287062a9453a9548a5753801749546791826613487aa91023631250 (packedPaletteRows 1 0x5802),
    share 0x0a27149347465889a467856025a23720597a9867a23651316023410 (packedPaletteRows 0 0x0),
    reject 64,
    share 0x027937564a581298a8a34690779642a08652382a175564113023140 (packedPaletteRows 0 0x0),
    share 0x596219a463854968782a405733a749786a59a837641071021531620 (packedPaletteRows 2 0x17010b802),
    share 0x2490a97a0684a37817a428539843693287601823756655115032140 (packedPaletteRows 2 0xb1005808),
    share 0x38a247679607414695863a90852a52985a497157364981023153720 (packedPaletteRows 0 0x0),
    share 0x646a3983a7054127896843a09755465269a192a5786781023153240 (packedPaletteRows 0 0x0),
    share 0x687247542939a01349a3a6578a589478a5699a53162560112032140 (packedPaletteRows 0 0x0),
    share 0x47357293870a38564a2680913869376a1975248a167951042162430 (packedPaletteRows 0 0x0),
    share 0x8651368a4794974254937068a72a952a8765385a762560113023140 (packedPaletteRows 0 0x0),
    share 0x86a74695367095382532084a1289a14568a9a943157071027134620 (packedPaletteRows 0 0x0),
    share 0x76728a5329861a64384a596325641a3584704253a71930112045760 (packedPaletteRows 0 0x0),
    share 0x70569395839748a7390864a51642a1a28067173a862562145012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 4 [524, 704, 3076]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 3076] tree3076 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3088 (α : Type) (reject color : Nat → α)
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
    reject 64,
    reject 64,
    reject 64,
    share 0x756083a965a48274107928519637a38560944853a26942112073a10 (packedPaletteRows 2 0x1f008f802),
    share 0x684295072a072a36951426987a87415a37498147365951036184320 (packedPaletteRows 0 0x0),
    share 0x65719264387a5396345280947357a84869a382a3465a80112072610 (packedPaletteRows 0 0x0),
    share 0x8a4593665707217295a287496546486095313a49285961032184370 (packedPaletteRows 0 0x0),
    share 0x26895605a476a8573342916837a407916548a285497491032172530 (packedPaletteRows 0 0x0),
    share 0x8057693476542a795a6259153a8694203a686218a73391021418750 (packedPaletteRows 0 0x0),
    share 0x765246a583909634538761a59a860721458942879a5a81023137260 (packedPaletteRows 0 0x0),
    share 0x2698784946a03578a9a41525263708563947a7159867a1021451820 (packedPaletteRows 0 0x0),
    share 0x208927a3928a65a14a568028957640756183146835756314a013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3088 : Classical.choose (branch_form_goal 0 4 [524, 704, 3088]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 3088] tree3088 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 4 [524, 704, 6146]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 6146] tree6146 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 4 [524, 704, 6148]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 6148] tree6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6152 : Classical.choose (branch_form_goal 0 4 [524, 704, 6152]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 6152] tree6152 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 0 4 [524, 704, 6160]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 6160] tree6160 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 4 [524, 704, 6656]) :=
  from_hybrid_multiple_tree 0 4 [524, 704, 6656] tree6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [2576, 3076, 3088, 6146, 6148, 6152, 6160, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 2576])).mp certify2576 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 3088])).mp certify3088 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 6152])).mp certify6152 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 6656])).mp certify6656 ht
