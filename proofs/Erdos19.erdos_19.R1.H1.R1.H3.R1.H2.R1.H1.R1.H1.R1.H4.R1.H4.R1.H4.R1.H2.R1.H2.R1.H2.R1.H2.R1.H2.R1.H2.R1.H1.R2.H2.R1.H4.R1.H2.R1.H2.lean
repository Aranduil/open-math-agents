import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2592_3074 (α : Type) (reject color : Nat → α)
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
    share 0x623069537a705218a75a08419a457308426a5395486894121316270 (packedPaletteRows 1 0xd808),
    share 0x5790a338a74652431865a290724983082461a338694691127078150 (packedPaletteRows 2 0x2b080b808),
    share 0x5672235410839a89536a54971a4385984a62707a648490121716250 (packedPaletteRows 2 0x2b010d408),
    share 0x7a56931347057948458308619a76437280536494a62892121021570 (packedPaletteRows 0 0x0),
    share 0x09478a6a4573a168a5315620948895893520173829a562146012340 (packedPaletteRows 0 0x0),
    share 0x532689842770a543135740518935780843627946a93a96121016250 (packedPaletteRows 0 0x0),
    share 0x273894a42517620969036a85145a73095268a4685a7568131014230 (packedPaletteRows 1 0x15880),
    share 0x6a5027947378321984589a617736942856a940854a3390121416270 (packedPaletteRows 0 0x0),
    share 0x029805967a38255a46370a819475198697a02437645a51213436210 (packedPaletteRows 1 0x9808),
    share 0x577863a9a085641949674051884639084a72634693a392121017250 (packedPaletteRows 2 0x2b080b808),
    branch [
    ],
    share 0x574561649a80492721a36a8051937a0789236494867a81235035210 (packedPaletteRows 0 0x0),
    share 0x7a368483671523096a5469a8194576279a5483492a5580121017260 (packedPaletteRows 0 0x0),
    share 0x4685a33728352616793570418a87492486579a74986560121014230 (packedPaletteRows 0 0x0),
    share 0x30a645982574039a7605a97825481687034961718a4481232621350 (packedPaletteRows 0 0x0),
    share 0x562a138726738543779681405a593484052a633549a9a0121461270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3074 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3074]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3074] treecertify2592_3074 (by decide +kernel)

private def treecertify2592_3076 (α : Type) (reject color : Nat → α)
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
    share 0x0a95643876750449a143a7598894366891707319286562215013240 (packedPaletteRows 3 0x5520228115402),
    share 0x45a17056762893986829a340739a846475a128175a6071032421530 (packedPaletteRows 4 0xac802600968407408),
    share 0x3876487610a54995a043a95677945860a781a519328562213013240 (packedPaletteRows 3 0x1e202b0053420),
    share 0x46874a927401892a2a6359208717925359368a67354a81031514620 (packedPaletteRows 1 0x9808),
    share 0x493057896363748aa4675a892037290a45812895416561216012430 (packedPaletteRows 0 0x0),
    share 0x58a41018430294373a9697a8443756965a83673a815792012625140 (packedPaletteRows 1 0x15900),
    share 0x5767a89371218a05538602a94a42964187658a96347091023543120 (packedPaletteRows 3 0x364017010b802),
    share 0x761a65a97448058420697423a4358637196552a3918952812037140 (packedPaletteRows 3 0x6041f010f802),
    share 0x3549585686790373aa180745698a6263749224631a9071021421350 (packedPaletteRows 1 0x15810),
    share 0x56487953032576369429701a88a461a3495626a4583981712024510 (packedPaletteRows 1 0x1840),
    share 0x4904187586287463365592a3104635a989a576957a8a61021321740 (packedPaletteRows 0 0x0),
    share 0x7849369765a680745982347015a2a965a14835a4129041023123670 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x364378a4238a698a515470639976a5295768789521a560124014230 (packedPaletteRows 0 0x0),
    share 0x78436957524a032310826549a978a638615765a3781a91042127340 (packedPaletteRows 0 0x0),
    share 0x5a376a9510a2972463569084189753084657761425a974231018230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3076 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3076]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3076] treecertify2592_3076 (by decide +kernel)

private def treecertify2592_3080 (α : Type) (reject color : Nat → α)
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
    share 0x074a589735549a1a2391762086788390467aa189375562241013420 (packedPaletteRows 1 0x11804),
    share 0x768a4552287604387a097163546906a98514935421854112303a270 (packedPaletteRows 3 0x4e008e840d402),
    share 0x93578427170a29a6143a89167564269a58407a86435600123435210 (packedPaletteRows 3 0x4620270047420),
    share 0x082793764245798a9a6693a08153565a84907285a37a31241012460 (packedPaletteRows 0 0x0),
    share 0x357054247a6a3819a8909a628734655860248649a25981213034170 (packedPaletteRows 2 0x1f2007802),
    share 0x08148a7649325791975943a085646a90584748167a5a52312026130 (packedPaletteRows 1 0xf880),
    share 0x4608257a949168a36204a7851892a783605913a9476563521014320 (packedPaletteRows 2 0x270809804),
    share 0x794386693a0495a570578a2163261a90784384675a9562125013420 (packedPaletteRows 1 0x11802),
    share 0x7095a33446390834880527a1661a280465a9a478623591217627410 (packedPaletteRows 1 0x15802),
    share 0x69872a58736a494751720a453a68591370683285916800412312940 (packedPaletteRows 2 0x1b100b804),
    share 0x9876a52419054327a893024186564847506a397689a581321031720 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x94a249273834750985726358178615864a9768a7519560132012430 (packedPaletteRows 0 0x0),
    share 0x264579a74837a9368845a0261925139658a778a5319560124014320 (packedPaletteRows 0 0x0),
    share 0x38068a6460759a7159542378a4732794518054a9126a81236024130 (packedPaletteRows 0 0x0),
    share 0x8643a7293a916476a287593011874917685a91a7256560342012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3080 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3080]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3080] treecertify2592_3080 (by decide +kernel)

private def treecertify2592_3088 (α : Type) (reject color : Nat → α)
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
    share 0x34247a786502839a6a60257658970753a91889375a4561124014320 (packedPaletteRows 2 0x129013420),
    share 0x8a418a649765035267235492519862957a813956728031043721640 (packedPaletteRows 3 0x55082a8107402),
    share 0x3942297a1057a37a5490628a5678078946356845397568121014320 (packedPaletteRows 3 0x5602268413408),
    share 0x4a97a531965368026782418797a52909467a5367345851021341620 (packedPaletteRows 1 0x9808),
    share 0xa7428659730695122a79806348365703846a68349a23715120a8150 (packedPaletteRows 2 0x132015808),
    share 0x2a38a489459087634677602157950a75649864582a9561312012430 (packedPaletteRows 0 0x0),
    share 0x64736038a6258a974a954169a386894a20535193248041021513260 (packedPaletteRows 1 0xf900),
    share 0x76862594a33807463074698387a6208954735a34721a91521015260 (packedPaletteRows 0 0x0),
    share 0x8a93505757a98373a31764921746698140524a95628061023421570 (packedPaletteRows 2 0x230109802),
    share 0x46a858a33145069560732818537270894a35176459aa32921017420 (packedPaletteRows 0 0x0),
    share 0x56a9107685852a69374492136239879437a05863547081021431520 (packedPaletteRows 0 0x0),
    share 0x7242a895671389043976593a8a85372586a7874a652560141012430 (packedPaletteRows 0 0x0),
    share 0x490695687434281aa872a8974645873a509152a7396751032126340 (packedPaletteRows 0 0x0),
    share 0x98732439a68567a69470825254a96a58437917395a6560121014320 (packedPaletteRows 0 0x0),
    share 0x98685367594a0332a297514a67480731469873849264a1052127350 (packedPaletteRows 0 0x0),
    share 0x68479874105a237a6250a894529704386957a783564563121014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3088 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3088]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3088] treecertify2592_3088 (by decide +kernel)

private def treecertify2592_3136 (α : Type) (reject color : Nat → α)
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
    share 0x092785786495a531346a908493678470a6956529487563121014230 (packedPaletteRows 1 0x15420),
    share 0x78412554a7025762096384a941a60658a94738647516a1323091520 (packedPaletteRows 3 0x3e02228411408),
    share 0x294749621a0775230176a5865418078a5264a824569568313034210 (packedPaletteRows 5 0x158029a104d02268095402),
    share 0x25a764948a3982452817205a37829563a5748957364091061317620 (packedPaletteRows 1 0x15900),
    shareMany (0x7a8930642335199872697a8435374656a84048a92750a1012452130, (packedPaletteRows 2 0x1f1005810)) [] [exclude, exclude, exclude, exclude, exclude],
    share 0x79342548522806687029687a59a78076a931a563914561314014320 (packedPaletteRows 1 0xf802),
    share 0x480a672379748aa8901269768a521594806a974a368563123013420 (packedPaletteRows 2 0x131013802),
    share 0x073769432586a7815482a0624859a8706359693a457569121014320 (packedPaletteRows 1 0x15804),
    share 0x85a45067349529805a863246943a936148a742867197a1012326150 (packedPaletteRows 1 0x11808),
    share 0x359786947803a340456a1929a63160487a5327a3548481212026710 (packedPaletteRows 0 0x0),
    share 0x407816548384a936529510a74672959a3412769a368a61028721350 (packedPaletteRows 0 0x0),
    share 0xa82437975a6984476359406a8784516987211382a57560213013240 (packedPaletteRows 0 0x0),
    share 0x7568902a36842745a064738196459527168a37a8195a91023153240 (packedPaletteRows 0 0x0),
    share 0x3908452a5887a66899a2407a4679407693587914356561231014320 (packedPaletteRows 0 0x0),
    share 0xa3984a5725145274986037a7396a073568916a78392861042123540 (packedPaletteRows 0 0x0),
    share 0x63872738790a9a6805a2461a5792034a68591896537564121014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3136 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3136]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3136] treecertify2592_3136 (by decide +kernel)

private def treecertify2592_3200 (α : Type) (reject color : Nat → α)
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
    share 0x5a2069468417973768a5301149a60734a26983257a4693128085210 (packedPaletteRows 3 0x2e02170095420),
    share 0x540a8683754a1a52097156469572a7394068962431a743121029350 (packedPaletteRows 2 0x230809408),
    share 0x087275359704a43467913a894a582834a6501368a25596121081270 (packedPaletteRows 0 0x0),
    share 0x65240a374a6075986807694157548909a563727238aa81231912340 (packedPaletteRows 1 0xd808),
    share 0x6795484a375108893102469a5548198a52432369748a90126326710 (packedPaletteRows 0 0x0),
    share 0x5137948906738a76a605713494519840523aa385692492126025810 (packedPaletteRows 1 0x15802),
    share 0x703a069a1068454754587a6a85976517493056892318923124123a0 (packedPaletteRows 1 0xf802),
    share 0x478072380a3695568591a24a2647958a746016a5387572131061320 (packedPaletteRows 2 0x270089802),
    share 0x9410a7a33629589372a4586267356895473075698a18a0121561920 (packedPaletteRows 0 0x0),
    share 0x6874451059a3a71054a98737485698a024565396821392121068270 (packedPaletteRows 0 0x0),
    share 0x85067836a032452197594381a645a997a2465047586481231017230 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x7a56126120698785745370a194a50794532834859a6981236034210 (packedPaletteRows 0 0x0),
    share 0x284a0337638a941457465189467579a86032a736129580121927340 (packedPaletteRows 0 0x0),
    share 0x493627a35619679258407a1843a7579468a3136a849780121053620 (packedPaletteRows 0 0x0),
    share 0x16689421a735a3439452608852a97689345a4a93781530721016720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3200 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3200]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3200] treecertify2592_3200 (by decide +kernel)

private def treecertify2592_3328 (α : Type) (reject color : Nat → α)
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
    share 0x087a9418850627812a54796a965747963a506547928563312024310 (packedPaletteRows 4 0xac041508228111404),
    share 0x46975901a5467583716042aa9718508a736926345788a1232039510 (packedPaletteRows 3 0x260213008d408),
    share 0x6358790517a645712856a939a28479a42860879a534a42013632710 (packedPaletteRows 3 0x36021b0049420),
    share 0x468473652a80793a607582419592a39543867a67543a81021315620 (packedPaletteRows 1 0x9808),
    share 0x45709a76195864365289a350465a93648a71a319876800212412750 (packedPaletteRows 2 0x130109802),
    share 0x6285a759946a7337653a028149a8782360594287956051014342710 (packedPaletteRows 1 0x15880),
    share 0x5925715a04a38668990a875437658a9742363627194a71021631250 (packedPaletteRows 1 0x11804),
    share 0x98374a25a589265517a63046798423a487697643a18041021613250 (packedPaletteRows 2 0x271013802),
    share 0x7927563a53a984561a842094369208964735a976843341021516720 (packedPaletteRows 2 0x1f1015802),
    share 0x2964578495137a93760a4284987aa37860515a26379081012326540 (packedPaletteRows 0 0x0),
    share 0x58a62985032a8736565172a944a79698436570a9743761021341820 (packedPaletteRows 0 0x0),
    share 0x427a176884a95297431569408a8967385627658713a560231031240 (packedPaletteRows 0 0x0),
    share 0x273458469235a148764798a0256407693815869a571a51032126340 (packedPaletteRows 0 0x0),
    share 0x8319982a29a60575212674a429a86a483795a168539560341041320 (packedPaletteRows 0 0x0),
    share 0x470aa254263791685a9260728745306798546435891561931014320 (packedPaletteRows 0 0x0),
    share 0x742a9884a95735703659a245a28697435068a987631681021341720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3328 : Classical.choose (branch_form_goal 0 4 [524, 2592, 3328]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 3328] treecertify2592_3328 (by decide +kernel)

private def treecertify2592_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x5a968439621258672829a047128479470a538647365701031514320 (packedPaletteRows 1 0xb808),
    share 0x734527827981046531065a3945698aa916789486172a90312462730 (packedPaletteRows 1 0x5880),
    share 0xa687a9938529174232856014a546590643876473589701012425310 (packedPaletteRows 3 0x1e202b0095802),
    share 0x49307a85a4218364983674a73546a701693516875a95a2012627140 (packedPaletteRows 0 0x0),
    share 0x073a2886a9839564296570a518477940315894657a165123a014320 (packedPaletteRows 1 0x15900),
    share 0x69a50637a7465279862345a72a8927415890318a927401043523160 (packedPaletteRows 2 0x23020d808),
    share 0x70933687257a4a56829043753746a4381965259861a9a1012628170 (packedPaletteRows 1 0x11810),
    share 0x35562773988104964a04386918479a470a238584327091621a15260 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x4390a58467826969475048a31724568721a93956172271023135640 (packedPaletteRows 0 0x0),
    share 0x9aa367328584277293259612578a415069876719458560143013420 (packedPaletteRows 0 0x0),
    share 0x955a764723157896825037aa96388704693126a3849301042126450 (packedPaletteRows 0 0x0),
    share 0x3148a89426577262785169a495a864735a8085a6734560132024310 (packedPaletteRows 0 0x0),
    share 0x04a84863596a627174592089a528708391a6891653a563214014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4672 : Classical.choose (branch_form_goal 0 4 [524, 2592, 4672]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 4672] treecertify2592_4672 (by decide +kernel)

private def treecertify2592_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    share 0x56879141057a287454028673a32a499830546185a69a91237031520 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x0762a9517a401849559860431685803769a2382746a941234532710 (packedPaletteRows 0 0x0),
    share 0x7817564a39250854817296a8694a953a6478a1649736a0231031520 (packedPaletteRows 0 0x0),
    share 0x324715689734a4881a603595a691697a581478546a2950132026730 (packedPaletteRows 0 0x0),
    reject 4,
    share 0x31628a0798a5759651a024829871802536a7a276839564134042310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4736 : Classical.choose (branch_form_goal 0 4 [524, 2592, 4736]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 4736] treecertify2592_4736 (by decide +kernel)

private def treecertify2592_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8947a7629204153825623897a2a39873458a9057634401016536120 (packedPaletteRows 1 0xd810),
    share 0x5287a784394a014656058197313a96643872849635a7a0215362410 (packedPaletteRows 2 0x171013840),
    share 0x496a9826370415574726a5183a262358496085423a9601017372410 (packedPaletteRows 0 0x0),
    share 0x4824369a8053179a794a86553764a508196767159a37a2012652140 (packedPaletteRows 1 0x9880),
    share 0xa578536a460928598a73214392678439756071934a6601021413520 (packedPaletteRows 2 0x2b0115804),
    share 0x27524a890a456583905678a53476a89163748634972741012632150 (packedPaletteRows 2 0xb1013810),
    share 0x83a957248a637239173540839a855204679a6748192401061521630 (packedPaletteRows 1 0x11804),
    share 0x7576639aa0831551426a50749943564809126326a98391827427150 (packedPaletteRows 0 0x0),
    share 0x614772a8394a569861897a5044a2875398a68736912560231012340 (packedPaletteRows 0 0x0),
    share 0x857479365694184a5237581096a79806427a34279a6601023123450 (packedPaletteRows 0 0x0),
    share 0x78611a58570a83634935617426393420965885a6942930217472a10 (packedPaletteRows 0 0x0),
    share 0x382965722938a65701683a9845a79740a62529a7654561431014230 (packedPaletteRows 0 0x0),
    share 0x968287207a6983135a69287a4573574361906319a54791428054120 (packedPaletteRows 0 0x0),
    share 0x74487a038725639849506a2796a190a836711a58697562314014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4864 : Classical.choose (branch_form_goal 0 4 [524, 2592, 4864]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 4864] treecertify2592_4864 (by decide +kernel)

private def treecertify2592_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    ],
    share 0x78640138a70a9286453592a71388577169542039a54902163421680 (packedPaletteRows 0 0x0),
    share 0x462794795a8570a2a382368199a65338a0695467345530121816720 (packedPaletteRows 0 0x0),
    share 0x6579062a39245845a98702613a38496748539a57364340121a17520 (packedPaletteRows 0 0x0),
    share 0x869627434039173588574092a7493a076a189338456a92115056120 (packedPaletteRows 0 0x0),
    share 0xa453917884059268a27301a693692779486a3557634530121641820 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5122 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5122]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5122] treecertify2592_5122 (by decide +kernel)

private def treecertify2592_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x73703a93a5456928a16068754195498a8460734897a891221013250 (packedPaletteRows 0 0x0),
    share 0x94847a68a70a3829586a619045365409164793461787512230312a0 (packedPaletteRows 0 0x0),
    share 0x7873a62534469507649278a133a6589483a554832a9980112012470 (packedPaletteRows 0 0x0),
    share 0xa5723987936a12a8646780a92635475864933926a85980112053170 (packedPaletteRows 0 0x0),
    share 0x74069a53708624a45851937a65437984a39093a8154391221081270 (packedPaletteRows 0 0x0),
    share 0xa472548779381a645160a9253371863460788253647950215632410 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5124 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5124]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5124] treecertify2592_5124 (by decide +kernel)

private def treecertify2592_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x68054638145937a6458630915277947a8390649378a901221a21850 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x93650287261a69744533a458668328a930719317a52540715812960 (packedPaletteRows 0 0x0),
    share 0x53728964a5746386328460915645513a8947932158a490172012360 (packedPaletteRows 0 0x0),
    share 0x78693a455897024570a132649356706493a834861a5951221081720 (packedPaletteRows 0 0x0),
    share 0x73872a94586937859a948250756476358a414325a16640112012390 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5128 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5128]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5128] treecertify2592_5128 (by decide +kernel)

private def treecertify2592_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x8835242397407a8671a659813645739730526aa3697a91021615280 (packedPaletteRows 0 0x0),
    share 0x65a54834a2409768653a926147381a105378982a753172014392560 (packedPaletteRows 0 0x0),
    share 0x4a957078543689a2538a569176458721609443a6278601023134250 (packedPaletteRows 0 0x0),
    share 0x76a23586a4289198437054654617784635a94593862290112073810 (packedPaletteRows 0 0x0),
    share 0x6605a84a305472a898319a694728573689408315467791221031520 (packedPaletteRows 0 0x0),
    share 0x77583a842695a1561463508a5493493768a28123479930121024750 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5136 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5136]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5136] treecertify2592_5136 (by decide +kernel)

private def treecertify2592_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x45958686717930a5467190a254a576a091386467348081232a21350 (packedPaletteRows 0 0x0),
    share 0x9953a775262865094810a6375a759472816446318a96a0123813250 (packedPaletteRows 0 0x0),
    share 0x479065468a375829a01a4726598a58347069a976318652131014320 (packedPaletteRows 0 0x0),
    share 0x5816754a83a89605337814959243374962a59314a72740621021680 (packedPaletteRows 0 0x0),
    share 0x8953473694a8259a156073847389246a8759792a614650121014230 (packedPaletteRows 0 0x0),
    share 0x609a044a64a2785351786044736980725369729615aa91231531240 (packedPaletteRows 0 0x0),
    share 0x46232685510a49538597a6475a689738426083649714a0121713250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5152 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5152]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5152] treecertify2592_5152 (by decide +kernel)

private def treecertify2592_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x836549937875045137056a218846290698537434789491221016320 (packedPaletteRows 0 0x0),
    share 0xa6354a7983758293648790a3183596924a762168795560121014230 (packedPaletteRows 0 0x0),
    share 0x838092632847a94650a3567295789743a08175a9468562116013420 (packedPaletteRows 0 0x0),
    share 0x579a75689448074a3468132a36418631a975128365a390212026740 (packedPaletteRows 0 0x0),
    share 0x8480455379a4973051a983674a685632a047a397154391221071280 (packedPaletteRows 0 0x0),
    share 0x24a5a873603924657369128735188967453035978a4940112827a10 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5184 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5184]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5184] treecertify2592_5184 (by decide +kernel)

private def treecertify2592_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x990315a6806174479375029a8648a2780619a437456a61223483120 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x7860298a56a0744930a841935341790a38623542896932115652710 (packedPaletteRows 0 0x0),
    share 0xa6413947750a63395247681586a9834052792973815970121524360 (packedPaletteRows 0 0x0),
    share 0x56379a6725847a542091368586418340576a29746a5a40112829710 (packedPaletteRows 0 0x0),
    share 0x4364578209142a3478a93655978373956a809638752a80112527140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5248 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5248]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5248] treecertify2592_5248 (by decide +kernel)

private def treecertify2592_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x698a734660a34281305786914a4879479085a33498a391221017260 (packedPaletteRows 0 0x0),
    share 0x3882a7893014656457a2614931694759687049657a8942013732510 (packedPaletteRows 0 0x0),
    share 0x0884a4397980154a70a17386565465407a895376924971223563210 (packedPaletteRows 0 0x0),
    share 0x46087a540285a159667439239a76463597a0257394a978112023180 (packedPaletteRows 0 0x0),
    share 0x86579264a83554a1a35089734597a39671847913862870212012650 (packedPaletteRows 0 0x0),
    share 0x638a9585270a9566034729a54a2607896345a378541791421031820 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5376 : Classical.choose (branch_form_goal 0 4 [524, 2592, 5376]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 5376] treecertify2592_5376 (by decide +kernel)

private def treecertify2592_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6146 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6146]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6146] treecertify2592_6146 (by decide +kernel)

private def treecertify2592_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6148 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6148]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6148] treecertify2592_6148 (by decide +kernel)

private def treecertify2592_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6152 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6152]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6152] treecertify2592_6152 (by decide +kernel)

private def treecertify2592_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6160 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6160]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6160] treecertify2592_6160 (by decide +kernel)

private def treecertify2592_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6208 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6208]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6208] treecertify2592_6208 (by decide +kernel)

private def treecertify2592_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6272 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6272]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6272] treecertify2592_6272 (by decide +kernel)

private def treecertify2592_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6400 : Classical.choose (branch_form_goal 0 4 [524, 2592, 6400]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 6400] treecertify2592_6400 (by decide +kernel)

private def treecertify2592_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_7168 : Classical.choose (branch_form_goal 0 4 [524, 2592, 7168]) :=
  from_hybrid_multiple_tree 0 4 [524, 2592, 7168] treecertify2592_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592 : Classical.choose (branch_form_goal 0 5 [524, 2592]) := by
  apply from_cover_form_goal 0 4 [524, 2592] [3074, 3076, 3080, 3088, 3136, 3200, 3328, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6208, 6272, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [524, 2592] [3074, 3076, 3080, 3088, 3136, 3200, 3328, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6208, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3074])).mp certify2592_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3076])).mp certify2592_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3080])).mp certify2592_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3088])).mp certify2592_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3136])).mp certify2592_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3200])).mp certify2592_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 3328])).mp certify2592_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 4672])).mp certify2592_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 4736])).mp certify2592_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 4864])).mp certify2592_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5122])).mp certify2592_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5124])).mp certify2592_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5128])).mp certify2592_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5136])).mp certify2592_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5152])).mp certify2592_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5184])).mp certify2592_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5248])).mp certify2592_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 5376])).mp certify2592_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6146])).mp certify2592_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6148])).mp certify2592_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6152])).mp certify2592_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6160])).mp certify2592_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6208])).mp certify2592_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6272])).mp certify2592_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 6400])).mp certify2592_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 2592, 7168])).mp certify2592_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [2592])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 2592])).mp certify2592 ht
