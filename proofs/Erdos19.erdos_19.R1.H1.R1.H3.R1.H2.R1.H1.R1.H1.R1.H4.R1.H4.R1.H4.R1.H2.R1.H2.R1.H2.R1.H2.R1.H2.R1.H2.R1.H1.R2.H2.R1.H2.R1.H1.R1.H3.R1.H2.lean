import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1092_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 37,
    reject 53,
    reject 69,
    shareMany (0x290738475378ab3416392564ba59205b987486a96912601415320, (packedPaletteRows 21 0x5a008c800d082e810f22079014450222211108088254300e1080d00a60442a011210890474602a21210910824)) [(0x24369850734a964717683564789a50a9857a7328b012102512360, (packedPaletteRows 23 0x454012810940269400c882222070c038424c10ada016c2086045ac0115012a20b4a05a482d211690464602221190914824)), (0x6741a2904a869534b368756487956308957439a80b12102512360, (packedPaletteRows 16 0x2c805d0822810f40219105c480a20550c038425c0c2e0488c0835104a4815180e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2147a309883148ab5683264b5a17b47aa547267012352051380, exclude, exclude, exclude, color 0x548268304a73925125876544ab90a4373b9640a712105716320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x804b09a38453719a37564b275a3a8b5778a4b97212104518320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a8279438b24035889ba76a3352677ba54a152695605419012430, (packedPaletteRows 20 0xbc400e08070113500aa045ca00228170c07842340c220492c20860443009d500ea0244901a302d0914842)) [(0x834796372b240587a18b42a79ba564ba9175a9485609138012430, (packedPaletteRows 22 0x2310158206a801d080e810d300190104501a240d11068823440ae181304818095302054414a0234901a42151816848)), (0x865a20749738ba35413651672498692a83981a755602145012340, (packedPaletteRows 24 0x8c2035009e5015220390104502e180f084b8245c10a6048ed00b6105b022d804eb0035405a8809405692074845a40a90912842))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x4177882a325066183597b296b7a487b53491856304521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09881349ab3720549ba528645656983625a89651a1342021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a38035975b4978986480a3ab183564717452b9b412012712530, (packedPaletteRows 17 0xdc009a1035021a80413003940241222029101236805b02298050a02b4842a3019090c842)) [(0x37204a7318976a5bba594802964b7564725984161011032624530, (packedPaletteRows 24 0x3c401e021e840f402a9805c882a2215108a88254409a180b08498241410ae060ac0295405a80a1221690874814a30290914842)), (0x3b94a20a9753675b845b0483a61345647125b4969b1201261a530, (packedPaletteRows 19 0x1f000f0811420ba043ca022440514028903430218110c02058042a021404e940848842301d0904842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a200a3835626b76b97985a835195647b69a2b9111032725630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27098b751439695a3a6083ba7856476a8751b80113052627130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a84524377631289392a568a7969308676719534b912401617320, (packedPaletteRows 20 0xe00550092500922028842c052da016c0886015ac0155016a02b4a022422d2096902b4605a21090916842)) [(0xab0722734893648a345956957a24806a713a85940612501917320, (packedPaletteRows 24 0xbe0056802ea017420ba040d009e500f202289024211a090304238125ac02d5016a02b4a05a422d208e90244604a21110906842)), (0x90a82a493b7a65243647562648948065713865747012301518320, (packedPaletteRows 29 0x13a009c404e01270043402894054502a2415110a88454412a20570c0b8420c10ada014c08a6015ac01d5016a02b4a05a422d209690254604221150916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a092978625849427566b749b60957136857407312301516320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4728a253937407613a64b089a89656902ba982a65615431012430, (packedPaletteRows 19 0x5e0406840f4087a0144a022440511028845412060617012b680130215600ea8054905a4215208e884)) [(0x2178b94a6b830766a9727301a96b53057864ba895615421013420, (packedPaletteRows 17 0x5c002c40160226600920298a01c412e1817084a8243c049d8108b00551022480d220a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x549432a56a3845a8707652689a19043879684b8132617019320, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x487b93609b7648385695027763852576484560a121031251430, exclude, exclude, exclude, color 0x028476a3591b0a469a1927a1b59356a039a4565123462023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x098286734456146b7ab0565b27274586547b896312031512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7543146987ab0659a63067468a20541832418a59811327027360, (packedPaletteRows 21 0x15810ac023d00a2500b220b8a044302e0845024b6804b08098056b0035405a882d4056920b4885a412d2056884)) [(0x5b923624a3ab807ab783067498b10542871a49254842317019360, (packedPaletteRows 20 0x5e002e8017100b8207c0135402e804d30068a034481a21110c08821540c06048ec2016011a809d2214884)), (0x39a64053189ab67126877b8548a289630a7294865611527024310, (packedPaletteRows 16 0x3d0006400f10078029a1025020228170c0a8215404a9840ec02558022a02d220a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x307a52958a654814837986576a609182a136460412302412350, exclude, exclude, color 0x52ab70937396ba483571429ab59b17327619b06815402142350, exclude, color 0x2951087aa3454b76153484653968478a432916b012062812350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a39620745154653689871a76b58a8762b86a73b812302132950, (packedPaletteRows 14 0x16840f4089a0124a006090304258182308118108c0245102280912816902)) [(0x3b504a9317848768a25b120667a89564726174589014032621530, (packedPaletteRows 22 0x2f80078203c0445082e8117402a98054502a220b104a88124120a085102456803b02256014a20b5014a48252212902)), (0x2a978401b64b437952371b8a3a698564786415290713062521430, (packedPaletteRows 16 0x2c081e022aa01140299103c80ae1817048b8214c09160280b0035101a50012214908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x087218934574a69a37669755a8a048326849a56131206421370, exclude, color 0x024868974a7a08379a928b78469a6b32a169765116342032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3217495b28a106a7380742b9476a065b8485b3715626351014320, (packedPaletteRows 20 0xbc044d400a81133007940348826281312098884c41262057048a80a5b40058412c088601428095240a908)) [(0x8baa6298369073294a4051952b474058653471691717321045320, (packedPaletteRows 18 0x2f8011a008c0846022300574205a0154a016405304878122b0229804cb0065105a80ad2112904))] [color 0x3572986445a01427990267b95605763868b75b8121431035420, exclude, exclude, color 0x369a8125b4548679a2545896076548715638494021371071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a7962376b754195b5a074563945ab25b3a19b8132042192370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013943b5ba8280962a74897ba528b7b915048b655616436021430, (packedPaletteRows 15 0x3e0106811322099011c480e210f084a8241410a2061101436101b02115004a20)) [(0x097743b9b56290a6b5848257a3865187490425895611632021430, (packedPaletteRows 16 0xac041d4026810940279403c808e2411110a8845c302e1089042681853080d8114a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x48365b939b9048a72367a382895b2496b486956011521021430, exclude, exclude, exclude, color 0x4736554a2887178963a752968390a638893a656014127034120, exclude, exclude, exclude, color 0x0158a9453a78632757208a78358967b1279b556413462021430, exclude, exclude, color 0x0538764a4b839695b6b3a92b851a098549ab856211426021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86793586a547419419a3067512a4826783927a54ba01325026310, (packedPaletteRows 19 0x46802310118208c012d4012840d4086a014cc01e1815084782414092d840ec08b6011aa0054416a02)) [(0x47b35948a3661595a6b3067417568271882a7145b801324027360, (packedPaletteRows 19 0x262026a011402998054a00e405312098884c422620550c0a8421409258412c0826012aa0254412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x19a57433b95a4926b0675726592578b35a174a4601321021360, exclude, color 0x247302a7a89681587809a34657a9675b173a269113042543180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b593037876796456a186a49465a89345349a2811012102452360, (packedPaletteRows 15 0x5f0002a017420ba045d00a2500b220088254211e090704256015aa00d4416a02)) [(0x39aa405b6597b4a89273279b465b0a76812b369a5611362021340, (packedPaletteRows 17 0x78808c10450812811122019010450222401110b8423c121e0854c20860122a0114410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2186335bb476734a5a76946559a7646a7923590012012542310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x912b529863471a2a8723098a67540685737a95815645361014320, (packedPaletteRows 20 0xbd004e202708138089c020d08228117300b94054880e40451087860540c2a0490c2026045b008d500ea02)) [(0x8a57b239978b97a3426a65427650ab69813b58695601421041320, (packedPaletteRows 16 0x8e0046102304118081c0155022a804722079010c40ae181704838125aa0114406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a74378b751b0942993b7a8b972958b0623b4a85611423023410, (packedPaletteRows 11 0x45081a804d202a884344086090d04268092b02158048a80)) [(0x08274368b899b0649617baa379129a7806ab3479561342b023410, (packedPaletteRows 12 0x8a0445009e600f220388254120a048d0122604130091500aa02)), (0x08b14375a539a0646878b5b25812368a0672b4835611427023410, (packedPaletteRows 16 0x9c201d402a500d20298a01c4226181304898213c0c0a048d01296044b00915012a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7916858923a183b25a450782567067548a974351ba46321016320, (packedPaletteRows 14 0x1f400f8800c024d0826811540239103480aa085501216101aa0214410a02)) [(0x1349a7958b306a92134065b581762098727a64385681524024310, (packedPaletteRows 14 0xf800f500ba043cc022501320278905c422e091503068123b008d500ea02))] [exclude, exclude, exclude, exclude, color 0xa31b245687897469a90b149a097356b29361a56132b42012340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32bab53994b087a1267870438a96369075b45ab95618152024130, (packedPaletteRows 12 0x3c403e040a805522018905c4226180d084680a3c04ad840ec08)) [(0x742b69ba1472a033b751803293a57054867a67b45615162024130, (packedPaletteRows 14 0x2302074204a045ca00e441111068844c120a085103088094340218406c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29308a56396b187a98a3267a4804586746a2956b14152024130, exclude, exclude, exclude, color 0x28739a989701347ba0578ba38580b75a4a28b56112432042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x269714085738539a393a6243756067a899854a27b014102a24130 (packedPaletteRows 12 0x2e0035081a804b28099010c40a2180b08488245b40258110c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6842915858a9a5629344365770839537251489a01a162342160, exclude, color 0xb69105687b037537479264a1a286505a3796b682119a3032510, exclude, color 0x2a709a863487637076843756b641a3856321b9b112052432170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x256017844b9a668a927091a59b83465789b385248a12032734610, (packedPaletteRows 11 0x1e0106a00b42009803488062803108b8601c091e0246c02)) [(0x087634a9a2506129879a86436577869a0b9241875614132024130, (packedPaletteRows 14 0x2f00475008a045d009a4047120b88154301e1097042b8095b402d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1248a5b7a3b789a7b840657581908b92762374585691624024310 (packedPaletteRows 15 0xe100704155009a1015021a4047140a888544202209510238604c0c298406c02) [exclude, color 0x81b387a2017643a15a0686932905b79b5628156243458012430, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, color 0x7565b347928626a3708a58a945416583352a4ab102012814670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8750254a43767b596ab30a853b568147683a693bb912012812450 (packedPaletteRows 12 0x2c8046201e840740849404c8802220510248605410a60603024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x7965219884352a5786319a28695096383546748012701371520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa6172b433940897735a6840948a907a81b296a1756123b2012340 (packedPaletteRows 6 0x2b020f420ba010c88120911012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x287851b940b8947a103a259a7a04b9a9b245765315213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x783002684362b95574a63b95b731457686849b75b912012518430 (packedPaletteRows 10 0x1f021140849401c880222090c02821540c2a0295012) [exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x08a2043538a7796963867a891946a7258796aa4512012612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06832bb5a9a0378523a4794275637a8b019a48765612451041320 (packedPaletteRows 8 0xbc4035081e440514098604c122a0603012) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x54600798ba798244372536a92b1437963b4643758512015316720 (packedPaletteRows 0 0x0),
    color 0x965a427834617a5891737106a84596758235198a6502342012340,
    color 0x6390521a893a78546873740a5463a749828759360512012462310,
    color 0x82a7439526350873918206785a60468579a647156514321014320,
    color 0x5845240163986a467339747a493078a569278651a012102352840,
    color 0x518529639460863a780674178464057183249a7578a2312012360,
    color 0x8592674042a955497a081649a267356843615847a012031631520,
    color 0x3986279a308a5a284350672465773086a475a8396511421041320,
    color 0x68845a437750937a2909652a418903a87a2967385611245021340,
    color 0x97349a298026786547a0897a82158061743765816513453013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 1168] treecertify1092_1168 (by decide +kernel)

private def treecertify1092_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09b178a662a338b459684287ba7453aa608b4456b512102412630, (packedPaletteRows 20 0xe001e102690134107a040c8816241110878242c0c160486c20b60452c00d500ea2094901a42210912824)) [(0x0a763180b9179b757a583365ab563ba25a8644568212021461730, (packedPaletteRows 17 0x17480b9404c500e1205084982424108a0492c803540528811280892044842230251088848)), (0x267ba780358214575396194b68a936886a1724560b12034142530, (packedPaletteRows 22 0xb010b420aa043cc02e5017220b9013c441e211309018242c0926028ac80760402c0295014a2034904a42151092848))] [exclude, exclude, exclude, exclude, color 0x095178a5238347a638b52a3677a648a748465b8612102412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x076ab936257753594724096693a4541687456ba112032142530, color 0x23b765b1893503b975186872383697a56b456a9012192062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x543a47b961780785398751b492285368ab492b48ba01231021730, (packedPaletteRows 24 0x5d0036201700494804a0434a02a441520208a03c411a120d08498211b2019840cb004540328809405694064905a4219090e842)) [(0x193397546a8b08a324a588b613b7239a95b426755601621021430, (packedPaletteRows 23 0x5e022690134209a083cc002280f12078885c421e209704848211409220248c2076044aa0254412a0254a02a42210910842))] [exclude, exclude, color 0x13a8250464707935ab49a1224736b9a87954ba8571231021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x139a20759a5770863796a9128635ba856584254861231021730, exclude, exclude, exclude, exclude, color 0x4a3825139450727564079383a9869b817895265166247023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76a84039354110682378a28769495a7b475982545611236024130, (packedPaletteRows 24 0x7e003e009a8401110088254242e1093042a81854052a0254c80b6084b022d600aa80b5015a502d2206908b4605a24250916842)) [(0x097b63541b69a268637878405243895574624a798911032524130, (packedPaletteRows 19 0x6802b0813420b9800ca02e4417202a8a00c301e1215048764053041d810ca02a48852422d1814890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71a452026ba83a5953b04397ab645746a8b7260314012712530, exclude, color 0x4809a84254ba79856763294637a4036a3b728b9126108273140, exclude, exclude, exclude, exclude, exclude, color 0x28a3874794504a3b37530b92853b90b74ab7556112512012430, color 0x349b0531738894a78490853a8573564742576ba211012725430, exclude, color 0x9b053876942176245246058735985647871b9a0114032829130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x270859a64367592a69283548a8157170946b49170613803413250, (packedPaletteRows 23 0x17000b10058042c013d082a811120298884c42121817042b8095b202d8114b0055405a502d210e904b4605a21250908842)) [(0x4601583a79839275ba29576aa79582804733a9680612106413250, (packedPaletteRows 27 0x26401308098084c0135201a840b41089803ca02e4403202889014212a0917024b6405b022d6016a80b5015a500d211690424604a212d0914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4352a0753977086a7866998a3569a540869455b121231021730, exclude, color 0x3891507572842b975249a53b4795a4976897406213103413250, exclude, exclude, exclude, color 0x75a698b93b227897634584579bb071462489706113803143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b07839582692431473aa31879953670a74864655712501416230, (packedPaletteRows 20 0xbe0045202e84154109a043c808220910c0a8484c12120256b0025405a882d2416910b4844a412d1204884)) [(0x7139582429b8076b89a34076513a4b5640759a785615231014230, (packedPaletteRows 20 0x7c103e02266005280b9104c80a22811108888224242e060d02448091b20218414c0825801248292108884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a42249893507618763604aba985705a9898756516231014230, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x243a1089b949b73ab8150842787a3557467b9b9142032752130, exclude, exclude, exclude, exclude, color 0x39418a72936854a674328796518770481545657012a32012430, color 0x8354107b24668a9652695735a743036874738a7142102832150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x149a83058a39076935b82b8416b6964b5a0726455651231021730, (packedPaletteRows 20 0x7c012520128409408a9803c808e210d104886044210a061302476403b0825820ea8075101280a91208884)) [(0x187b8395935a0762b478a06b194966a0758726455651231021730, (packedPaletteRows 23 0x45202a8211408994014882e4047120a8881c42261813084281834092a0246c80461022c0115004a0244882241111208884))] [exclude, exclude, exclude, exclude, color 0x4b715072a986875a3928514a643064977894a89132102432b50, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02a8734964a5079b83589a24b879b8a0a328b65121341021340, exclude, exclude, exclude, exclude, exclude, color 0x34721899458689347108672a937a41596274556051236021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a9b60873581067427a32765a883b9a9a607a2896411235025130, (packedPaletteRows 18 0x2f400b8023a402508228117300b94024882e404912048182409258406c0865015a502d2416910)) [(0x75628a3643510873b7140547b892b56b096897426411234025130, (packedPaletteRows 18 0x2b200f8089a0454c00a4415140a890544426211510498243308298214c08a5104a80ad2406908))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x962a3ba84a871359a0582477836557462756986011032452130, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x93770068452856536425849b457a69878a6b24b121031231650, color 0x0274698765a062a83593a4713547a5908596274311412025630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07143a9b48480783a5495a76587a7860a269856211532021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094871864ba3a0862a372694ab84773a680b926856132b1021340, (packedPaletteRows 16 0x9a404d0826810928038603c211e028ac2056042ac015440aa0254a02a4815210a904)) [(0x0849317b4b73905657292954ba6477ba930a25b756132a1021340, (packedPaletteRows 21 0x11c008a4045082282114084940348826404d1203860340c1a048ac20a60442c0214410a0284a04248212110904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x08279464a535086374a2489a815479509a825561136a2021340, color 0x429305a7488793b2a94a805a7553ba89981a706113042521340, color 0x9b6805a4833a8624a195618249a36984526476b013025425310, exclude, color 0x0958b25a879527346347864798738690b893556411261031240, exclude, exclude, exclude, color 0x0b59279b830438475a879943b717a5b02a39b56411258031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x867a230645b07ba31525b8a673a461496809b8545611235024130, (packedPaletteRows 19 0x47002301138024a4054c0125013202b8904c108a061702428093b081d8212c0825101280a92412904)) [(0x2857a3069380763795ab6458479861496a0b84575611235024130, (packedPaletteRows 22 0xb40058202c0816020b00554104a043ca02e405511038844c242e0843024a8095b04258114b0095105280ad2212904))] [exclude, color 0x84b3a059a268798b4139675b692578a0a785256211341032840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9746302b98074a195352876a7b4626802875956116345032140, exclude, exclude, exclude, color 0x3588592a672b96840765197ba46458797246816011231045230, exclude, color 0x659b0389b6245868237493465778934b47986a0111052423150, exclude, exclude, exclude, exclude, color 0x2053871b384357a798b42ab74908974a346759a11250245b310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a498433784735a8952a0278135a368b54a26a456501261021430, (packedPaletteRows 16 0x99804ca026404f140b8423c121e0851024b80a5b20258416c10b6043aa02d4410a02)) [(0x1a4488653799758b93240297163a5967685267486501231021430, (packedPaletteRows 16 0xbc1055202a841541049405c882e240710898215c0c1e0488c80b6085b022d5016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1372a5a346708598a425b166b834587442b6884061231071230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5749632a3596587198a02897437a893a34675a8102412042610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85a6507a4b24b87368a4723519b76206874931a61712103432850, (packedPaletteRows 17 0x11a008c012d2016840b40869404c80aa1215084482424109e0252c806610530415500aa20)) [(0x213470664799b85a6954308527853597834b83797512612032610, (packedPaletteRows 16 0xac100d20068415220490104502a24011049824540c2a049701246405304295010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa1370924833789687b426794568b31a496a48b9012012462370, exclude, exclude, exclude, exclude, exclude, color 0x56399781786aa27844015298941476383a79626012032431750, exclude, color 0x655708786143593a264063798682759424978b9113023421560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x923853617b904764b728b856a86596248977ab295601531021430, (packedPaletteRows 18 0x2780038804a1015040a810922079011c480e2103090a8245c050d9006c2036043aa015440aa02)) [(0x13942b66a7b0785a34755a182453675a8b4865429801231021730, (packedPaletteRows 15 0x1d20126009280a9104480ae2817108788234241a1092c8096104b02295004a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75812089476467583523b5a6b5a48a062483b7a46a12103432150, (packedPaletteRows 19 0x4e201f020f8087c024d20065003202b884544126181309098425c120e085502486404b04258112a02)) [(0x2786b08a94295785a334b5188a94b406527b37161712301534280, (packedPaletteRows 15 0x36800b080f4807a103d021a500d22098a054302a121508498213320198112a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x47382b1aa26836960857417543b97423867499a012016437210, exclude, color 0x65130839679b75476461a87946a054935294878213102423560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2457884318b176ba230ab765937a6b76a14a46585601235024130 (packedPaletteRows 21 0x58102c0416008e900d4204a043c881e405112088844441260915042080a2b20258412c1036040aa0214412a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x273a0b589686193a0482b34567689a474b7a6b9112032642130, color 0x198b76510a2a38152403934a986084578972aa7436162024130, exclude, color 0x7bb4379245162316954878a72549b750a837156605321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07485392584398ab163a6790381a345a829544659b21016564230, (packedPaletteRows 12 0x6c0815201e840f408b9105c480a1817030b8125405198414c08)) [(0x630a7491b769835534782186398965705b967465b721201521430, (packedPaletteRows 11 0x1d022a6015280a9100441120845030a6405308298212c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x72930a8492017a4975ba9b82ba495827a0ab765138341012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x296b10374a9a875589674823437560548693964b8a12102562170, (packedPaletteRows 9 0x13408b9803ca02a281504838212c0c2d9006c08)) [(0x9a6610927b5083983752968b43756758640b48533a12142042190, (packedPaletteRows 11 0x4e022f00554808a102d0412810d202b8212c0c1e0296c80))] [exclude, color 0x26b748439517088760972394b6a051969865b56511237024130, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x632b2a05914367589480792643657a867149768a0911052482150 (packedPaletteRows 13 0x74803a101d042e600f220b9013c482a1093042a8122b082d8216c08) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x26a7053747966983b859642a4b08157a9b7315311a209b21760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x083a761a81a053257928954ab7439498710952875641235024130 (packedPaletteRows 16 0xbc04352022841140869404c809e2817108686034241a109704836405b082d820ec08) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x0b4a16a5974b246a81795527638a04767986a65331521021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x73a92048a61548365a390146b79361b794343675b621025751a20 (packedPaletteRows 10 0x1f1011480a98044a02a40451208848442126090d024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x048673934b8a471b87998262a372084aa496756312916012430, color 0x506741634a4968a4b38609798a21ab94a791580123023523160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3987a84493b209575ba30b191a57bb10745649785621832021430 (packedPaletteRows 15 0x1e022f00894807a104d02225011220690154502a2215104486014109e060d012) [exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a82b4a1ab9250873930874a689170782b9437655b12314034210 (packedPaletteRows 10 0x27080d8089c0135022e601122089015c502e220d108) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, color 0x97b0698a8a1338a1568b762457b3265a576b9a0213021576380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x268740a75a48b194b5039728b5816389a7b9a3755612512032410 (packedPaletteRows 13 0x178086a1035042e810930089404480ae2109104a8244c108e0481014) [reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x703568123878a46a4689923715465a759047a6540712102452830,
    color 0x89984753a61710813a26267a49a2435897554a686501236024130,
    color 0x026380726954853748965962815463a9457a78949513102412360,
    color 0x865a0867493a03637594a95893258297860427566511421021430,
    color 0x8039731253a5896564a2764397653460978645a90a12102482130,
    color 0x782956a13577632a694160858a935658479a75429401231021730,
    color 0x408996a75a8345214724613837846058637632197a15201329540,
    color 0x785744a633257a39288123571956a96715024a896501468021430,
    color 0x49a3991571708753188075423a846087a96648595621235024130,
    color 0x1903a389590712a78687a56375893a18750627545641624024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1282 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 1282] treecertify1092_1282 (by decide +kernel)

private def treecertify1092_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x78a4368729b630951278306475b4a9b0368a39575612125014320, (packedPaletteRows 18 0x1f010f8048a404500925003220490134501a205704898124c05259014c2084a05a41151816824)) [(0x39aa429647236589127830678578a805a64b85a75614321014320, (packedPaletteRows 22 0x684134109a0154882e4041110b88134301a090d042b640530825600ea80b5105a5025240090454603a21150916824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x580614637935389a752a6549a5038267b4a762b122104714350, exclude, exclude, color 0x49562307934089a13682a7865876a6747a95256214135014230, color 0x6907349683a37a521587754a490a89365693885121205426310, exclude, exclude, color 0x04872951576a3023429886a35978b8702987656613541041230, exclude, color 0x853720865a14a5979636745a960462892894396112103432870, exclude, exclude, exclude, exclude, color 0x8a530293a379862718047651a594a5387953a56412127014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x263a83478a42018397a5671958456ba6319835725602541012340, (packedPaletteRows 23 0x4d081a820d4029910548082281710478484421260496c8076104b00ad6016a80b5104a80ad2808920b48152302d0912842)) [(0x0792b43aa846170331a59817b6645957bba376895622641012340, (packedPaletteRows 22 0x1e8411410ba0114a00e4405202489044442e20550c0a8484c2106085103038122b20158046b0085402a88150914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x29aa903536484b971538514ab587594871a59b710232401a320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a274497a018b768b91ba838a69b2ab8947a265203491012430, exclude, exclude, exclude, color 0x5421064a797563968165782428a837837591478103239024160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2799a45057a38374b56a308629146a96768152940613012412530, (packedPaletteRows 26 0xb800f4206a014ca02e44111404890244116180b08488241c0c2a0292c80b6085b00ad600ea8085012a502d2210902b4605a242d0916842)) [(0x39579a028a74087548b6176925621b860241856b5613435012430, (packedPaletteRows 22 0xf10134809a101500aa600f22079015450122415110a8825440a21217084a6404aa025405694044815230291210848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x716934082a8542b3b65087932ab657465276462813012417530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a6049925bba532b5a08634b95647659137479112023416520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x798124056473a538b37985695ab39824723687940612106412350, (packedPaletteRows 21 0xf8407c045d082e440320248a05c481a1815042b8121404ad9016c02b5805aa02d4040904b48122302d1096848)) [(0x46a3720a832b5897984bb754156a9357872318ba0614102512340, (packedPaletteRows 21 0x98406a4035081a820d40289401c880a220f102a8422c10aa0497014a6403ac02d500090434604a21210916842))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x3481407263b8a57649b58ba5708526a5283676b216103513240, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0xa4837b26942a0787a548605b0587696318a5256115342012340, exclude, color 0x5088147aa36743b67386526830b8a7b3576a4a9121205425310, exclude, exclude, color 0x5b9370a63299835a7b92674146a7397231b4a06415102412350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5392a947373ba64758a761b9a0923b27b186906412106512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27598a434a9707669b4510a837b353705a983a9b5612421013420, (packedPaletteRows 19 0x16200b04178086a100d041e804d220a8a034482e090303068125b08158216b00854042882d2096884)) [(0x67597ab283a4456381541097b6297546978b4a950a13031612430, (packedPaletteRows 23 0x16021e900f40289404c882e4055140a89054442a20910c058421320218404c1025803aa021441092004885a41091204884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0972153845370a894b78245a546b98203846746121367021350, exclude, color 0x4083b0821696b3b64178372a9a9797a8265647a123104248130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21834a579456965a867a9318a739a4755476870012021613420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x219b7603a548749938670a5864538571984759a14612624015320, (packedPaletteRows 22 0x2f40058802c1055202e601528099105c809a2047084882104052d9006c20a6085b00ad241491004825a40ad1216884)) [(0x1978a234b4a2067a567860b792378b51a4b13a585625416013420, (packedPaletteRows 18 0x2780134209a0144a00228170c0684834049d8052b0055104a80a5240091034824a40a51210884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x917450635a877268a0b87496281643842a915b6134025925170, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x21739a8834769a9581640679a586757496381a6012324014320, color 0x2649a763524497a897235817104a6789713a65601a823013420, color 0x69a8306b16728998507254374875b952794b635143012426810, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a35827682a704247853956a49a317974168a56113526013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083a46873482a0947a631975a2958b4807261a485611532021430, (packedPaletteRows 16 0x68a034441a208f042b8125c052d8412c1026015ac02d4416a02b4a05a48252216902)) [(0x3187a645b96270a4968a907182a58097a82a97565613432021430, (packedPaletteRows 20 0x3c105d2006804f280491034501a2091102b8605c242d8416c10260122c02d4416a02b4a05a482d2208902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8392107465a46958663a589b6808a49a584325b122103432160, exclude, color 0x4723b89987076b3958420a13b8596579ab72856113452021430, exclude, exclude, color 0x384a873b270a49286a0758b9580479b2a79415611b532021430, exclude, color 0x02a31844688a6b64b7390729537b58b78652156317452021430, color 0x459260827583747430645985ab79b33167492b9182016316750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a05a0b9357124863b177254456b7649a2493a768611302425310, (packedPaletteRows 19 0x4e102701154806a103d041a440b20208825c212e0290c20860142c0214410a02b4a01a48212090902)) [(0x3254a0436b980751278679b5a89b9a73897865ba5611625024310, (packedPaletteRows 19 0x1f000f08178043c01150092500322049014450022201104988144302a0917024a5103a80912088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x694138546780939280765a5627086952364787b311524024310, exclude, exclude, exclude, exclude, color 0x0749836592042a9438245456a75960138a75656611372021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a88b4056b9079521619638a7353a9580b4938655611426023410, (packedPaletteRows 18 0xb01058042c0155202a804930048905c408e1097042b8092b081d820ec02b5803a88114054904)) [(0x3a51b4058b407942866983a17252895b0ba37865561142a023410, (packedPaletteRows 16 0x3d001e020f00934206a084c8812204d090b82134052e024ac2076085ac01d4054902)), (0x2396b4058b4079481613689a7a5a596b0b72a3655611423023410, (packedPaletteRows 16 0x2c1016020b008748089404c882a208910288425c10ae0250c2076015ac01d4050910))] [exclude, exclude, exclude, color 0x724ba9748550378850a9b6870921a7a31286410125314634250, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x487683535707952140986b2529068b7ab486356116423023410, exclude, color 0x895a4373a54721b10857a5b672a8592a78453b9011423023410, color 0x725390a3a5076479b1a9365b85a96b202356756411427023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4b3706148b7089b27a423157695a687a308a2b95613241021840, (packedPaletteRows 13 0x158109c041ca00e405712068423c121e0857030b8124b082d8212a20)) [(0x4899a071846a08b327b42315767b9b769806a8795613241021840, (packedPaletteRows 16 0x4c043500a66007220a8a05c412a181504868211c092e028501256402b08155004a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2b487b19253a7448792398575b6097b19348b56018523031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3770069618485782a9498a6b4a6a741ba63241b213012423780, color 0x29948bb3a60869a27706918a5717045b687a256413238021430, color 0x2338b4a90784496a570a65885a64a83ba856356112521031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39721491438b2a78b4670a86b9698a93778ba391560164b021340, (packedPaletteRows 15 0x1e800f080522029015c5022240308488122b2015840ac1056012aa015440aa02)) [(0xa8772b1431a64a735b9701658298b15a92ba56875603236021430, (packedPaletteRows 15 0x56042701094808a105cc012501711068602421260912c8056104b00a54416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b79844a5b51a264a59279561356972b8279aa2162401617450, color 0x0624877326a10438ba97ab55b69a604a856b265123531012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a47338578b01731835495a64658952a7ba726816502641012340, (packedPaletteRows 16 0xbc010d0826821740279101c410e2053090b8214c0c22029301246405b082d5006a02)) [(0x3a52798649182674a8957b23b890175681974a365601453031420, (packedPaletteRows 18 0xf80178086a4055040a600d280291024482620910c0b82444109e060301256015aa01d4416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x95235183a7141769a7192a89067548649857a4a204362068310, color 0x948724a376750432657058181a608547425695a163132018430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5764006a8b21284b4727a5683b76371548a3145b9412038536120, (packedPaletteRows 16 0x5c402e021e900f402a9405c880222150c0a842140c2e0490c8096083300a55012a02)) [(0x8a7620714b8396a56b4035279b4268749b39a4287a12013438610, (packedPaletteRows 17 0x11c008c040d20168415410098034a016440d202b8815c108a049701256402b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x98314645a9672653875197a8607284529843aa7012523034610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28603943a47157916ba1b768456b469a0689b3745702321a14320, (packedPaletteRows 14 0xb1005820bc0245201e841330098885c2106084f024a8095b040d4410a02)) [(0x184784a3a659829a6302569456465948aa324567b701312025310, (packedPaletteRows 17 0x38801c10450422804f30039403c88260913042080a5b20258416c10b6015aa0254406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3857455278b32836b094361a186084574b7587a162123014520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x382b708a5b79a2619a2b28694367b0458674763a5614153034120, (packedPaletteRows 14 0xf80114208a0154a01e2803120986014242a109304898210405099012c20)) [(0x5244065725630848a372639715b851798409847aa911623031420, (packedPaletteRows 11 0x5e0217008f48089105c120e084d03068095b20298416c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x386598b629a14ba817239a55481a859ba9b5860012043543120, exclude, color 0x8b4725253704363a26b0481179560487976a3a361a123017520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08639474726153873aa258165366803572ab5673b911402a52410, (packedPaletteRows 14 0x3800f4208a014cc012501314098904c44262085102a84854051d9016c02)) [(0x0b8a2644793153835b8267195367906a364ab9759a11402752410, (packedPaletteRows 15 0x7002e9007420ba0854c02a500d20288881440a2060f024880a4404898210c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa507849366975254a612734993a0857364796a38b611204328510 (packedPaletteRows 13 0x15c00ac085601168051300291004411a090904218185b082d8216c02) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x74656b3720851368721499a64806b58524976b9013132524730, color 0x609856374315a24a26743b980796852845a7954113204826130, color 0x4890578ba5237b437a1496a4708652519a27ba612b301531840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b7a841967a93924732850a664539a78113896275651642021340 (packedPaletteRows 14 0x2f80018400c025d202e8405410ba01548806404f14078244c0c098406c02) [exclude, color 0x01a6856b78043297a9b16b73495780214896756348251021430, exclude, color 0x351b877a84a92842569a764b97a514427a51806103032425130, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6b30058a962439b7ba649456728a612739a593ab2712015415360 (packedPaletteRows 10 0x23010f4209a0854a00e440111048602412120843024) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x60374aa64765124988069459585829a338597a9213014513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2617a344a783806793650958b178073a695836175642925014320, (packedPaletteRows 12 0x2c4016082f011530019104c80aa281511088825440921097048)) [(0x0a124a337562809731b5b926817697b8195b86175642354014320, (packedPaletteRows 8 0xc0255201e841340279104c80ae2209102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x75240684295359b97360457ab84a9784313694788b12016316950 (packedPaletteRows 10 0x1f0115804098014880a4055104386034242a1087048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, color 0x3a006946125794a5b6497b94472b5a65427817a213031516230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x24867a43b906a136780759625876407a8b97a184ab13239024130 (packedPaletteRows 12 0x2d0016020b005740289400c882e20530c058245c10860497012) [exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x802a45657499273765ba3b7921a8b03b69a67354b912104314520 (packedPaletteRows 0 0x0),
    color 0x399864a7246170383a57a1859645638922a139875602541012340,
    color 0x63a20843586796a47a8526739155497689a417858012103513420,
    color 0xa678096374a52789a243986745680415a2381a456411302521370,
    color 0x604526874a1a9787635321648a6980357328795a0714102352940,
    color 0xa669358289773123a6715a695468a957093754184702421015320,
    color 0xa9420454668372671887593a3a590753253891247516108324160,
    color 0xa19a73985145a23964827a614566784a958639747602301418320,
    color 0xa704862947065298739145861a848735085619375632129014320,
    color 0x3889763a41548461a5719a28546a209742a493769702301612380]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1288 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 1288] treecertify1092_1288 (by decide +kernel)

private def treecertify1092_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x817922a36b48b905a32b7495745b80547683b4565616371014320, (packedPaletteRows 21 0x11c008c804608030083420998034a026441320228a014422a0615024080a52c0095000940a48452412d1092848)) [(0x762843092875096b13862947b59474b7956a47b55615321014320, (packedPaletteRows 23 0x352006840d4086a011cc0224047102a8214c0c299014c20260452c0295006a20a4a0524829210090484604221290914824)), (0x4251370ab8a96983a23b6065978253a54878643a5614126014320, (packedPaletteRows 24 0xbc4026020a901340879800c8822404f14078904c421e20570c0b8485c212a060101456403b02215016a2004a05a4201208e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34779084a26306725813946a9284957a6a87556115326014320, exclude, exclude, exclude, exclude, color 0x217b3954527a8033ba670657a821081786a3756614524014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287b1034ab4914933a95695b69158786445ba7615602572012430, (packedPaletteRows 27 0x47000b10058028a401d081a8111402b9801c880228150c0a8483c210e060f02498093b201d840ec08358042a0054410a02a4901a422d1810848)) [(0x7852448b3b970976b318662591b58a28712659b75603416012430, (packedPaletteRows 27 0x3f001f01114023940045012241510448811c302a1097030a8122b20298414c08260152c0115006a204501525029241490884815230290914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x23854072497b05683914ba79a137795b6b98565116436012430, color 0x18b7223956434074736bb89976a4b1981475665305615012430, exclude, exclude, exclude, exclude, exclude, color 0x58294a83157097a78b354b9b48ab41237a41860170352124350, exclude, exclude, color 0x28340b59873a73571ab85b43ab98674559ab849102192012730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b5300896a97a2584253963b834715647297146a1411042627530, (packedPaletteRows 22 0x2f80174808a045d00aa280b084a8244c0c26028501256401b02158050b00a5405a80ad281690884815a300d0912842)) [(0x48339a7025689ab7b574083676184564712765846b12012412530, (packedPaletteRows 20 0xc0845080e600722098a054482a2115104a8814c30260913042b8181b0201600aa8095012a30190914842))] [exclude, exclude, color 0x0977685448b38065b82ba14ab967a0a31592729216512017580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x49b100255aba74635a9646347156477924851ba213092712530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98300253526769146782489b79385647a745668111032472530, exclude, color 0x42503673607847869a8518a316b47991785266b120135425730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a71370b284739a593a50665947ba937582593b75612142012340, (packedPaletteRows 22 0x2f00954806a04450086404d10888815c211a0911042b8120405220250c80b6045ac021500094004824230211096842)) [(0x9051350882b53619a64947789a5673a852439786ba12402742310, (packedPaletteRows 25 0x138048a405508065015220589034411620470c0884834211e0916c8086042b00ad6006a80b50132502d2100904b4813230190916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2063579a391ab7ba646945a7608735b9a43675b112402742310, exclude, exclude, exclude, color 0x2b39b18a36019a456054a15b340687958ba3656812542042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3ba49207a4520568736415799b23762981b7958a561643a012430, (packedPaletteRows 17 0x78808c105d2022840f402891024808a20550c09824440c1d8410c0895405a42012090884)) [(0x3689524a49370761a7438026b7a85a265877289a5615431012430, (packedPaletteRows 21 0x78081a1035021a8045300991004500a2111090a8425c12060610c80b6105ac02d500aa20b4905a41251212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3982704a9350768479312867a62552a042a8756615438012430, exclude, color 0x3a8724a5a6940879490488945a0681572789a65113253023140, exclude, exclude, exclude, color 0x6a48417360575a923274635296b06579976b579120134524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524a062736797b8875391856465098147b3861929a10342142350, (packedPaletteRows 21 0xba00bc0115202e8055300a94044882a404d14068823c10860617012b6405b08118056a80b5101a40ad120c884)) [(0x7b23548aa9740768a192603726b13056894a63515615427013420, (packedPaletteRows 21 0x17c007c015d20228413402891024482620550c0a8485421260853012264042c02d500aa20b5014240a51212884))] [exclude, exclude, exclude, color 0x627a83783b1b2714538052946556b7724b6989b011342046310, color 0x3796408451aba6a258097167975862285b67a56123413023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x451073936a5a897a8342849695a726892a64560120318425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x384602a794bb7a8a9161067ba483b9971348a65213627013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4671aa37786280a3928b90ba85b670978b2a94565611432021430, (packedPaletteRows 15 0x26801304178023a100c80a2211510478485c10a5840ac08760142502d2406908)) [(0x317b97416b828094a273a078953870a9b8296b515615432021430, (packedPaletteRows 16 0xbd00352006811140249104c421e208f102686034242a0254c20760122c0294408902))] [exclude, exclude, exclude, exclude, color 0x0362450148a825b32a6879564597987a78a9359121043731240, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x05187494a53a0989a2983ab2877a50938425a65127413032410, color 0x2450304a98ab78395693217689564794b17288b311052721430, exclude, exclude, color 0x34a718098926657a90482928a75647a61974570213013543620, color 0x034789682907738658a52657b8a74612b564756411532021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a30a49b4a79865381746986b1076825869b3a76b10324724310, (packedPaletteRows 24 0x2e002e080b0105802ba402d080e500b22089012c482a211510478605c211e0909012a6102b0215804ab0055012a50152108902)) [(0x2b78a341543605a9615a47195b7087625a3279b67510324624310, (packedPaletteRows 21 0x17c002c045d20268415402898044a022441120268a01c4806091303098122404a58116a2064905a42212088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x097724845a59a28b347a52a8573897a03a98765112431031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x291374a358a0565719846a97086725862539795610324724310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x812a4403b38076a7b5935179815359a28279586a5616426023410, (packedPaletteRows 17 0x11820ba4054c012240910298485c21260614c2026045b00914408a02a4905a42012096902)) [(0x4b98738575907251641039627159a0675a3249675616423023410, (packedPaletteRows 21 0x17c00ba405d082e811540289404488224055102a82114092a0252c0836015ac02d4416a0284904242212090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a9b2037390785714938a2a4867a90381a65256115245023140, color 0x5498023a260736a546a89456b8691523698519b110342152340, exclude, color 0x4973856a25238977086625945a8749894736516011321045320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09582467419678b3a8471982a3752b806572a7965613451021430, (packedPaletteRows 17 0x18400c085e012684134082a011c88224055108b88234122e049701456405b082d8114a20)) [(0x07264984583390a874ba1ab5a3158b841202b5485613527021430, (packedPaletteRows 13 0x178047a4055021e804d300694034881a405312098844c41098116a20))] [exclude, color 0x08469771280bb35a41789359a749b570a7b6356212351031420, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x42513a62a785a789270438965a3a79589486556019124034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1753829b92404a78a17392ab4796ba89763ab7985604312012340, (packedPaletteRows 19 0x5e20070103802ba4045081a8047280690144480a20570846821340495900ac2056042b00a94416a02)) [(0x23881b447530398a469575939a237617a197b8565601425021430, (packedPaletteRows 15 0x16080b00554209a0444882e2815120b88434212d9010c2086044b009d5016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1429871b04ba239a7954b7ab98a987b875a9156308321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b53087a8190ba4139a497254655497ba7a253946910312452310, (packedPaletteRows 15 0x55202e810f40289801ca0222811120888244409e0850c80a60132a019440ca02)) [(0x4b36a9315893b8aa9185824b26550ab397842b9a0610214524310, (packedPaletteRows 18 0x1f0055420ba043d009a600d280691034809e20470c038212c051e0246c8076101b009d500ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0476584b41828097299a7613857a9634032a79485613512023410, (packedPaletteRows 13 0x17880ba4034a00e4051104b8605c242a108f024b6045b0095500aa02)) [(0x082a5b714b9280a9747a586315749a7b037ab9425613512023410, (packedPaletteRows 13 0x114809a10350222805522039015c501a210910468244c0c11900aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x06a384b919a728a321ba713b78b3609b5782656417482023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a2458923976138b6a7049ba72806754817483965141321067320, (packedPaletteRows 12 0x9c044e012a901540239105c4202208d04826101aa015440aa02)) [(0x189b33862a77b58b42475925764045876ab497589a01321041320, (packedPaletteRows 22 0x710038026a402d080a811730069402c882a4047120388134302a0841014a809132019840ac0866011aa00d4406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89765432a87390673586103945387067548ba957ab12142012630, (packedPaletteRows 10 0xb10118409a4025022e804b300b8815c10860617012)) [(0x298b4b8153773068753130426973b045867ab7285616152024130, (packedPaletteRows 14 0xb80134809a104d00926017280b9102442122055042a8095320298410c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8940176ba8575936b8a693437565037483b57a82291014234a160 (packedPaletteRows 13 0x118086a104d0226805728018815c302e121708458122c05099008c02) [exclude, color 0x385b891b580a3797a769b456207a85a59718369210123a251b0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8575128b9617b4630574367574398629168b46a012082342150, exclude, exclude, exclude, color 0x058167a55b946ba79b54375637b89aa23947694210132a32150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x584a629b90837396712685437569075a317b8a597a10142542160 (packedPaletteRows 11 0x1d0822810d30039105c300a1217084280923080d8108c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0b8a7037569498364795a159384286534953863211027527410, exclude, exclude, color 0x749695084556a47b1424a327308697239b165a5120231731640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a27615b229ba943674862b76588a0359315486b5631451041320, (packedPaletteRows 18 0x30801810bc044d082a811540279404c881e404514098903441221085048382144092d9004c08)) [(0x1a820753890746259a8327ba268473680396185a5649165013420, (packedPaletteRows 14 0x704038101c043d202e810f28039015c4226181304848125b202d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x87a210794566b525783643192698405984735476b912301431520 (packedPaletteRows 10 0x2340118408c083d201e8115300994054882a40530c0) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x265497374a038649a10579a751780936a369856812542012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5786347b2690827a79386b8245610946593246572910312514380 (packedPaletteRows 13 0xb8805c105d202a8417280a91054482e18170849821540c060493012) [exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x64580737a52a584374936584957209867127a698b912301612a50 (packedPaletteRows 9 0xd8406c04450212805514098480c10a60603012) [exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0983abba7106a32495b82a6564589013b598a56258321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4987061347a462ba656578b2795108574534271aa813203523160 (packedPaletteRows 11 0x2608130113420ba044d00a25011202b8845c120a0603024) [reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x56042573a288064a8719739492a4349873a463756710125315820,
    color 0x4a97258a42389073856a6287139657519718a9455603612012430,
    color 0x290752364a53a8943786967154680735aa5319727810142612340,
    color 0x5497082369482a5a9283252a697405768731a6946517361014320,
    color 0x92066584763897a743235658a9670a8593a17258a410312512760,
    color 0x8a983562934a7135277468a2149478a9061479355602615014320,
    color 0x8708a3564504375928267369a183465a942567989a10217326510,
    color 0xa37962195875a9463a6a7542576359670187a3945601421041320,
    color 0x7102a234580569a6876781a9287186740358741a5643a23013420,
    color 0x4885a29a6170391832a056729650a945864593815634621014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1296 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 1296] treecertify1092_1296 (by decide +kernel)

private def treecertify1092_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x438a3279654290b312776093897360a4768b96875615251014230, (packedPaletteRows 17 0x9a004c045d00aa6015280a91054808a205104886405b022d5016a20b4a05241151094824)) [(0x2b54a708387b095a13998a4564a988742a0a47b25612135014230, (packedPaletteRows 18 0x2f8005a003a404d041a810322078a03c441a21130906824440926028ac80b5404a302d090e824)), (0x94584ba3238a106738b760b5627580785a4a97455612321014320, (packedPaletteRows 26 0x2740139009c404e102704138089c02252012811540289015c501e2217108b8825c40aa084f030b60422a02d4414940a4843a412d090e824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x876420363189549725ba95481b54867549a45862b901213023610, (packedPaletteRows 22 0x1f8011a003a403d041e810f40208a054440e120d084a8183409199016c08a6013a881d405690834813a302d0914842)) [(0x436a70367184589a2589453a1a5846754b2a54688901213023610, (packedPaletteRows 27 0x5e009e90134103a0154c00a441720208a05c409e180f09068425c108a060d024980933202d8116b00b5403a88094056940a4841a40ad1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x1a59b03636988ab2a58654b9486754428a963b7501213023a10, exclude, exclude, exclude, exclude, color 0x18a943a3845094a26773895a296564475296a65501213023410, color 0x78503066815967b41823597b93587339b7428a2142012435610, exclude, exclude, exclude, exclude, color 0xb96967a35058452ba71697ab934b7a24a357b81103126026590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7085a309b267867a46643195a97619a82135b89a2b12403143860, (packedPaletteRows 18 0x17400f8107c015d202a810b300594024882e1817090b8424b02158044a8054a02a4209180a848)) [(0x7258a0355967987a46103645a184568193674918b421423023750, (packedPaletteRows 23 0x15020a8051280891004502a210110498244b202d8216c08b60152c0255014a02b4a05a442d211690284605a242d090c842)), (0x608a99073752256146743185127bab5698364a925a12403143670, (packedPaletteRows 21 0x15280a9104480a62111102b84244109e0617014b6405b04218116c0295405a80ad210690274605a2415090a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2983079a35765484842b9b9783564776a5b288a0130a2427530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b0914a3a85829b47059693a715647b5948a1a8213032125430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x250186358472ba8546934ba96b20b76583589a467612103413520, (packedPaletteRows 19 0x4d042a810320268a04c44022093090b821240926028ec8096043a80a5210e904a46022211d090e842)) [(0x2ba5760a8453ab5646073b9367436ba54153b4767912021413520, (packedPaletteRows 23 0x16200b01114809a040d00a250131088860442422109304818214302218040b0075404280a1281090884824240a10910842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x39829066148a7827481795a7460257844579345162301a31260, exclude, exclude, exclude, exclude, exclude, color 0x0b848272935970b479a1a24653b470764135b65315129014320, exclude, color 0x25093683b87a946398794716ab715016875b47a012423143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x739a84052a5407684715839ab2a65639850973865612421013420, (packedPaletteRows 24 0x7c403e041f010f8043a400d040e811530099015c42122057048181834092d9016c1096045ac02d5016a20b4885a412d1206884)) [(0x239a440b93810a7852b863477a458178560658725611253023140, (packedPaletteRows 22 0x2f0205808ba083d020e8053280a910348092280d10298604c24261097030b80a5c04ad9012c1096045ac0114416884))] [exclude, exclude, exclude, color 0x097a665531280934115b94ab8a28a6907ab4649122574086210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2178406395a056ba145b72663ab7817076b8a56a13435042130, exclude, color 0x218397454ab456ba66937a5b679b374a76a8b60012021713420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa987335a6741048248105796b284203a889b46735611625023410, (packedPaletteRows 19 0x57002b1015810ac014d021a500f22038843b202d8056b00b5405a88254056910b4822a40ad120e884)) [(0x4287b0343541b8697a107695895a297436935b485611526023410, (packedPaletteRows 22 0x2b00854082a013cc00e5013220790104500220970c0a8425405219014c10a6011ac02d5014a2095015244292054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x497865a393709523b0475a26320478785a43665111625024310, exclude, color 0x6892407517698a43138a527a647568a9a385607122103536120, exclude, exclude, color 0x71b5427854b34768aa524465a38157267315890013062862340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x893703941a6a686540a971879483267a624985622171a023410, color 0x0478a1b6290bb9a2354973766b7a8047639a88a122364034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31895b0465a4697271029546a967b56477b26a188a13032725130, (packedPaletteRows 15 0x26100f0115408b9804ca0264413202b8885c411209090424604230081600aa02)) [(0x8a592306b74149647873489b2a947075669315825611253023140, (packedPaletteRows 19 0x4700230115480aa083500ae5013220b86004051e024ac08b6015ac0094416a0204a00244292116902)), (0x0a6345ab64a4b97279b9305a12736964785b64a27831215023410, (packedPaletteRows 17 0x18401c04550222804522039012c5022204d09088215c0c2e029101266082b009d4414908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4035206b7a29743b796152aa9b7864a76143b85112503431720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0148748179b390a629a8b525791ba38799325784561a524024310, (packedPaletteRows 10 0x3008d2203860340c1a0495012b6041b008d404a908)) [(0x07817b5a4363a07a29947584a91634a70295436a5611925024310, (packedPaletteRows 17 0x179007a041500ae6017140b88844421a2097102882434091a0296c0886015a881d404a940)), (0x03867859b581a0672a94a5a4268437a8629643585611925024310, (packedPaletteRows 19 0x6010e9015408b94034881220970c048420c121e0616c08b6015ac02d440ea02b4a022422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a2813b94685ab49ab86264b8227058aa196556315341021340, exclude, exclude, exclude, exclude, exclude, color 0x0332857689a813791951a549940537279435856416268024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8359709b745b54a810849626738a2785353268476411624023510, (packedPaletteRows 18 0xe901322099010450022095084b8245c10aa0296c10b6045b00ad600ea2035013242252092902)) [(0x9a7ba0366b9497b23284a98597610856728315765611253023140, (packedPaletteRows 17 0x138049c0135202a8115402b9803c882e404114008881c24120908c08a5802288214048910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x569930671528a748145a638a49027859457a34a162301831260, exclude, color 0x6a10206984783a7439578962847a525738496b8152013536a10, exclude, exclude, exclude, exclude, color 0x6a7970a6492b702834a9436a1385478a214b9b8311062423160, exclude, exclude, exclude, color 0x02186494838a9b29b6aa7b322a0b7873a48b256311476023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7543b0782144987a39187596b59462065846b5239612301831270, (packedPaletteRows 15 0x3e081f010d402a9103480ae21170484821540c2a0494c80a6085302095016a20)) [(0x597a308125b4b7ab656a857378a45306894839622412102638150, (packedPaletteRows 13 0x13c009a404d04268115300194054882a40490c068482410ae0617024))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6701a7428b8469b392895763b6427643936a4a90121084371b0, exclude, color 0x3897055276b5694a8634967148247b589b24718012013437260, color 0x610286748b263b9a765148534b4372809b54859012531431260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273814a68a409b1a42b749389ab57175635897a25601253023140, (packedPaletteRows 20 0xbc0816021a9013408898034a0122809108388134302e1215030a8125c052e0256c0856015aa02d4402a02)) [(0x14382399674b46a58a0b9532a9b456547256b79a7a01213023610, (packedPaletteRows 20 0x1c400e021282154084a0144c022500b22089015c502a2107102b8604c211a048ec80360132a01d440aa02))] [exclude, exclude, exclude, exclude, exclude, color 0x3621a74589784a92a0837b7a5617568a7631256401253023140, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1599758374084a25b2469a489765474a327587b301213023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b65908928ba0643541345782a584759068714394a12123037620, (packedPaletteRows 15 0x5f001f4013480ba085d022e804b202a8a04c30061215042181833200d8216a80)) [(0x5488007b4163b6913976352b972a2875967924582a12013537410, (packedPaletteRows 16 0x5c405d201a8051280891004442a2095084382154092a0290c8066084b00915012a20))] [color 0x8465942316b0781973580747b207846267b4aa4212513053610, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x213ab456397a67b46857a8b45b6243a5734b970012017435210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x193b95a3746489a6588a922a845068547a2546737401213023610 (packedPaletteRows 17 0x17a001c400e0226811340259805ca02e4417202884844049d9016c08b6013aa0154404a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, color 0x16745b53824132994b878b45068457b9537818a201361067320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b843542967103259a698a65a348b06a53b8456198621014320, color 0x273a478904569b879a583697a96743563489165102821031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2639a8b479251a8501896b35764b6589a19a82b574012310a6230, (packedPaletteRows 13 0x5820bc0225201a804928038842c30121209084080a1b2015810ea80)) [(0x14a93ba3295a789607b16a25764769a4554173696802321041320, (packedPaletteRows 19 0xe2012820b402b98044882e210f10458815412160851030781204052d820ac08a6015aa00d4408a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x783a4b5ba936217062a73a4637907468276a465185152024130, exclude, exclude, exclude, exclude, color 0x277a39b853579b505a42845681a47b4398b27a9102312014350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x965874a4a831067a843240672ba84079158b758a5611256023140, (packedPaletteRows 18 0x2780138809c204e080f02138083a0835009e600711078845c40ae0855024380a1c04959006c08)) [(0x473b395159aa8078742084396a5890178659a6175621263023140, (packedPaletteRows 14 0x1380098804c2026021a8117300194044882a280710228185b202d8216c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2546a735901787b7820463b75a04b81aab82556113632024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b350467942927643068a51879b275861ab183578a12043913240, (packedPaletteRows 14 0x1b010d802ba405d042a804130059405480aa204709018244c108d900ac08)) [(0x8ba560b1372259847283959647b0785643458176ab12103643120, (packedPaletteRows 13 0x11808ba405d04268107402598034500a090f03036405304298112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18b6395a50586427732095b836990b76a27934b65641412023410 (packedPaletteRows 12 0x1c0445201e821140278881c412a180504298125b0429810ec02) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, color 0x2964841835b9630826543756756b84572984b6a011072572130, exclude, color 0x2ba60937495693285914a7b306a5735a6b37274114204521690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x14263a973280475a07a982ba38580b5439382a755641917023410 (packedPaletteRows 15 0xe200701174084a0134a01a440d202a86054210a0911024b6405b04098116c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x298a3a7b01869836047b769a407865734a6b965142321014320, color 0x09b8847a023454375b997ba8267980528763165112563031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa098853176556924367431853257a6b0a7224679b012401741630, (packedPaletteRows 13 0x13a00ac8056082b021328099101480a22811108888244408e090b042)) [(0x0a24763853668b243712789537859590763b89549a12401541620, (packedPaletteRows 12 0xaa4055042a811720278a00c441e204309088421c121a0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70a49622a9851a7436193765b8630547265a34b88b21801732490, (packedPaletteRows 10 0x1f004d4029980548826281310858600c24160903012)) [(0x0b3475b865a5869436129875a3769017397681342a12402741650, (packedPaletteRows 9 0x11480ba085d008e5013202a8844c40a2108b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x167b30624a59a4bb798571a2b9609765b45918765632123013420 (packedPaletteRows 9 0x38084a012480aa210710298604424220601014) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x0a2475a95804947217a79ab281a56036419a565132763031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x042368bba97043b414879a7a648a2967089a71235612361031240 (packedPaletteRows 9 0xf40829404480aa208d102b8605c242e1093048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x80b204193467a823b929567aa5679569a73753646712104354120 (packedPaletteRows 0 0x0),
    color 0x84a14363659189a29472904a5a684715697a25636501253023140,
    color 0x807a32546389387a81642795546590a7825739410716102412360,
    color 0x549a3061867a754658943a41a7906854773829658921213023610,
    color 0x69760413a828297525a394987a450846743597a8a712103453120,
    color 0x96143a6a387094792049685974a01856772a85636581253023140,
    color 0x6084081473256459a72936537487a658429867459613102527130,
    color 0x492a737a11649584847369a26987185609356a726501253023140,
    color 0x78408539a8657245a236189a6710794a53952a476511293023410,
    color 0x617841378a90425790a3548295707a9683a859175641523023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 1312] treecertify1092_1312 (by decide +kernel)

private def treecertify1092_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x04723a429b89a85027a153567919637673a9378a5621145013240, (packedPaletteRows 22 0x2b20178804a402508128117280290154422e181709068424412260856d0086405b022d6010a80b4a02242151812848)) [(0x01264283737ab4906a4969b547856477926b95a25613513013240, (packedPaletteRows 19 0xd02068045300a91034808a2417102984844122e085503086803b20216016a8084a05a42251812848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4853862392745b0837614758b19b76a9a26b756031142012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0238781a14a33906746569358a5678809856456421521021430, exclude, color 0x0377258498464905691367513276a9208596756241135012430, exclude, color 0x8170358a7a254346839308a36a7856476524aa0221061417230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47a930252843039a836b86a95841b690691a856112542012340, exclude, exclude, color 0x068593735a17a641659308a3a94556476a974a8221021719630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x810a306723b855a4249637286595465ba8446b58ba21301417320, (packedPaletteRows 15 0x4680068415220a9014c4202208f090780a3b402d9012c2095803aa025208e884)) [(0x809352087a6187191374694a28465549726b56346721301245380, (packedPaletteRows 20 0xac4055202e8047280b9011440aa180b08478214c0c160296d00b6404b082d600aa80a5105a48012096884)), (0x07493285a6724b48a58178b6a21ab3905474673a5621158013420, (packedPaletteRows 16 0xac103d020a600d28099104c809a1807084b82154090e0294b0035405a88252092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x61374748a52353989752984465309762982a728021a61061350, color 0x74328b6a357190695b01786ab36094a38a65756112257023410, color 0x015a489393b2637265246a986a4905a767b4a56721351014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b49073574a2ab9214b626939a90437b67a9156123671013420, exclude, exclude, color 0x75390643b21492417352b89679087564a985796821301418320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b48b203aa59965713859024863967856476928b4821031712530, (packedPaletteRows 15 0x3e082ea0154801a105d042e810d202288454302a1214c20460402c015440a940)) [(0x074932896ab5190387143b3a9535ab7479068b545621581012430, (packedPaletteRows 20 0x2a803d201e820d402298054a0264045110288424410a20550c068215c0c220497014468053021d4410908))] [exclude, color 0x085b6395519270662aa34b914a899650763a548132412023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31b47205a63b64889753028464875647b429778921031912530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x024816345b77908b6947968a89b4957035b8665132152023140, color 0x0134645a74995a8237690a52569a56479a5248a321021716430, exclude, color 0x023a6854768940a5433829656a784970872a3a9121153012460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6384597b8960234a85b279147359763ba72ba98921142017640, (packedPaletteRows 17 0x15c000c02552016821540839012c241a084b030580a2b400d840ab00a5102a482d210a904)) [(0x05668254a98310b3147498a2742b5876450a7b363921371018620, (packedPaletteRows 16 0xbc102d202e840b4105a0114c01a500d22098425410ae061702466105302156016908)), (0x05697a5103751473982b869a6437b2896b78a6b74921031286530, (packedPaletteRows 15 0x56401684174105a0154c0264055140a88454412e1211042280a23020d240a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x546071036a13a837499287649738295a7a24329621051851360, exclude, exclude, color 0x426a9b50396b76a87307a515734a756a9845680112032125630, exclude, exclude, color 0x0b5176756198a5328ba89346199805aba839b79221362031560, color 0x394a9a74b86207280187665a98705a9385b6956112652023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0876503a486536892749aa432797a82669a8449121031271530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8299ab3537a4628b1368207465748a94978a4b675601136014230, (packedPaletteRows 16 0x8c405d400a900540299800c88264057120b8883c422a084ac8096102b021d5014a20)) [(0x42a79358b29a6528a381604765183499428864a75601135014230, (packedPaletteRows 18 0x1f4017880ba4015009e500f220b8605c242e108d048a8184c0926028ec8076103b02095012a20)), (0x4a8793682a3b6258839120476517b49b4a8924a75601136014230, (packedPaletteRows 13 0x15410aa0414a01e4407108988114211a0857024b80a2b2015810aa80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71582852a3667b847206a8343a69ab6757a4864301241015230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x296856971a20a78453a48968721636724872996105514042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02485379476318659316465097a8979b258b92575621341012340, (packedPaletteRows 17 0x18400c0215042a8117402898044a0224411202388154122e084d014a64053081d5014a20)) [(0xa1489036b692358a678b472a894562897ab96a7b5b21041712340, (packedPaletteRows 14 0x2b8007840ba400d0802601120208881c300e084d030681223200d5006a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x014853b67637805435a862597a9b976ab729656221341012340, color 0x349265097657843653875649850a3897b138684112204721350, exclude, exclude, color 0x41335799748a08378ba428ba9ba99237827ab56021541012340, exclude, color 0x847240571a93572a37a584296a0968575914860123103839120, color 0x310964ba465926b9a387a92456285b405839aba021341218360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9667353a830ab852b70b87a456a8023673ab824121721061350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0354828b9326769a69ab405814a38576b49869a4a912032142630, (packedPaletteRows 12 0xd001d082e820f14058823c3006090f042b8182c09158110a80)) [(0x07567a84936a5801398b1784843922635704a5671912431026580, (packedPaletteRows 17 0xf480ba083d0226500b140a88854422a20930c098484c212e0605024b80a5b202d810ea80)), (0x08556a202398b7654691796574351983b74647893912032172850, (packedPaletteRows 17 0x17840aa8045082a6009220a8a054442a2115104a8810c242e0917042180a5320298114a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025880373a64678a7969453146a997518a49a39512302125760, exclude, exclude, exclude, color 0x08863202374178b64b7ba65b4375a5687174a49512032152830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72935a4b52788a1384296547b6a840a7b684573b6401321015320, (packedPaletteRows 17 0xf8081a1015022a6007280a8904c442a205309058424410a6060101496404308258110a80)) [(0x3294b9638a596b1238b04765a5b29745398ba5435601126014320, (packedPaletteRows 19 0x46201f008548049400c88262215108988144301e109504868213c0902028ec8076103b021d500ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x218b4a67935688327b0476537b8552a8a685b56401731014230, exclude, exclude, exclude, color 0x5739928349245a78430578181ba7284796456ba102135012430, exclude, exclude, exclude, color 0x56248373146457358a071a66a957a769455469b102231021430, exclude, color 0x893a06574281aa317985b25ba890438a684b356421591014320, exclude, exclude, color 0x58234a69514b218984a364965b0768459562a64301291015230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036a65131349b79879a978a52487a5806b44a8b68921201b21670, (packedPaletteRows 16 0xe005e100e84074103a041d009a600920268902440ae180b084b8242410a6028ad00)) [(0x05614578a32527087b38364594ab5682ba0b84a339211a3016250, (packedPaletteRows 15 0x562012a013408b90124501224131084882342126090504278183c09199008c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3049407a79b5ab428965476589ab6817ba73668152204127350, exclude, exclude, exclude, exclude, color 0x016b5734328980b85a4a334a62a78940689ba79221371016820, exclude, exclude, exclude, color 0x526407b4aa82975a039768315497128469a3739121056461250, exclude, exclude, exclude, exclude, exclude, color 0x095754037678445b37a592ab958236ab98463a8161021321670, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b69357a8317b443156a427b64a93280a735974a7921561012560, (packedPaletteRows 13 0x17c000c2045202e8117402398024880e20510c08848540c120494c08)) [(0x0564657aa9980673418824591432527345038597b921139012760, (packedPaletteRows 14 0x2a900d300791024809a240d11068845430221215084880a5b4019840cc08)), (0x0861354867587b93576ab258b4a9627084372ba34921145012760, (packedPaletteRows 16 0xc205e020ea0134208a0445008e600322038843424160853030981254050d8414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x516a6023838a6739854b8a248b374569ba69309221071471620, exclude, exclude, exclude, exclude, color 0x056a59648170963197743a5847a586409238639221381012670, exclude, exclude, exclude, color 0x036651a1789a39767a045948358745295289449221031581230, exclude, exclude, exclude, exclude, exclude, color 0x4a678303519a45389b2749615b804619a71982b025237417830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26373b452aa08b89716047659a157170928ba8265641536014230, (packedPaletteRows 14 0xb08118208a104d021e500f202a8a01c480e210908498241b200d8406c08)) [(0x7192983578a062b8273047656b3a9420968869275641531014230, (packedPaletteRows 16 0x3c4056101f010f8041a105c88262413110a8602421220857030b8125320258406c08))] [exclude, exclude, exclude, color 0xba2637248b1083731a254764ab6779a5834a556051621014320, exclude, exclude, exclude, exclude, exclude, color 0x60ab43b4a93a621635564a971b3509877b59450172204127360, exclude, color 0x653a98a6778329413747038378692981a64650b152014246530, color 0x0627115b6a8b247328380a9b4a63985685ba656231451041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x605a308293641547a81362475945687a25675698b921301712340, (packedPaletteRows 8 0x9a405508265007102986044212a0611014)) [(0x068a1b73b4a635475389a9b05645679632423798a721021421350, (packedPaletteRows 13 0x1a001a802d0826820d402898044a01644170c098485c211e048f014)), (0x47850324293a689b37b98b975aa5390b71818ba75612412012430, (packedPaletteRows 10 0x13100982089401c88022801110686034121a0847030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x376061915935827a45b8907864567b958473929021341841360, color 0x29730b5b65a58a34986782675b078139a7b3265141642021340, exclude, color 0x4878039365492a896229578a750789565264765113413023410, exclude, color 0x3792485854b0879475839b07aa95b0a2989ba56112347012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0367154b93752608497798a5b4197a861b0864395921532021670, (packedPaletteRows 14 0x2f01158043a04450086600d28069104480aa2093084b8241410920609024)) [(0x07164568935a270869b8a364a4816b8a1505439a3921352021760, (packedPaletteRows 14 0x2b01178047a803d201e804930048a0244126181309098421410a20617014)), (0x0348657353b726088597684b149b3974160a4619b912512027580, (packedPaletteRows 9 0x74103a0124882a404d108a8814c212a0853014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a87520234bb8a954767b64b1376453a95ab449312012382510, color 0x3a2707a4819952a50387651b487a9b45b583789124013453210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0978354b5a2689a3251ba07984b73179483479a569120123275b0, (packedPaletteRows 10 0x340158208a0424808e205709058422410ae0615024)) [(0x052815434636a7937a6a8094b4978679a837a9848912251021650, (packedPaletteRows 15 0x6102f01018045a102d0212500522079010c442e2103102386024210e0907042)), (0x0a761503b89847638b7839652498357a39b479653912201521780, (packedPaletteRows 11 0x6011a8415410aa04250092404311018814c3016108d024))] [color 0x2ab64a3735580417b467562956b7497575216690132130234b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a94433892270613872829a6b2679698450746b85651351014320, (packedPaletteRows 10 0x2f0103420aa043d00a64413202488824421a2097048)) [(0x38246992b310a7ba17842065a862b05486774b395671381014320, (packedPaletteRows 14 0x2710078209a40550222804d300291034502e240d10248484c212e0617024)), (0x09897a28b3370612873b39a643ab96a8950a7b285651251014230, (packedPaletteRows 11 0x26020684094089a0114a01e220910868825410ae0617014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a47b343aa752b6a260718675b39657875b4265113452023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06439759a13b2a7126a6b2ba598a04379574a56421651014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x49367704828533a591289a6945a572893a68a5675601124014320,
    color 0x28568093734a270683795a4856479a1a46096a255611235014230,
    color 0x1748a632427a30895987a5069537a405817a15845632612012430,
    color 0x25417402879348a59a8538a724a6754039a759a66531192012340,
    color 0x062a43587289670593a82456a79748a9410749a65611325014320,
    color 0x9182a34687a570526371204765a539120a8857a65641936014230,
    color 0x60497713aa852386592366548579a380417a98414012502127360,
    color 0x01479329873a80a375665a8985a474a5920982755621631014230,
    color 0x056945834718384a2137967038839727a2945456a912016265430,
    color 0x275a4069389787259321a047651a83692786a2595641135014230,
    color 0x0a298394798317053a175457a847a658490845a95621321014320,
    color 0xa6278079254307891386256789a5694a7503956a5641321014320,
    color 0x056a387449312107425389577a158973860897a56512462023410,
    color 0x38a17025749885a26380476529147459a189543a5661326014320,
    color 0x78a99846432750a61458307256a2678360a783576521145012340,
    color 0x723a8597984360a72630746549528340578a84695611126014320,
    color 0x8395a4562a608513682079659783a4a097824a795671231014230,
    color 0x01478342569a07637a9a849535a71895a10795a65621234014230,
    color 0x6a743860975851a22386909541a53284976585468012031214630,
    share 0xa39b60474983085712683879657ba348a70794a65621126014320 (packedPaletteRows 2 0x2b4015820),
    color 0x058924a3623a73859815608aa79511a97353867a5641624014320,
    color 0x6a9230572493856a364a8965796a408257442a895711301412360,
    color 0x48699078a583a6a29137648515a29075389347655621124014320,
    color 0x2385927a6910a3981a33804567a89045867a94685641261014230,
    color 0x7829379a9a341258a316245068654874257825695601631014230,
    color 0x4387302a29837a9564791065a8546968157a96715812042162340,
    color 0x46a4691057899382762035a8859a72876a4357467a12013234610,
    color 0x24a739859a76a8835124605712a76756398638475601124014320,
    color 0xa5874036696853538297415634729068a73913a729122a1071850,
    color 0x1827247598905a623180476584791a90478459625631635014230,
    color 0x1a0376325889a7983a268547a549670896a269455641231014230,
    color 0x650259386280759721378496a3981196780278a65641a34014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2066 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2066] treecertify1092_2066 (by decide +kernel)

private def treecertify1092_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x465b33892274807692a7518436a91b47a518b96a5610256013240, (packedPaletteRows 19 0x26801304158083a805ca02e440114038841c410e205504898184c091d9014c20560452a0212410908)) [(0x3744105b26839847172699834ba957626b5b97815620153013240, (packedPaletteRows 19 0x56021a900f410aa0424882e4041140a88434240a1091048a6805320118408c08a58042a0294414920)), (0xa684305283b428a9b41931746872964298595b725610351012340, (packedPaletteRows 18 0x2b8015a00ac4056081f010d4206a0104502e240f048b8185c09260256c8086043aa01d440a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x026a83a055a76518697946269374819a9738147123502123560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8427a0593a73bba431b4627b956171467946527a5630512012430, (packedPaletteRows 18 0x238011a008c804620230411802aa404c80822805090a8424c108e0612d0026405b082d5012a20)) [(0x762a328374a7b06584b95b593a39b9a8615a64785610425013420, (packedPaletteRows 21 0xf8206a4045081a820d4081a0124a022440320208a014480a211308418094340099004c2085805aa0114406a02)), (0x72b940362a937b7445ab98752669a14673a45b695620513013420, (packedPaletteRows 22 0x1f00454208a0854a0022811110a86044242a109103018121c04a1a010c8016100b00a16010a8085104280a12410902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a57993688b307b241538b57273461a78687b1525610245023140, (packedPaletteRows 20 0xae005e0826a015480aa1055042a81154026901045026241311098844c4126205702438091288254046902)) [(0x2a83b605896407ba154139a683b157a32472a3685615426023410, (packedPaletteRows 17 0x58084c014d202a8113280b8903c212209170307812430825810ec02b5804a881d4048920)), (0x4657823969a3078142ba85b6173463a69b92a8535620145013240, (packedPaletteRows 16 0xbc0135009e500f220790104500a2093090b821540c22048ac2076040a88254056920))] [exclude, color 0x3b5a408216b79283949175a67a8a9b479156b56120435031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x82430b9357a659a1b138217a58a84b32b894a56410592023410, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21564b487ba303a4372a5873169a367a7544975a5610621021430, (packedPaletteRows 20 0x2c045d4022821730069403480822817120b8884c422e20910909824440c220250c8086102b02255012a20)) [(0x21563b458437079b392877831b98b63a894479865610621021430, (packedPaletteRows 16 0x2c044d022e600d28069102480822815104a8422410aa048ac8056102b02115014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x394180397a52a29b74765bab5879ab958245956410732021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb823ab134584759563786732b75a4380745649a121206461830, exclude, exclude, color 0x968b097672978ab46323645a1849b8a7374684a120412012790, color 0x23640659aa5833a89479386985a689624289a56110421021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x419630a97b6ab789325849458a28aa6198a27361561032b021340, (packedPaletteRows 17 0x9a004c40261023004f480691004501e120f084b8214c04ad900ac2096011aa021440aa02)) [(0x23965b489b830735842961597b479a713731b5285610b42021340, (packedPaletteRows 13 0x118206940348082281510498424409219014c20960152a0154414a02)), (0x41a690549387b78432ba787a14245a9587823ba5561032b021340, (packedPaletteRows 16 0xbc204d2006804d300694034881a404114038904c30261215084a6405b08154410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x04197286a53238073a576598767a68692831756142541012340, exclude, color 0x4216b049896387a3a87b7984659671b678391a7120324014320, exclude, exclude, exclude, color 0x76325065179b654ab5143a7694ba0827a973290124103432160, exclude, color 0x3487aa815b32074941237a55986587a72b4588b012314026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21379046b4818ba649a359a868ab9a8979a683175610243023140, (packedPaletteRows 13 0x5a002c041600ae900f300794004500e121708436403b0215500aa02)) [(0x315820b4a4379b7649572356b87626597276b9585610413023410, (packedPaletteRows 16 0xac404e100f00434801a0444c022501122008a054302a121508498242b02298054a02)), (0x01482369b8367a0149b2a5986584b98a6a351b86561b243023140, (packedPaletteRows 16 0x7c205d202a404f140388854409e180d0487821140c0a0248c8076043b009d5004a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, color 0x062977533671540b45a3456b59a7b413849674b219126023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48217b8753a9041b9424a983957ab5a81932756013752023140, color 0x65a3207a581b86746819563b1a0827832645770214305432810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x384689ab29b447173580175a7523ab4a9a1925b85602531012430, (packedPaletteRows 17 0x7880ac0145201e810d300694034881a405311098842410ae0496c8046102300a1500ea20)) [(0x167722948423b64915804597358749672a839b715603581013240, (packedPaletteRows 19 0x56009a840d4106a043500aa404710828815c30221097048a8215404a99014c20a60452a0294404a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x49187042723aa568575862965856833826a1765130741012340, exclude, exclude, exclude, color 0x4718508a74b9aa234b94829578b93738a215b56130271021340, exclude, exclude, color 0x12467b4b83297491858674b7a58497357ba1956032851012340, exclude, exclude, color 0x47183493956a77b293785268590819589162b65102647023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5473a372806921436791a29654a75848a967516810321045320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1642305a79240876479688745ab589496a5a12595632317012340, (packedPaletteRows 15 0xe0807010d4106a0435008e241710888485c122a0851012b6805b202d8414c08)) [(0x3b49792a87ab05834b576a8561127462b936937b5610145012340, (packedPaletteRows 13 0x7c008c405d021a8051280991004501e220f1042842540c2a0248c80))] [exclude, exclude, exclude, exclude, reject 0, color 0x26a907b27483a84994b6413688b3a18b3796b56110276013240, exclude, exclude, exclude, exclude, exclude, color 0x29a7431b83970a94866b852b469585b138a6956110243023140, color 0x90840735318769b3459683572279836498456a5121205621430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a4897457903a17834b785652a485ab15b86562321a7012340, exclude, exclude, exclude, color 0xb0452982756736a4739b735697a1a0963a4988a151402312470, color 0xb5534693606846932b2475872ba395714a193a11702140276b0, color 0x01792283a1a3737ab868091947a887b9a269756432641012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a809b7674b9468473b689aa83277a29129a4b75610136012430, (packedPaletteRows 12 0x3c40150422404114098245c0c12048301256802b2015810ac02)) [(0x4987237a395b0582b26849671a3466b49a2645715610135014230, (packedPaletteRows 15 0x5d0826811340229803ca002280510488485410a2061101276804320218110c02)), (0x27584395b7a4048562a98b351932aa694384b7915610127013420, (packedPaletteRows 13 0x5880ba4035081e8211280390104502e18170846818532015810ac02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0633784489a8a06a2397a36794b329b82ab9856114126024130, exclude, color 0x04277b63618a85bb74860524575876298b36765131342021340, color 0x713682a84629043a437a139a574678218476556052581012430, color 0x368ab378a14470549b635217565476745ba82b5120213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1483a37640a689b7798baab34749286871b2456220136014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb139502a34894564a17078652693146797854962a521035612430, (packedPaletteRows 13 0x17c00bc805e102f04178087c010d009e40510c088243c108d8410c02)) [(0x413858a034076595b67254687b698b173698b317a610234724150, (packedPaletteRows 13 0x98021a102cc026440b108b8825c210a0613024280953400d8112c02)), (0x4951603a34a746586970285473a25b97a2a165978921034712630, (packedPaletteRows 14 0x1b20098029a404d04268103220688254302e108b024b68033082d8116c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0895471a436256429570aa5398986721a36797a123041631240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x391a0a258b708447586b47a98972a697118273955642315012340, (packedPaletteRows 15 0x1e200f0413480ba0814a02a4415202088804411a1097030b8095b08058116c02)) [(0x3419092485b7497a38615a6965238a87489a65125620631012430, (packedPaletteRows 18 0xf10178408c013d0812804f22008a03c482e1805084b8245c1086061101286400b082d8116c02)), (0x982727b743406a316a50a824681a51067a3569875645312012340, (packedPaletteRows 18 0x2780138809c204e082701158028a4045082e500712028815c302e121708448245b082d8104c02))] [exclude, exclude, exclude, exclude, reject 0, color 0x427309835aa837934a7a5989a17662618749256120418012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a7239b4ba5305849346562a8b186278621287655610315012340, (packedPaletteRows 14 0x1f40178804c044d082a810f280791004500e20570c068485c21260611024)) [(0x8a250b5a69274625927b6167a35ab3879b536475b714301481920, (packedPaletteRows 13 0x11a000c80460802a01342099101c8086220110448600c241a1089048)), (0x562903281495b8727683b4758282596917537456a710314064320, (packedPaletteRows 7 0x5e10128201140b8605c122e0853024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0475b7893a127063a86469a82465867bab38756121342021340, exclude, color 0x037174948ab2981b7a68092a49378a7998ba756123b42023140, exclude, exclude, exclude, exclude, color 0x5862713954837672397518424689a5483745690019021461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a77895b938036715a4398a273b882ab6a7245b5610419012430, (packedPaletteRows 12 0x4c405d201a8057280690104501e210f104b8604c0c06048d012)) [(0x2367437279b405838493aa592bb679b57182b5675610418012430, (packedPaletteRows 10 0x22840741069403488022809102a8485c12220615012)), (0x7b486397926b05831483523a893278ba6a95246b5610415012430, (packedPaletteRows 16 0x7c403e081f00574202a0855009a6009280a90104501a220d10898604c212a0843024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073b4ba4839298b7255807aa7585ab92573ab65113412023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0494782636a0797b53359a61857598a89261756231486012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95b72b0943256a5936417685869a70367a4627137012401312450, (packedPaletteRows 10 0x2301138025a045500925017220a9011442220915012)) [(0x372894a647630258a738b256692b7b7a8154a8b75610314014320, (packedPaletteRows 16 0x3c014d402282133002940148802281312098884c41262049090b84234122a0617024)), (0x426706a3825a9376354538767569a1537a87425bba10412012460, (packedPaletteRows 10 0x1310138408a40150422500114088604421260855012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x657310ba34296584ab5b4867952780476ab823714812301621350, (packedPaletteRows 11 0x3e801b010d8025a084d02224413108b8485410a20495012)) [(0x6425b0633487a559b6818567a857b097a73281649a12301721350, (packedPaletteRows 11 0x5e401b01095004a1025022e6005220b8885c412e20510c0)), (0x6029a098355a7695b6316547b7a628b7a732a1984b12301721350, (packedPaletteRows 8 0x6c011ca00a441511088422c12260611024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0284a394672699a5560a83657a9856a79345265113412023410, color 0x567a4b53426167ba82753a341546752b5637497010312024610, color 0x8360364582a73a59319a862798a645762598467140152024130, exclude, exclude, exclude, color 0x6b004b3342596a968584a524138a5671a628b98123012a13640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89620873b9397515a73b25a84789aa2892153a875640145012340, (packedPaletteRows 12 0x7a404d0426804d30069400c881a4041140b8883c21060617012)) [(0x3747b9245605a989a13197a66a351a67591654725620432012430, (packedPaletteRows 16 0x3c4046081e84034107a045cc012440114088905c442e2117104b8813412220611024)), (0x823297653b09b713b6575a2947925b397a17563b5640a41012340, (packedPaletteRows 17 0x11a008c4046102304118088c01352006840540299805480822813102686034241a1083030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x3594602687823a495785484569917a6792a193876510312012340,
    color 0x4398a024778a3a35975962852689793285172a866510145012340,
    color 0x4592a9364a875076763858102a318250a912a7856517436012430,
    color 0x14a7403259732694829a4386a5867a8615913a876520519013420,
    color 0x437580187a93a3977259481a63962355829a4685651042a021430,
    color 0x2497801a6a53a3978732487594758538a361a8526510241021340,
    color 0x7328304a998a07481659513721965a8525a743686516427023410,
    color 0x03274a5949818736569a49a632a37822057862976511456021430,
    color 0x1297357498a230a46a48341875a462557873561a5602861012340,
    color 0x04897395a9137206367842a7854658a595a216896511342021340,
    color 0x138843722749a04369135a68752989a844a968155602571012430,
    color 0x0235684a49617a054728a375a796295a831597866512143023140,
    color 0x2479165aa83546396477a29183297584a1a924566500136012430,
    color 0x4389027a8743a359715892965a5624898a3a63786510147012340,
    color 0x203761a0386a4589453729565972a9427a6825748a10136472130,
    color 0xa718340a34091627a6568759459685871823795a9610243523140,
    color 0x018695346787a5a14937a8954a7695087932a7616522341012340,
    color 0x764a09523498a2866875128359812a7561a374569510413073420,
    color 0x433a09767824a735916788923a6592a9552a94876510418012430,
    color 0x3968045a4529a16797a432657239887a62a658975610431012430,
    color 0x57842890418706a53647a6259a3183567a2637986910412532410,
    color 0x755961a0360684329a4937582475343758a67954a810218427610,
    color 0x0337952a588109751639876a6492aa83918796355642641012340,
    color 0x062569a17284a78934582594a793274403a473568a18106356120,
    color 0x09a620876238873493716765985463a7548239a15a14102412360,
    color 0x568704293a9578a446328675a5379456792748516910132012430,
    color 0x35876a94294a36938127a836a4751407512697845601256014230,
    color 0x892668043553744529174568a45320a73376198a9012108726140,
    color 0x918784283a4937147367459a6a2983768a3652185602561012340,
    color 0x1508a742966047946837428aa789186a729715a65631392012340,
    color 0x4709587392a46865493864a7928a72751387a2595610316012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2068 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2068] treecertify1092_2068 (by decide +kernel)

private def treecertify1092_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x427b560923846072a61893857b79b461390837a65612548013240, (packedPaletteRows 16 0xbd0055080a8057300394054882e404d10498180c05260254c80a6085302155014890)) [(0x367152046943807271a9a98576b8a36486b89ba45612537014230, (packedPaletteRows 19 0x56042f0105500ba0435008a6013280b8841440a6181509098425c122a0296d00b6405302115000910)), (0x064b8a523978587623a84370a53916a79281a7b95621514014230, (packedPaletteRows 20 0xbd00564026900d4206a083500a65005220488854412618090903824240491a008c80b6084b02152106890))] [exclude, exclude, exclude, exclude, color 0xb398269346072a19314a05b7ab4649a662a8956512531014230, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2647b4361795ab569036a4b3956073b381977914212a023160, color 0x3b467524783a2a15b10a8b7497368746268a456012531014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31b7a40a284730792589692ba7b6596b0a79b3845621314014320, (packedPaletteRows 17 0x118804a804520068103402684844212a084d03068094340119010c1055402a80a1220a890)) [(0x095b134a2497629a637b874031a67765a182a5765632154014230, (packedPaletteRows 21 0x17a009a10450426811340239805ca02e405111028604424220611014a6805b202d8210c0295404280912052890)), (0x17239203a94b7863a8b947a861b470ba968914755653126014320, (packedPaletteRows 13 0xf4206a011c808a240510888600405099014c10a58022a0214040910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2864745358390717a26309875a79904a9485265131265024130, color 0x265383844976a95892690473b71b86173928556041215013240, exclude, exclude, exclude, color 0x31a250388b5a964b2042968b8a5647a6b458398421013613520, exclude, color 0xa3248b75278a6a362b810457460467459738656113528014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02678453669a1703ba4997838457b3ab053b9164a912421025670, (packedPaletteRows 14 0xa810540279403c88164057120684244122e061301458095b00956006a02)) [(0x01687954658a4807a937723534a856a90237516ab912391021680, (packedPaletteRows 17 0xb48089101480a6211310248602c210a084f014568053022d8056b00b5015a502d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025a761598648a75347840664a8247137245a79312631021580, exclude, color 0x02658537b794798a8b44914963904b73a426569821512012780, exclude, color 0x026a7539486897b188509341629436639275b59112735026710, exclude, exclude, exclude, color 0x0468536b49703a5782ab3741625790832ba5739112863021860, exclude, exclude, color 0x06877523ba6480728a6b494186643a137ba26a9321b12013780, color 0x07733541b561907ba4875241868b40a82465b56612325024310, exclude, color 0x0768509a4b63256a47429349baa96b23b764a49112051271650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524800ab3a9445b5a27634b838197987a13827656b21015713240, (packedPaletteRows 15 0x3e042a9011280b910044412090f030980a5340198208c089501324425210e902)) [(0x713a6905b398544651084657b5287837924817636a12024723150, (packedPaletteRows 17 0x13900bc045d02266007280a9105480a6281312098844c40ae0916c1036045b00816012a02)), (0x6740928353b754492a95a06b13567b793a71b9648021014613250, (packedPaletteRows 16 0xac0115401e840f410394054808a2085102a8214340298210b00b5014244212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x5a9b8208956766725072349861a9b61b657a89a321017318520, color 0x08a784620459b574a465263b94386a293618bab121032136840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7052418926b869742392a18b8975609b463750b135401351420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01473498975a5938a346387019b62a78745289466512621021430, (packedPaletteRows 16 0xc205e022a841740879103c8096281710838484c2116090b042a8185b20298206a80)) [(0x4759664337a1508b13a9b3804528b570756865a7a912124024130, (packedPaletteRows 16 0xbc083d080a8113280890134501a241711068841c302e0617014b80953202d810ca80)), (0x324499ab1836074b59a68015a3b6735a0597b5966512621021430, (packedPaletteRows 17 0x7a003c205e021684114102a04150092500922049014444262111030880a3c04919010a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4236593375989611ab770ba49a8653b59475656012724024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0435556816a931974976043a92677a982764584312124025130, exclude, exclude, exclude, exclude, exclude, color 0x0a865136a254b654894108a4b26a5746b4962a8312031b21530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a30996714262847685a367084456789b87b2359b012013453210, (packedPaletteRows 15 0x57001702135001a4055042a81154028901145026240709036405b00a95014a02)) [(0x034a2ba37516695b15982890468b7469a976b4355613215024310, (packedPaletteRows 19 0x56800308074808a043ca02a4415202b8905c442e209310278483c211a0905030280943041d8044a02)), (0x816b902a3b9827b4a7697038ab456947664823a95a12013463210, (packedPaletteRows 13 0x78808c200d20068401300b9013c440a180f012b6401b0415500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x374682b9a7321985b973489a8517a0a8792a147b5601234014230, (packedPaletteRows 13 0x158803c0434c01a500d22069011448121208c8056045300ad5010a02)) [(0x48538069274570a3671bab8919a46b79691273855623142012340, (packedPaletteRows 16 0x8a804508228113402691004412a121708478244c10aa0615014a8092b02295014a02)), (0x0156338076259458834a4936b9473564727a9468a821012712530, (packedPaletteRows 12 0xbc040d0206805122098a05c421e181704866402b00a95016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa89273593b806713a9656ab72598b859b7a5465101236024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17a2246b5944976921527786a20b7963579a156304153013420, exclude, color 0x95844833606742759625437415a57858976237b101312028940, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218734956459a336a205738997368b876894276a5601214014230, (packedPaletteRows 18 0xb10034081a0134a01e441120248885c412a181708498240405299016c10a6045b00ad5016a02)) [(0x783156574ab226a683047951384a7b47a91248565602136014230, (packedPaletteRows 14 0x1f0051480aa10450426805522099015c4126084101436404b02255016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x326598717a94684658396a1864045a94583a747102123023560, exclude, exclude, exclude, color 0x432986817a308217b0576ab74170488ab637456153625024310, exclude, color 0x46978b98a763195a8024a962ba56a6585827b56101254024130, exclude, color 0x247683b81b33a7129092468a9ba697946782b56103814024310, exclude, color 0x4283569915487460734857395467a9a97185656102128023140, exclude, exclude, exclude, color 0x035bb831627965347a052a94565746627a91b741a103292b130, exclude, exclude, exclude, exclude, exclude, color 0x0a9766398413258247059a85365746726149886151032427130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014723968a7347b595b765ba98ab3463067b68a35621215013240, (packedPaletteRows 16 0x8c4006100302114801a040d00a250132202890243022108d03096802320118210c08)) [(0x8453092b74622065b9851ba896a384793806ba835612146013240, (packedPaletteRows 13 0xf880ac043d2012840728078483c212a090504218183b40158206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47398b4a98b05713579209a68b74588074a675612123a024130, color 0x374956b27938945a5484013b668371891b96556021275013240, color 0x485b83aa913370579849075b224609812b79856113245021340, color 0x01879a83472670aa64329688a42927809268a56431316012340, exclude, color 0x7638593284a95a5b23ab468941ab46701ab6556021215014230, exclude, exclude, color 0x0476b6435284ba9837580a493576ba76815ab59121034687130, exclude, exclude, color 0x0a7673824734ba5954254a8a34b130678657356121265013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017435095a98612684a63245648ba8a9bb39a1587921203583160, (packedPaletteRows 12 0xac085e00ae804920258424c122e085503076803b0411810ec02)) [(0x6b8a2450345b76769309285b8319446731598b3a9021015318620, (packedPaletteRows 15 0x3600ae900f420ba0454c01e4405140289014421e0609014a6803b041d810ec02)), (0x6209783b355496a765876a4b1b867047241972b5b523105412360, (packedPaletteRows 12 0xaa1015022644011043860442422061101488090340298112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4736854ab057196a320a695329a8b0679426b56171235024130, exclude, exclude, color 0x015869743570a27588a7994851a4907349281b9321243013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x564601a1a9786879582b6b4895075aa396b177932120353a180, exclude, exclude, color 0x07a646b2859926775403b541864956136b24989321013513270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3479862836190bb97370149865b980b76a48176b5621234014230, (packedPaletteRows 14 0xf01158024a405500ae441320288825440860915042a809532029820ac08)) [(0x01393aa8717296286b462059b4678564769574188751032425130, (packedPaletteRows 16 0xac405e0206a01740899401c480e21150c0a84854212e090903036405b040d8112c02)), (0x3644239758b94678350829341ab8357468219657a601012712530, (packedPaletteRows 12 0xbc204d201a840d40849015c502e181308488212b20118108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3875aa82975b4b375913a14b3a9754425b81706201082412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a082487b3951a5445638b4021396ab7ba96492a9012031218530, (packedPaletteRows 11 0x5d202a8407408b94014421a2051090784234109e028d012)) [(0x36089547798547621763209b6586ba5a8b4b42985412031218730, (packedPaletteRows 13 0x78803c0404c02e405312098844c4112180f08448245c10860615014)), (0x16288327b47390b54ba60735a139a47a09b7ba285652145013240, (packedPaletteRows 14 0x740178801c0445401a90094206a0835020a501114088904442222093042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b084a7763597b4176306246982a598aa462b45812031218730, exclude, exclude, exclude, color 0x8473590938616746a04a251a938264a82465970512031218630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b3a0744795793883ab38b52968a09ba94a82575651412012430, (packedPaletteRows 9 0x17a00ac80450806805320268841c241a0901014)) [(0x7261849a423b3057ba57087291ab890ab19b23655653147012340, (packedPaletteRows 10 0x1f00515004a4034c01a500d22088904441222055048)), (0x3472203aa7981985b897687b4a89a06b994ab5615651234014230, (packedPaletteRows 12 0x3c4025402e840d410790114480a204d090a8420c121a0601014))] [reject 0, reject 0, exclude, color 0x436b23b79864705a7840a183b7a6897698a6756121423013420, exclude, exclude, exclude, color 0x096245683b57028ba89a365b75ab80385a16256141243023140, exclude, exclude, exclude, color 0x76804572586138a34a28716a96467596b514a5a021023137420, exclude, color 0x7b1929b4a6239376894367b8376750284756156051254014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0613483b2745b9039ba7a5948479a3a8075a928b5621572012340, (packedPaletteRows 12 0xbc2035401a900d4206a04350092600320248a05c302a1217048)) [(0x123704ab6954a09296a3b6714875387b9759126a5632156014230, (packedPaletteRows 14 0x2b08038084a041ca02644011100882543022109504878215c0c220297012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45a208b38b406717a532a58b364885a49485b65171237024130, exclude, color 0x4a2906331489ab58b54b8698920571632198a56152346021340, exclude, color 0x6a53038356409785686a4b82469ab0248751347112421023560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0648154679970ab71a5687b984a963b40239581aa912527028160, (packedPaletteRows 9 0xd4202a01248812404310458481c21160607014)) [(0x0a97153643780668495674833457aba5023658198912428025170, (packedPaletteRows 11 0x55082a820540219804ca006240310478605c210e0917014)), (0x04588573a61708754196a438346956a402391647b912327026150, (packedPaletteRows 10 0x22a00540259404442222091102a8604c24260613014))] [reject 0, reject 0, exclude, color 0x93480279760a928ab8756396a287a4803975a56141623013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x091753456260946988745a42753970735218989612438027160, exclude, color 0x08275343a82165b56b04a94a134ab3b3462a8a9612518084210, exclude, exclude, exclude, exclude, exclude, color 0x40728b336a975738553904659864789b75a4280121012412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069386753229061853387a49b7153a78641972855642514014230, (packedPaletteRows 11 0x6042f010d4206a043500a2601328088843c302a1097048)) [(0x28970b3562706b4987a3194b69581b57018362975641253013240, (packedPaletteRows 12 0xac08452022821328049100c80aa22150907824540c2a0295012)), (0x28a5b23764907847850356b97918b6058189b3575641213013240, (packedPaletteRows 13 0x15a002c4016008e9015300a94054882a4053140b8905c41261809030))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05368b83587012ba343ab65a926375a028ba765141624024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x4352703846925902796a867a7a4568940a1786545612a31014230,
    color 0x8927a4382a439076568a26105737a950529975686511436012430,
    color 0x7183640272968a839a4304395834a6547857a642a251012517630,
    color 0x61274084a3854529a9873079a49a5685657a23688921013613240,
    color 0x3287440197659684593aa756a9475069881563a96512321021340,
    color 0x0965234513a97047a98a3765294a67850a8176526511243023140,
    color 0x9437a08534a90671852628645aa79385980278596511236024130,
    color 0x34a87582a47320659614183765795a88a61253795602146013240,
    color 0x936870435a84a45327a94298758a90761715268a6513265021340,
    color 0x293195a8a763389565a4a4238417a564776852194001062712530,
    color 0x58071693346a497846283495937260a766a54827a712105253190,
    color 0x2a664029375856893503489619834564798154a24a71012712530,
    color 0x097452a92536368486346310897a831467594752a811072512430,
    color 0x37680482472920a5535197a69a367a96089a75646512134014230,
    color 0x972420395458a66984036827a71594675168a7498a31012512430,
    color 0x412a9637845876849a90a326a5782759863984a50621013513420,
    color 0x0893a1988627526437a24a67182754870a9463756915301451320,
    color 0x05a248a997682a05724689732532967a0349758a5611415013420,
    color 0x4869037527989a25753a0862a6143564715679848231012416530,
    color 0x39765a2484322807a840a956a743907a891856a76512531014230,
    color 0x95263a013587565679a8974274a89047642786136011203423150,
    color 0x0a943a78653591623782403a46957564727514a9a911062724130,
    color 0x54072a34732989653658481069a6974654776925901203181a230,
    color 0x5327087a75213948a16990a16896a65478a492634612053837210,
    color 0xa59463828963120772894726271584a5938974615601356014320,
    color 0x958764a2237a78361918359aa183940677a298545602165014230,
    color 0x0548502aa72746783936415a64781a68793627a88912305135240,
    color 0xa94063753a67a935980329841684357469a185478421012712530,
    color 0x730a49475889363962108735a816768a994a751656212a4014230,
    color 0x8aa3426437208947650769513587690a379256185612541013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2084 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2084] treecertify1092_2084 (by decide +kernel)

private def treecertify1092_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a16378b2872929b3975954ab48a719048747b385652315014320, (packedPaletteRows 17 0x15c00bc04550812804d300694034881240510c028240c09260256d00160442c00d5014908)) [(0x14765703824a996382a9b6a539157082719a97485623514014230, (packedPaletteRows 18 0x228409410294034881a404f12078885c24020297012b68053202d8116b00b5405a422d2090884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x7a956035b58749687463479146278a969318b60221103213540, exclude, exclude, color 0x8ba4108663980ba25737251a639595ab8045659124132026830, color 0x453797a59874a6529a83846164275a728613760021103213540, color 0x8310a673458624776856901456578b34921b7a0132052421360, exclude, exclude, color 0x80534b952318542976837a9b867026b55376497121401643280, exclude, exclude, exclude, exclude, exclude, color 0x07a873946542968289b86292574903571b78356341156013420, exclude, exclude, color 0x50270a73344578a59384694b6869b54775819b8162201621530, color 0x39467a987bab46b742a36146277562a9b319780021103213540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x485a70b73386458b2a567b5ab3a93478216482736021106213450, (packedPaletteRows 19 0x56802700815008a08450206404110458604c2126049301496802b20258052b0095404a80ad2092902)) [(0x025a4384bb7691789a6268a287649058773185645621351014320, (packedPaletteRows 18 0x2b4017880ba404d080e601528079011c482e1817090484234052d8056b0045401a80a52094884)), (0x7b523a06934980729a1581b76844985ba18743695612357014320, (packedPaletteRows 15 0x5f002b2017480ba045d008a6015140a8845440920288c80560152a0294040904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x0249a873249630269ba7845ab51367805789a56312564014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a31850959848ba69525b9ba0682a9271a498b0321403213450, exclude, exclude, exclude, color 0x83b79463a3567ab7802741ab6907b84a8153656221154014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016986534b4787b657397ba934279a08443952162921521014570, (packedPaletteRows 16 0xc2034c02e5011140689034421a20910c038244410aa048cc08a60142c0214056940)) [(0x016583547b9367047b694386842639b30a3842192921521018560, (packedPaletteRows 20 0xac013d082a804b28059102c80aa20570c0b84854109e0489014a8095340298114b00b501525029210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0351861757a6708a4b9967485b9b70236941549812246025180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x077a36094a62458863aa87b5466874b328176581123024213a0, color 0x06976574b4a180759b3a9a4b933b40731529449221561012560, exclude, color 0x0725a803464953574541689657469791367a876132201821350, color 0x06975454a6839ba89a7083426a7a634395b1629821521014580, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70b26309aba445a79b8263156275a496b934b7656921103513420, (packedPaletteRows 20 0x7d003e010ea0114102910444422120b08498212c09220291012868043020d8050b0085014242012090902)) [(0x6953480a9a3845b4a2283b132670ab48658b146a7921105613420, (packedPaletteRows 16 0x9a404d082682134089a015c880e405114088842c0481a00ec0275803a809d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0xa904679853a742496653886a8706a214382670b521103213450, exclude, exclude, color 0x02581a3464a903a754867a37b67485607692556182132024130, color 0x8379639874a45a82726a515267a65859a146760021103513420, exclude, exclude, color 0x78540478b939a46310428a34a392585a3728909112051253740, exclude, exclude, exclude, color 0x36867038a54b57a29b794217a95b86457b96307121103463520, color 0x510486a37796794925687a353905a7439671a06221401513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x045178b363742809b89aa3787495396457052a793912152024180, (packedPaletteRows 15 0x352012820940289800ca0064411108988234301a1217024a80a5320298116a80)) [(0x08597476136aa6893b1569a874a93580793238b7b912152027160, (packedPaletteRows 17 0x18404a80450822810540249801c882640491403890244412208b08428212b20118106a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x025368a953418091987a76848597465046a7979612152024180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x239175024873ba7568598569a5289927a7469a320631106412350, (packedPaletteRows 17 0x178403a10550206405714048602424121097048b82144051e0256c80b6045b00a15016a02)) [(0x23987502b3754a36983a6578a52b872ba146a97b0681106412350, (packedPaletteRows 16 0xbc401600ae90154083a015ca026440320248a02c481a22090c048243c09259012c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4812734397698515b180675a34b67b6865b7465102235024130, color 0xa23804a5971789a4973018645638a9618372a95162042621340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8395b932aba65a685458652891173264a318906201406142350, exclude, exclude, color 0x428935297630a9868547ba89637598217485956103461012430, exclude, exclude, color 0x90a57547378696825354a873954279126984706231106413250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0179384034827539a986625745658a6392637918b921041612340, (packedPaletteRows 10 0x2a841522078a02c211e090b024a6405300a95014a02)) [(0x0197a358a5466309b83947b896828735a8432a595612b14024310, (packedPaletteRows 13 0xfa000c020d2006840f28079103c809a2809110a8603410955016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x60829493b4a3486716a57867a309b6973b6a4b0112204729310, exclude, color 0x4379607612a5a6876148457a842084595983208123103532170, color 0x014757029838395698b92864566b75583b617ab321041612340, exclude, color 0x6984a7525b9570128b46a7540498573167485a9123326036120, exclude, exclude, exclude, exclude, color 0x065a89b481702a2972a9787579a564341768556421361014320, color 0x8a30b282536431768495b68a58765934453670b171021745320, color 0x5773605485236972893894a50983769438712a0121204614350, color 0x3967a4b947a280353175b46576359ab52367910012142526340, exclude, exclude, color 0x5a06ba432b3783b9462074567ba569276a91880121041762340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4177a32b6b43a72b86b38a98a460572a68362ab75601841013240, (packedPaletteRows 14 0x2701134081a0134a01e440710838824c12020292c8076044b00a55004a02)) [(0x30aa5576b627946984438574596290a7618623a78721103413250, (packedPaletteRows 19 0x7000f1017480a9805ca02a440320258904c302e121708478244c108a048901448095302218056a02)), (0xb392508646578b5694975378b956078241428376a721103413250, (packedPaletteRows 16 0x3e005e802f00978020a8014a00640490c098484c05260252c80a6044b00a95014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0298487413aa73a1974059b7a55a46797b52a65132162024130, exclude, exclude, color 0x56279933812a598ba5747a58067458137584984201361067320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036965b35327174984577928b478328069441983a921561012570, (packedPaletteRows 11 0x6102f0107420891034481a210d102b824534029900cc08)) [(0x0863453bb39a1764a4582a78742a8980264519a66921591012570, (packedPaletteRows 15 0x5e200308174807a04450092600722028882440ae1817090b8424c0919900cc08)), (0x076a450983165714697395872487338b9a4b46931921201328670, (packedPaletteRows 13 0x1804ba0124c022500912058602c1216084d024b8095340299014c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0759608538687493a4964a72467a8479a931549121205125860, exclude, exclude, exclude, color 0x016857bb3258a7836a927643a92708a39a8b559321561012860, exclude, exclude, exclude, exclude, exclude, color 0x98702b43ba2a49867b8591763280a64b496ba56231169013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0169257484b8a36983320aa45b9478ba9538a9147921071315820, (packedPaletteRows 15 0x5e102b011540869102c808a280512028845c109204870145809334019810cc02)) [(0x05617598b82807a4763b2a942ba67a480837a4654921145015620, (packedPaletteRows 13 0xb480aa101d0406404711078845c300e120d08498241c05220246c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x04a83859327083ba775b4a874954a780b24a865112132024130, color 0x016653835972482975b07247918b3673916b4a9421035416820, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05659942805a39632a7b4a29673a40137a46949721145017620, color 0x3085926266871754a48179678aa70863473560a152401349520, exclude, exclude, exclude, exclude, color 0x07a506a1827b97a26b594b65763b5a531b7a439421031514720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x290b834827a7953a9458a96457879038413782460651102412350, (packedPaletteRows 15 0x56101a8113402b9401c8806404d108a86034122a084f024780a5b202d8116c02)) [(0x7399a0527445b66874246ab42578023b71a6273b0631106512340, (packedPaletteRows 18 0x2f0111804aa801d082e811328099100c80aa2815120a884444116120b084880a4b20258112c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a1b33891825a4b5628ab596b39706a162ab565143462021430, exclude, exclude, color 0x31465952770368659b8a876129b37647938b256021894042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0783245922107a8798a695a89a735678a356956142451013420, exclude, color 0x7695837856445810b96217b33a45986945327a4102016327510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba71578938b8605736a49b7245375894b0624b53912231021870, (packedPaletteRows 11 0x56801282174089940548086220d1029860441096048d012)) [(0x08b6159a73b847016534538a94ab3283490a96543921625028610, (packedPaletteRows 14 0x2f40035007a40450206600f280b9105c8086210b09078424c122a0845024)), (0x03a7b58323ab68295b4947a89427b1607a5764ab8912418017620, (packedPaletteRows 13 0x15a00bc8006100e84074103a0414a016440d140b8823430121203024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x852608531970a6864a435651ab9b465048956b9132213023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0795274aa9376a84b946360b15b43b5a784b137a5621126013420, (packedPaletteRows 13 0x18400c024600aa900f4208a014cc02e4411202289034301a0851012)) [(0x9058708636521547a673b72a45627a496631a9848a21301412350, (packedPaletteRows 13 0x13a009c404e102a841741039402c882e220f10878815c242e0297012))] [reject 0, reject 0, reject 0, exclude, color 0x293a49a88425069a89206ba578035965143a856131426013420, color 0x80571672953458b98637458ba90b7634689126b221304142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0497358aab2608ba5183471467378b39653286ab6912512027510, (packedPaletteRows 9 0x18044a1025008e601328099011c482a1215084)) [(0x09384579a7260976a18a35145ba5768906325a89b912312025610, (packedPaletteRows 13 0x95008a084d021260072803910348092280912048882441122055084)), (0x013685a99a7805a3825b432453ab768506385b1a4921421016820, (packedPaletteRows 10 0x2f008d40278a03c3026121308478243c10aa048d012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83a5058692347583707b44657965484627385b7112012426310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27148bb7234398a48768a595b4a395ab758a73b20601102512340, (packedPaletteRows 14 0x2f100d4107a04548806404d1108884444112180d09058211c091a028d012)) [(0x391579ba7384565b2665b9ab349280473496b32a0621106413250, (packedPaletteRows 13 0x13420aa043cc006404f14078883c421e20510c028424412220849012)), (0x3248526793a485ba978b6a1534779a25392713650601106513240, (packedPaletteRows 14 0x2b080d4802a104504125009220b8904c40a2121504898215c091e0291012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x714922593694aa7854a865a47838072527a5906831106513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x345a428699238a04792a074587a59603758985735611261013240,
    color 0x0346845a9726370529a7983aa76a3896089512675611245013240,
    color 0x259158073869736a4a7592a564895a487a7362840631102412350,
    color 0x701a9809434625189a13655a86764a58736257a44812302726310,
    color 0x4305925633822965a77a859a7151807238724a1606a1406143250,
    color 0x0a35676a39542801819397467a496415a60428a56512932024130,
    color 0x72013598a4759a62587465a34837528a7896a2740631106413250,
    color 0x530a726929a5938185434257a9518037664731a90671402142350,
    color 0x4a39875229438a35367a9812846706a82652187a5601145012340,
    color 0x3677043821a489a545089796157a82965459672a5a12013263410,
    color 0x570a72932385a19a4585a64938518072334621890661406143250,
    color 0x465803253a4280a92798a96579a46927860739585611143013240,
    color 0x0824237996a818a7657405a794649837a5a176386531521014320,
    color 0x289550268a63a546879742a45987a349817398460631102412350,
    color 0x239740637a8a7598367592152a440397aa8612340651106412350,
    color 0x30890127257a769865384851976a25a497646357a812301461320,
    color 0x5a132096842778a345a3987575939468aa2398460661102412350,
    color 0x853a078994a220a7467536a97267365a061384975612451013420,
    color 0x681570a359679a58643762a438687935443582790221102413560,
    color 0x402597643631a5a3855a876853786047379431860a12201726450,
    color 0x981254a7637a6464894378849353082755379a260621106513240,
    color 0x0527301553849687a79669418469348795348a577912201321560,
    color 0x3962502aa86325897a568794135477293978134a0641108413250,
    color 0x249006384a65a793583781595463518977391a266812042721340,
    color 0x98a247396a45282a853507846a775629819278a65601143013240,
    color 0x4764581068957235740a697a8968325672635a81a012031231540,
    color 0x5035894796a36593847652647a989037418273490621102412350,
    color 0x2a09836258807936749467a572478a350139a5625641156012340,
    color 0x8a04654397607a38697586a872115a87097a13845621324014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2096] treecertify1092_2096 (by decide +kernel)

private def treecertify1092_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x019ab27b83456989864374509185367547642958b621031715230, (packedPaletteRows 20 0xd0045020a6015280a91054808a280512068603c2426048f012a6804308298206c08b5101a48292214908)) [(0x32685701a496a8b68b1909538294a56547618967ba12042725130, (packedPaletteRows 15 0x1f000f400f9003c101e0212900f14078845430260916c20460402c02d2216908)), (0x013a875263958962a693475081967a454766a289b921031415230, (packedPaletteRows 19 0x68013020f300a9403c501e20490908824240c120256d00b6105b040d8116b0085105a482d220a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x923b45b73695684a1631072596b9a7ba7a296a6021431012430, exclude, color 0x316207356ba497a4962b591954ba547672ba489021031715230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02618854a65770843769b86234a16573a809347aa912132025760, (packedPaletteRows 19 0x5d0426804322019015c4422211110248182409160293012b6805b0829810ab00b5105a48152116904)) [(0x0568735799a4a6b6325128b4b498118067373b494912402128650, (packedPaletteRows 21 0x1c00bc042d2016820b408398044a01a441120238a01c42261813084a8243c04ad8414b0035105248152114904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01597645693407832a128a4546918469a748339712362025710, exclude, exclude, color 0x7824307a9a605749b369aa8b61293b68b394765116427023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x978a4120a4779846308573697a68a9532a986b0123012362410, exclude, color 0x0756536579b3a32492a45349a5780ab313a7849812402128750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42aa99727b93056854ba17635968347ba283586a5602145013240, (packedPaletteRows 17 0x98801c08152022840f28098a0444826211310278420c0c2e0283012b6401b020d5002a20)) [(0x439932b78b2a05667ab4186359b1497a9277516a5602145013240, (packedPaletteRows 16 0x4c401d200e8107402298044a01a4413202886044212e090303068123b08218206a80)), (0x76928b343429076435b61285798b195951aa75865601436012430, (packedPaletteRows 16 0x7d003e081f0117500aa0114c00a4057140b8885440a20914c8056105302215010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x02a5649a863709834969752a41859a503517a65112342021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a996373813756798b8510624561b593753689b812042721340, (packedPaletteRows 12 0xd0036082a6015280a9102c80a6280d024880a2320118414c10)) [(0x02687785935a408a4369651a42b453841501a9385912732021760, (packedPaletteRows 18 0x2b0413480ba04448806404f12068883c40a6180d09098425c122a048cc80b6105b041d5008a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x08527a643ba705b418716237a37a8260a654869521341012570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb285706536a2483687b647812456085749ba5a0117302421360, exclude, color 0x056843a5347156241977916a943608549658a79812732028510, color 0x3a8275948270835642680a3a4550297b6b5349b117613062780, exclude, color 0x07786936ba32b4357658b418ab3607822b48349521401216750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342987a68a7b60519b32a167259b707846bb64385641321014320, (packedPaletteRows 18 0xf10018048a4025021e601328099013c40a2180d048a81804052a0244c80b6102b02295010a20)) [(0x21508347742945656842a95b83b679b83a667398b901021613420, (packedPaletteRows 14 0x1f10058083a800d0806820b22078483c2122090b024a80953200d8110a80)), (0x73541a26b948056189b38b5623697628749982b75604135012430, (packedPaletteRows 21 0xfc007d005e201f04155003a4024c0264055140a89054422a2095102b8605c21060614c8056105302255014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x468a73ab1b9307a92620b6878374b7a06b3b318a5612142023140, (packedPaletteRows 13 0x9c004c4035021a80532207842441226061302456402b0415810aa80)) [(0x074b5957638180b42928935637b45a967b0136875612142023140, (packedPaletteRows 19 0x5e802b008d4807a105cc02e40531409884544126204d0c0a84244122a049501446405304298106a80)), (0x46b19387a74b0a8925203b978394b7803b6b73955612142023140, (packedPaletteRows 14 0x2b100d5006a4035081a810d40219400c80aa121508498122b2029820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42317869b480b786b076575b4868037ba537856312142023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47a50a318496977583859396458053a79817a56212142023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b9482574960782731940b8a736b80b267b87965612134014230, (packedPaletteRows 12 0x3c4056022a8117202a8842440aa0903012a6802b2015820ac08)) [(0x3654802b24ba0a67a398457617348a968b0b86715612135014230, (packedPaletteRows 18 0xf10158047a104d041a811130029402480a224131109848142126060f024a80a4c0495900ec08)), (0x3b4820ab9574058a264859b71734a697ab076a815612135014230, (packedPaletteRows 17 0x17c003c801e20269017408ba0114c026500f20228824c301a1095030480a2404a9a010c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3458493b7a9873b10b538987a52985a7a8574560121a4014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5860bb739a751b6237a4884a1b7958a19583b06421203123540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x461b0579348b729a43a0285b7a8291746835b7a99823015315420, (packedPaletteRows 14 0x1b800d5006a1035041a810b402098044302a1203024a80a2b40058402c08)) [(0x017975b6a48a663582568371b4683380b4923b4a492124a017260, (packedPaletteRows 19 0x6042f01154801a043cc026441320278843c411e20510c058481c212e090b01458095b4029840ec08)), (0xa7696420344a75137b208359b51788b56471ab860723013516420, (packedPaletteRows 16 0xac1056042b0111804ba043d009a6013202688444212e090503088124b4021820cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4637952748065a57b810b36938147b903178a3755621245013240, (packedPaletteRows 18 0x1304178049a8035081a810d402a9104c502a2413108b8824c40ae1095030a8124404ad8210c08)) [(0x023b68a5b717971693981045374568926b7475965642531014230, (packedPaletteRows 15 0x56200300854802a104d042a5017202a860542422109102436405308298214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x0917328235b718ab7a5b94294a478a30b8a5156243581014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71299247845685472b85139ba7584397a34b9ba031021513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b4a249789a5056a732661407913790825a769a55652136014230, (packedPaletteRows 10 0xf10055008a405d082e820f40249402480a21811090)) [(0x97ab235637b50768513a149087b4540896b647955621321014320, (packedPaletteRows 12 0x9d00460822840d402a94044882a4045120b88424212e090d012)), (0xa2b7309279a40568b61a14b687947487b2a64a895632136014230, (packedPaletteRows 9 0x38102a4045082e6011220b9011c48260903012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0239b3594ba895531ba6a9032743a5619b56441162412026530, exclude, exclude, color 0x08a659094abba54378174157b91846232548959621025126870, exclude, color 0x72693671a534968b1b5947245654867037596a8012312025310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa91b402a2983076687498671b7354358b20768395642156013240, (packedPaletteRows 11 0xe802b1015820ac041e0126810528019015c422e0907014)) [(0x0184a59b2843b6973a2894716972a4705983897a5621351014320, (packedPaletteRows 8 0xac8035022a600f220a8821c408a1817048)), (0x018295a74893786b4693a2713976a2705a865a495631451012430, (packedPaletteRows 14 0x2f0417420494044881a4053140b8904c412a120508438245c0c2e048d012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41273a9386a864a934791658299042867468a56021731012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1478b0643572098912879546a98372479806b9815632135014230, (packedPaletteRows 13 0x179001c04250212805730079103480ae2817120b88854422e2095048)) [(0x1a2860b47526098912879546398a6b47980469815632135014230, (packedPaletteRows 12 0x1c045e011e90154104a013ca00e210d10478605c212e0497014)), (0x194863b774328052b907459639847a02b78b79815652135014230, (packedPaletteRows 15 0xe800701158046a8034c012404d140688434411a20510c0a84254092a0297012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a9510ba36897543b67263492894a4975a1b715a0713203421560, (packedPaletteRows 9 0xd8085a104ca0264051140188444301e0617012)) [(0x749a0b383689762a3525614858b6ab9a57318279a013201521760, (packedPaletteRows 14 0x1f400d8200a80250812810940299404c880220910c0b8422c122e0497014)), (0x02584532b61a8a374176a04934967679a2896a818912431076230, (packedPaletteRows 10 0x2b040180459402c88164049102b8605c242e108f012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x857974a4105949220a8759b83a3a0879a789365131245023140, exclude, exclude, exclude, exclude, color 0x0b853a96b39326426984b348695708138549a49112452028160, exclude, exclude, color 0x61443a036817782357651a2486b07468268945b015325724310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78a60323744561467b9017585b367398b566b843b821021513420, (packedPaletteRows 14 0x2b400b8087c024520268211408098054a02a441520298884c24260613012)) [(0x21638598320764568aa05371b78653905787a9265641241013240, (packedPaletteRows 14 0xb0415810bc044d202e810f402790144502e211110298604c242e0915014)), (0x0724a5b5a8179819629810453768a6942a748b9a5632531014230, (packedPaletteRows 12 0xbc4006011e900f4204a0154c01a20970c0b848342122048d014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0477a583236a4051253791247a986a49860861a56523165014320,
    color 0x815726039365547349670a284149a266a8998a56a721031412530,
    color 0x0923641a843970a8915385765a7612795a0a47596513624024310,
    color 0x39264083a961615a877049a28a524571468a82434621053753190,
    color 0x5788a03427194a39357839678aa6927649a124650112015256430,
    color 0x7190804a32794569385665a9815623745a7a54828a21031612430,
    color 0x62189a039386587a8759456712456076a483974a7012302421350,
    color 0x37519028a7859a624167a63882a645894a163a570641023413520,
    color 0x35942a69847308964827a069a835770315898a736511256023140,
    color 0x4a57964a273863214918675a93754508479695248a01231015230,
    color 0x097384272839a05498a63165a77a4365697205a86512148013240,
    color 0x025771898a956a487653a062346579643a7a46394912182023150,
    color 0x3a5a2068829571487a791346623744793588764a0651021413520,
    color 0x2a4a0397826a435187197856832957856425972a0641031512430,
    color 0x4a73305a897204a27956613954a84759523809875612681013240,
    color 0x09677389352842792a16a67498456580641263a58a11302415370,
    color 0x736840723a8906584975296aa563729a7609a4875611431012430,
    color 0x3052469827649a346368a79579526a5087387a520a11401312460,
    color 0x487a07a43593732496265148a9654859673572896011201325740,
    color 0x03398657484561584a76103962537847965a65489a21021713420,
    color 0x9467382942a52567912a135076a5649695883a795601741013240,
    color 0x9558601a34877958326726789aa48073154a39514912632021580,
    color 0x1487289a92a3406a96457481658373a75897596a5601251013240,
    color 0xa5480485391a8672692037689371567385a763a95612412023410,
    color 0x7247906846657358940651375a974283564815a9a413021321870,
    color 0x930a24348945658163126079865a729657864285a571031712430,
    color 0x9360a48529a84241573845a64769109278178a395612573013240,
    color 0x78409a8346027a412519365795876378260675385621541013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2114] treecertify1092_2114 (by decide +kernel)

private def treecertify1092_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x18390b527345a4827a8364509147856477b12a980826031615230, (packedPaletteRows 20 0x9d005d40266013220b8a05c482e2217108b88254301a120f04268183404a5a012c20b6015a80a5240a902)) [(0x397b4783186a0671286a2a50b7ab964584ba25165615237024130, (packedPaletteRows 18 0x2780078209a400d08268209402b98044a02e440f102886024049d8050b0095104a80812210902)), (0x283407819345ba8179836450929755647a527b980916032625130, (packedPaletteRows 16 0xac0145022a8049300191024809e28170c06848340c1a0254c20a6085288112216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x410680385349965a56b1254789779a8265723948b612304728310, (packedPaletteRows 16 0x4c10550806810d280a910348082208f084a8185b40298056a20a5011a48292096902)) [(0x760160389845a67349812547b1558a92645237989a12304725310, (packedPaletteRows 18 0x1f008d4806a1035021a805710808824430120856d0096105b00a5600ca2065015a482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0326a465a7470587439983621a4586209584a56113a27021430, exclude, exclude, color 0x390b7819576a5b654a3574a6790a24148379606212301241350, color 0x43823956ba4087b2a7908913a0735b857946256112458023410, color 0x3a59487168b71967b84627b9204587472856956012356024310, exclude, exclude, exclude, color 0x9163453460176a21b79085a620957bb582364ab812354024310, exclude, exclude, color 0x847310a89b647a378a694a7409b72ab612397652123b1021340, exclude, exclude, color 0x3b16789454a88a1932647ba1706a25a423b686901230472b310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4156779a387403aa9384b380178a59085622b97a5612451021430, (packedPaletteRows 17 0x15820bc0815009a600728029015c441e210f104b8484c212e0615024980a2b082d5016a20)) [(0x034627984513a099784a187362b6589475025a495613251021430, (packedPaletteRows 14 0xe8417408698034881a404f14078845430221094c80b61053042d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65491062a1838538a7825698940579634359aa0127a02732180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0578364b4a3a86497252a736872705a882a7656113451021430, exclude, color 0x048949736a57375b675b048573268513685399b112014324670, color 0x39748158a90b87a1520ba69a7b0a74286528456412159024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b942a83283a0576175495a74871685a617582635604219013240, (packedPaletteRows 22 0x2f8017500ba4035082e8217408ba0134882a2813110a8845440a6121303098094b20258414c10960152a009440ea02)) [(0x31b9764a4a72056a1582753894b87857a28a53765604213013240, (packedPaletteRows 18 0x2740078802c013540068103402698024a026441320268903442221096c8096105b04258044a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0814354173a098726a25784763361026a7853651a4265023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3279a465a293076645728a51b8915378979318565601426013420, (packedPaletteRows 15 0x1502126013220b8842440aa1811090a8423c04ad9016c20b60142a0114414a02)) [(0x32997b68a432057817426a9575918359745137685602416013420, (packedPaletteRows 22 0x2b10175008a1015042e601528099015c502e2417108b8822440aa180d090a842340c2d9016c2096015aa029440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x493823586a9065652a87423a5951a396364759a102814014820, exclude, exclude, exclude, color 0x426753b34867265a73b68a84018534794812ab8105a12024760, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x465877391874059a92302856916b9038723864795612415023410, (packedPaletteRows 15 0x5e011a9015420a9103c422e2097084a81854092e0294c80a6082b00a95006a02)) [(0x49527038391465872ba087591ba8397abb8a94735612415023410, (packedPaletteRows 15 0x56042f004f4209a041ca00a404114008825c409a181509068214409158054a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3142735689494a7685239a568095464986a5756012713023410, exclude, exclude, exclude, exclude, color 0x0147a6938867765938052a78257486382695756412913023410, color 0x627037998525238b4298065a9847b1933657405114015346720, exclude, color 0x038a7a6184b9054b5b367a1864ba2035624a856212813023410, exclude, exclude, color 0x87597931806548b7029651652507686b52873a6312413023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285b49253b49076981a3a460856a810a569796515631324014320, (packedPaletteRows 12 0x2c4016082b020f402b9805c8812205509078093b201d840ec10)) [(0x165939b74236065781b4809275a2827086bb85765643415012430, (packedPaletteRows 14 0x7008f4206a041cc026501322038901c442a2117042a6805320298414c10)), (0x14563079842b0652917ab79265a687a49809b5745632315014320, (packedPaletteRows 16 0x8c405e040700914804a0444a00a4407120b888443022120f08498215c0c2e0290c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x409607a1a388b7a86b137a8625466b747834b9b2121032431a0, exclude, exclude, exclude, color 0x539b6258273674b9323509116408745664b574a917142012830, exclude, exclude, exclude, exclude, exclude, color 0x9a7402582530762869a3695a89358a106935a56141426013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14763428735b809b9a20a948987085a17a9136755652314014320, (packedPaletteRows 14 0x2b00574204a0134a02a404712088601424220845030b8125b40298216c02)) [(0x1672902a7549058b5884ab27a96487a1039184755632315014320, (packedPaletteRows 14 0x1a900d4206a0835009e501314098904c44262087102b8125b20298216c02)), (0x2b58406a38270761926419577aba954b0974135b5631326014320, (packedPaletteRows 15 0x5f002b00974807a0424c0224049108a8424c109a0603024a80a3404a1900ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38b49167897579867b54a54640a95885a41b9a9012103534170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97b605a934b475a142209756a261436784157b638723015319420, (packedPaletteRows 9 0x138049c013d020260170c0868043082d8210c02)) [(0x798a205734b8785b640926536191436784169b575623015319420, (packedPaletteRows 15 0x3f00269015300891024808a280512028845c30120843024a6805308298210c02)), (0x46787035349b7129ba0a8957b56251683a9b38545813024a24170, (packedPaletteRows 11 0x37001320034206a0835009e600f10898605410898416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3ba8706b59262b76a052148a846837673a58948121035135620, color 0x4865a8b04276693720265ba5371584735b4a805121036134720, exclude, color 0x23aa07396067861957859a352847a520947a665113926024130, color 0x562a359342879b32140965aba4a67b19b7a4274016135025130, exclude, color 0x796a936348a71a29747686ab281563b21346950013024b24170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a653362a7192a858964398782956aa64915270013104524130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2738694823076b5862105379a65390518971b8565641427013420, (packedPaletteRows 14 0x2f040f420aa044c80ae241510868824c10ae0617024a6405308298206c02)) [(0x02189ba48b68975962487021b6a19758637516a95632354014320, (packedPaletteRows 16 0xac4006012a9009410a9403c88224049110988434302a121508448092320298414c10)), (0x0a5b9673428751927b2135ba67a37094848913a75642195013420, (packedPaletteRows 11 0x5700030215480b90144500a22131088860241095840ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45639780769125820854a7a9a805678742a5956132314024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x476703a5284938aa9184908256b5715637a8a9575621942012340, (packedPaletteRows 10 0x2b040f480ba0434a01a4041140b88404410e0843014)) [(0x0827952ab375369a45937630425ab187ab56b45a4912413017820, (packedPaletteRows 17 0x17880ac10060122a0114808a1014a01a405311098844c412620570c0b8481c1086048f012)), (0x46180285394726897164a0935875a8592a1ba7565631743013240, (packedPaletteRows 12 0xac0835202a820d40899100c80822801104b88154240a0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0647258a49250693a678623a41498610a347939712315018720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36898544531706475071396ab9207b95976b856121423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x471920936854072b56a486a198aa359803a1b8695621456013420, (packedPaletteRows 12 0xbc1026009e900f4207a041d008a600512028845c0c2e0487012)) [(0x06972438b97a10685ab6ab8775a38751043815765612456013420, (packedPaletteRows 12 0xbc4015402e9005300991024808a2405110b8601c210e0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x287340b163997b3916a92b68073a86a89263b65141284024310, exclude, color 0x0762438986aa7487439367228a49016aa946856113297021430, color 0x7393952856407224a6810a7a8303984871a6356621457013420, exclude, exclude, exclude, color 0x4a9739829846152b7823ab7a70ba89385a41756012453013420, exclude, exclude, color 0x97241383550737a56a7428292a56986549a2108106134624530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a492035674889576438579ab7614a29693678420612013213450, (packedPaletteRows 8 0xaa405502268045120b88434300e120f024)) [(0x5348b096634597827a075896a6516478284792637912013213450, (packedPaletteRows 12 0xbc801d402a8111402b98024882e2817120b8885c422e2097102)), (0x0b4693875769a4b7b26890351562458973578b928912013213460, (packedPaletteRows 13 0x1a00ba085d020e804928049102480aa2813108586014212a084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4979107a3684765423528b41b5808657326b8519a713201329640, (packedPaletteRows 6 0x1340135006a104d021e40510c0)) [(0x24a77306358b768549156842b840956a39b7213a5a16201321740, (packedPaletteRows 11 0x6012e8113402a98054a026404f12078824430220853012)), (0x672b1304364978947ba25846986087539b7695815015201321740, (packedPaletteRows 14 0x2b020d804aa084d022e8045220290154440e1807090b821540c2a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa09850475296739a637614848a982586532a964121306135270, exclude, exclude, color 0x0451b84ab9048ab93261a853a5749120862ab65132538021430, exclude, color 0x38949b7a50692b538752046740579a674b35956112316024310, exclude, exclude, color 0x6487873357725b129a64858bb04695136492795014312026380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36978445a8067b85191035b728779036aa4163585621425013420, (packedPaletteRows 17 0x7a00bc1056009a90174206a083502265017220990144502e2411104a8815410ae0483014)) [(0x481779b83405625164305897a7669058a9365a715621423013420, (packedPaletteRows 13 0x178804c015d20228111402b9401c441e20970c0b8485c2126084d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07286819b9a339178a56042b63975b4723b6856142814024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x817347a456a289479435669806987153a167895201203613240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8290661a8375a483a879745092563574642195689017032425130,
    color 0x852497a636870952378104859a4a7046934965876511325024310,
    color 0x071a74a81654084295539781369293a60983265a6512465023410,
    color 0x091483863a758a6563a427a019765a97826427586512431021430,
    color 0x153980a2847a065a92642a9735769691047135966532415013420,
    color 0x39426963a8170765178a80a45987a0462472a8566512315024310,
    color 0x28510327974359a7635847514653846a9a9186426a01062912350,
    color 0x932a808546a354876903169575a8435272a749686511926023410,
    color 0x1572842993a76a6853806a427484a781539146576502316014320,
    color 0x293458473a760a867583416029a897065486a2758915132012730,
    color 0x852497164985a0363805731236570a698239745a6a11492027410,
    color 0x057a7569346879624148105a39a243679a2864978911025325610,
    color 0x627a9434575a9a5398109284465837a6592a51377801062162340,
    color 0xa9786705365258a247a341628998a059783364758012401316720,
    color 0x39a6402728a40659261a87193585a368014385766571429013420,
    color 0x3a476035a58297614782987685a08935a71634a55622416013420,
    color 0x0735a29143898614639128a56a758067426584a77a19302452310,
    color 0x07a56908364372831532514986476a54854827969a11203426710,
    color 0x4613873a84057927a680a35173aa9068757184696521425013420,
    color 0x26687054841536a5392aa581749a80736827a9834912401321650,
    color 0x2493456769740a537852805926a980897781a3645612316014320,
    color 0x3872497aa4282576a598a35286213067895136875601465013420,
    color 0xa5637904546145728627438983a06837a38921659012105723140,
    color 0x5a0830173669772934257a489854385a9a7256838914012425610,
    color 0x641a74375905693a767910a5428a0941685963745621325014320,
    color 0x1748373426027a598693608285a6095177a895615621453013420,
    color 0xa49068379685a1359a78a45647209748165413795621325014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2120 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2120] treecertify1092_2120 (by decide +kernel)

private def treecertify1092_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x70994257b154b98358b4137842a84b250768b3596012301231540, (packedPaletteRows 13 0xf8407c045502265013220890154422e12150486610530419810ca20)) [(0x38915764b589a24a47380645a24839650672a63860121ba235140, (packedPaletteRows 14 0xf02174800a083cc006500322078a054481e21130c098213b08258216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x746958bab13426139845879428b567b62368b60012103235140, exclude, color 0x304269868157241834657927965890588293ba0412103539140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0927908b8a63474869331ab97a63787ab86548a124201461230, exclude, exclude, color 0x46857a2a4697813a6381574ba54650766832a10212301735240, exclude, color 0x34958657a978789640b891347ba110b787b3550212643132640, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094a34a8815297bb78291850736b57b5a357b2895612349031240, (packedPaletteRows 16 0xad0006102f04134806a0454a02a4415202489034122e0603014180923081d4416a02)) [(0x02475a62914678518934837065b59457a39867425612318032410, (packedPaletteRows 15 0x6102aa005408a9803ca02a2815120a88144241a0914c20b6085300a9440aa02)), (0x3742602991b895418956405873ba75746a5b74326712013832910, (packedPaletteRows 13 0x7c00ac013d08026015202a8814430220911042a8095b00a9440ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa801325759476a394285ba417b9559241679395012304731280, color 0x413a5a1927708428b9798b3b7a8ba737489b156021923031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09b76094282835968348571925397856465733a123401571420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92508381b3472b9a365914826794857464b196578401032721530, (packedPaletteRows 21 0x158206c045d202a8405402b94054882a240710858823c302e120d0484821540c2a048cc20a6045300a14410a02)) [(0x83a054816b99258a357b1642b49a656472b169a87601032421530, (packedPaletteRows 18 0x2340138408c1046020ea0074803a041500aa440914048815c122a061502476043b009d440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa298319435b28a7386586929b47656476ba9404101032721a30, exclude, exclude, color 0x62943847458638169a69573549564797a52180b101032852130, exclude, exclude, color 0xa30474a3572594869536269a175647927156447101032621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074632971898905b5898a567476a3a69035b18625612145032140, (packedPaletteRows 13 0x55007a401d008a600d220288444122e0615024380953042d8054a02)) [(0x08497ab215b250772843986b391586750b8654975612314034210, (packedPaletteRows 19 0x5e00aaa0114807a104cc0265013220a8a054442a210d104a88124240a084d024a6085302298054a02)), (0x023b44ba1a78905a5868754b97824763035618725612135032140, (packedPaletteRows 12 0xbd002540268117280b9014c421e20910c06848340c1e0486c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x981680a749a46b36434874ba970756b73829a60212103732140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x912a40483577687b96208143b6394574668715294b31052621730, (packedPaletteRows 16 0x9e005680068101300394054882a4057108b824140c160484c20a6085302298048a02)) [(0x2b834018a7b78853a61049326a54b574696215a84b31052621730, (packedPaletteRows 16 0x9c015d402a9017420ba084d00826013202a84834121e0851024961043021d4408a02)), (0xa2738014859b79587610493264b8957467b915684931052621730, (packedPaletteRows 12 0x2e0056802b04158106c0456008a804130039104430260496a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01684579726b8155347a2730a994ab6a286396756921043532140, (packedPaletteRows 12 0xbc200d0806805130089405c30260907042581233082d8214c08)) [(0x0b6a25197543846134ba47302984a67975b68b1a5921053732140, (packedPaletteRows 13 0x17c002a805d202e8115280191014420a208704268093308198214c08)), (0x017945abb47387a73b86a630896421559a18926b2912023631740, (packedPaletteRows 16 0xac080d202280493009940245012240911088815c300e084b024580a540495a016c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x935764104687a5268570724a3b825b36465b808112034231570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79104a5368203a957618693a328669208179a56421874024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0439387bab81a57ba12584976b9a8705684179ba5621234024130, (packedPaletteRows 14 0x308018104a4035022a5007120388434122e061702428093b40158206c08)) [(0x428a7359673802bb98394086176b9065795b64715612154014230, (packedPaletteRows 16 0x2a101d040a804f300a94054809e240d0c0882444108e061702436805304218110c02)), (0x02bb89a2458a85b9633594a81a3b96057748a6215612164014230, (packedPaletteRows 17 0x18400c083e009290054207a013c80a2211110478811c241e085302476805b040d8108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x026650453778a4ba77ba414765ab56934a2b149312103513270, exclude, color 0x025860939a84ba2473869148ab9b4a63724a1a9712103613280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08b583944795846963485247ab609b53617a2a9121203523140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032b68ab619078317b287546476329720754218a5641538024130, (packedPaletteRows 11 0x1d202a501720268a034411a20550c098124c05298414c08)) [(0x063839b752974a247618209597158789645891675641532021430, (packedPaletteRows 18 0x308158206a4055081a811128089101c480e21170c0b8481410aa0615024361053040d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x09325b457809327b99875a71358b4045a78b256141239021430, exclude, exclude, exclude, exclude, exclude, color 0x478653abb9a458291039267ab64897a85736476101013493520, exclude, color 0x03285b7a4876a24639a5b378926078756b1a256141b35021430, exclude, exclude, color 0x37a6a912b72891304295796b585746b51769879801032625130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7625302ab571896a3b680475819a8745476486b98612031415230, (packedPaletteRows 12 0x7c204e020ea0154206a045ca00a440520238845c242a0615024)) [(0x36859a80b341427482b607459176538547626798ab12031715230, (packedPaletteRows 13 0x139003c10060426a00d480998044a00a405312098844c412e1817090)), (0x7b25306893b1896a389b0475816a5745476462b98612031415230, (packedPaletteRows 11 0x3e801f0813480aa105d042e8105220a8901c422a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a3451bb5738092934a17b3a5967697084a17595621425021430, (packedPaletteRows 9 0x15a008a014480a220470c0382414091a0291012)) [(0x048724b9356a58b697b3718095ba99786189a5725632135012430, (packedPaletteRows 12 0xc2015401290094204a0114c0225003202689014422a180f090)), (0x062714583a94576a9b6382907596ab92a782ba915631835021430, (packedPaletteRows 14 0x308158201a8035041a8043300a9100c422e20890c088482410a20617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9658549b8634a513548ba927b2467586ba293a0012013236410, exclude, color 0x065a497159948534173806295846753746859a8212013236410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3865107aa394257795830842b4196564728974b19761032421530, (packedPaletteRows 11 0x1e022290114082a010cc01a500d22069015c422a1815090)) [(0x2684a01735a0739498357982b596898a0187942a5631452021430, (packedPaletteRows 15 0x56402f01155006a4035082e810d402190154502a210f090b8243c0c1e0283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x64534803982a94a21739a6b79ab3b6955246707101712625430, color 0x4132758894609598a632165a986379756142856031475021430, exclude, color 0x4219a3885a925738a57427319a5647a59648160061032421530, color 0x267a4a9a7b40b978480429b487076538b261a56131263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b82596439170a7a3a6485994ab534b083b7a216912631018250, (packedPaletteRows 12 0xbd0056040aa011402298024a00a24090c098243c0c1e0495014)) [(0x04b8652a98627055988693baa4b987b4013624953912315016280, (packedPaletteRows 12 0xbd005602129009410aa045c882e404d108688254121e048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb874a8054627154393572597680456356824990112301236470, exclude, color 0x590a439865285363a43809139481b65a65472a0121062124530, exclude, exclude, color 0x0626534785580338979b41456997604379265a981241301b280, exclude, color 0x0947561139866b4a682b924b39ba50832691459712458082170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x038375689190a9216a48a35727983a986b52a1895641524024130, (packedPaletteRows 14 0x302178023a401d082e804f300b9013c501e208f102686024242e0849012)) [(0x0982677361908a32514875a937a822a60b5819625641534024130, (packedPaletteRows 14 0x2b04178029a404d022e8051220b90134440e2117102786024242e0849012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x083854592708297937865a63795980792631b65141642023140, exclude, exclude, exclude, color 0x527925845641b58a89746738b934706b3817206102136432150, exclude, exclude, exclude, color 0x64a08856245a3285709467b6485647b547162a7131032b21530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7086150974524a6a6781354239185865795632784a12304239610,
    color 0x9805206a95684347851327496a9177826456a218a721304136590,
    color 0x0438595736a7a08a281628745967a3598504926a5611234024130,
    color 0x610a24754a397358351a3986722539a6558971647a01204624130,
    color 0x0847393a4962a85572949810a66a935a7a2786356511642021340,
    color 0x38210a94a582457753a8614298a36564769451a84701032621530,
    color 0x03a8947a54646082972783a4a8567786093125a66511253023140,
    color 0x06325849796a5327a64950a887a369a56a4175925611234024130,
    color 0x0734981a3452a0947a96198572a593864802674a5681532021430,
    color 0x04a7381a735a3792699584a329568605784795125611264024130,
    color 0x790806a548a4632691132758a982159a4647a8594521307137620,
    color 0x0147833762a0993a85796182a5968896062897455641532021430,
    color 0x37a9509296841628a237628471265a80869463757815301415320,
    color 0x09376801578249aa659342a5675467a49932a7518a11302421360,
    color 0x258a03873a4a459687590462493a8564797461287611032921530,
    color 0x09256708a24865946331847552a979a7248672197a13401312650,
    color 0x4931a07568695685a17362499a862087525a94185712304234160,
    color 0x34092823487a678a13462095a587456476a574189011032652130,
    color 0x764820493a6a7649587309285154379654792a548a12031512630,
    color 0x26a005173984a87948628739455465a76687532a7912013463210,
    color 0x412a3570734189a8957a246163984564794a6258a602031812530,
    color 0x0687302668a2874a45751438a4793983a5342a164912501316270,
    color 0x7a839527394862169369348a145a34057a7426915602156014230,
    color 0x321a6478997a6a65838941a263984574624169874801032721530,
    color 0x13806338669a7952170875932749374a6a2971845641528024130,
    color 0x9a09363a878598795a2084714368a57466457219a612031412530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2180] treecertify1092_2180 (by decide +kernel)

private def treecertify1092_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03417295b569587a879476b349b768369b562b395612142032140, (packedPaletteRows 17 0x1840ac1006012a840740819400c882a24170c08842540c2a048f01478094308298110a20)) [(0x094a3ba216b689427894318a7526a490857856b95612351031420, (packedPaletteRows 17 0x15a000c205d4026900f408a9404480ae241711078845c411e090703038093b082d8106a20)), (0x06334785419a927279b41b96b5263980537857635612481031420, (packedPaletteRows 13 0x1840bc043d401a9005220a8a03c422a1815048a8213b08298114a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0247b89aa8077314a3789b58914975809584a56121352032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3256419746a0b4572a53b75498462ab968913b625601391021340, (packedPaletteRows 15 0x3e082e821140269104480a22051042b8183c092a0291012a6102b02158044a20)) [(0x4286214a3a80a7585673b76a97582a728731b5825601341021340, (packedPaletteRows 16 0x4c1026022e821340839403480ae221310898245c0c2e0292c20b6044b00954406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7068b5874596452399546347b51687a39618262201302137840, exclude, exclude, exclude, color 0x2a7896439a608748505767a39198734327a5956151426023410, color 0x419676972b893ab2407a6a34769a7b82a317956201341031240, exclude, exclude, exclude, color 0x23a484970b7a6342aa749876b49876781a26356101283031240, exclude, exclude, exclude, color 0x728163929a4a81354b816587263672a6427350b104504652310, color 0x397686a50754685245417a53284638218476994102231031650, color 0x342764b90897728b3a6898b946936769387b256101241021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81905478a4794a8278a5650936573924a5a34172b021031231480, (packedPaletteRows 12 0xaa4034442618130489821340c1a028d012b6104b0099440ca02)) [(0x3149a758b858b24a9b3457082a905ba29489ba736012317235410, (packedPaletteRows 13 0x34801a104cc0265009202789044122a060b0126610330099440ca02)), (0x7230bb9564784a15a8649501365468a3b187429aa012032132450, (packedPaletteRows 15 0x3e1017040f804ba805c502e241710268604412260613014a6101b00a54410a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a40617825279479528580a9765a3918346a260421031931470, exclude, exclude, exclude, exclude, color 0x823949565494875865701365167938a74826bb0712032132450, exclude, exclude, color 0x30680a287a468929834b91a96aa59468453767a172301461320, color 0x5607a7849b149878491820559347ba2914567b0321031532480, color 0x760924681b45891b54706a936497359325b6750312012732410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09473259a8619046748173b56874869a037284695612352032410, (packedPaletteRows 12 0xbc04552026841340879405c4206180304868185302298054a02)) [(0x0a3b482a167490a3b9786a9517868b473274693b5612512032410, (packedPaletteRows 14 0x2b8017a000c023d0426811540289805ca00e4409140888134090d810ec02)), (0x07463924b571908a8b817335a8748b67027b85495612352032410, (packedPaletteRows 14 0x26a00d30069103480a6211310418602421060915030481253022d8046a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xba55a2617490458b3973918a4759ab234976578012312032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483b991579816627130475a568727639838274965601524024310, (packedPaletteRows 18 0x2f40158088a1055022e601728069101c80a6221310818241c10820294c20b6045300a94414a02)) [(0x497baa897651362b81047589a5723697835274965601524024310, (packedPaletteRows 18 0x2f40118089a104d040e8057300b94034880e4055120a88854410e2043048080a5b08214414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa861957845645720243321a875169848a36579720136403a520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a829653681724547979514075468456987394102213035610, color 0x276a88597a13629a965953160956a434a529756401237034210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09671574b858706534682a696439548397535a97a921231021860, (packedPaletteRows 13 0x18041a805d201e5003102b8602421220845030480a5b402d8416c08)) [(0x034917a84b72809639b5b29a7584ba9382781b755621541021340, (packedPaletteRows 15 0x6010e900d4207a041d009a440d120a84214121a060d024b80a44049da008c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x036b5145438706235677a38a47838b4018ba449621251021650, color 0x02a336b47898067b4a8ab7648287ab20615a856121346021340, color 0x0958614ab7b80953798a26425a2738a018a7449721451021850, exclude, color 0x085463a5738a63b752608b4a1317b6a33186aa9721258021750, exclude, exclude, color 0x026583a4180643ba18427b43a7a73260714a559621531072680, exclude, exclude, color 0x578302b45a96a3134989ba4968084953235bab9612142012560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0765354aa9417088179864243154897a063a7842b921236026710, (packedPaletteRows 10 0x16500b20238901c412a181303098092b402d8114c02)) [(0x096365a95b7170a831a53b2418378b3a0438a762b921285025710, (packedPaletteRows 17 0x134809a104d04268109402698024809a240d1106884344112204904278122404a9a008c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x016b57aab58484375062431a57b3a443a785b39621236027810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08854a9317083615389241699637b0635794249721265025710, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063b1b7588973479232496a586438095792135b85641251021340, (packedPaletteRows 13 0x1840ac0435202a810d40279405c88264051140a88454121d8414c02)) [(0x072931b5a190823a8568a98549a48b960a7938245641352024310, (packedPaletteRows 16 0xac013d401e900f4206a083d022e500d110b8602421060905030680953082d8116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07258a92295643562930b8769338b5966b3a565141481031420, color 0x0128aab24809938b57984b547a95a0375912a56241351031240, exclude, exclude, color 0x057b993728052a5a27b3965173ab9046ba37565141462023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b72503a3536a4537866849846711896479618a7921502182530, (packedPaletteRows 12 0xbd0006012a9017300a9405c88264045110a8421c12260843024)) [(0x075715ab946468b639a7b50824835389ab7a86798921021321650, (packedPaletteRows 16 0xd000d401e900d420ba083d0216500b22048a00c40a61807084482134090e0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04975a379b260ab35a6a6b254b9383906179339121752021750, color 0x04794b369a2b93973baa762a678307693176b56121a42021340, exclude, color 0x038189548629a74575a729a248720568a235965173143023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a69143b97527033847586ab4797368a0b51a8675621541021340, (packedPaletteRows 8 0xbc014d2022821740269401c88261085042)) [(0x4713a89b98a607325b730459b6937068289354265621584024310, (packedPaletteRows 16 0xac8055401e900f4107a010cc0265003220a8a054482a2215108a8825440a61097048)), (0x0a8914879763b0a784a92ba6456673820b3126875621941021340, (packedPaletteRows 4 0xaa015c80ae20470c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b9378194860ab2360a457b1240578a36458b56151326024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03879571b6416086b829a454139a8675073564284921452027610, (packedPaletteRows 11 0x56010e900741099804c48262093102b86054212a048f012)) [(0x0a968532b4a270853916a73426a68b94073b54194912541016520, (packedPaletteRows 12 0x8a803d00a260172807901444822221110878815c301a1087048)), (0x0136253989bb7634589647647a8780693538719ba921521071520, (packedPaletteRows 7 0x610225007220b8a014422e0909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89734a1a75039b7abb40556720793a49b35a756121524024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x076219938387643675b802a528929378687936255641541021340, (packedPaletteRows 12 0xc20560203008f4107a045c442a2103102a8245c0c2e0297012)) [(0x0862173a59857279a3a2984578ab908577319a255641341021340, (packedPaletteRows 13 0x1840bc0245009a600728069103480ae20930c0b8424c120a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a2398ba49055873972b738178a34b92743a556141285023410, color 0x08236a979892715437635187789530675923856141254034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0823145b18097ab79a8b589aa9785293a782456241354024310, color 0x09a1382597734688602a98564869576417a3956321a41041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4327005684691a67245a93675a81a758683952a79821043135240,
    color 0x0385a468a94729887493927623156490628672456511537021430,
    color 0x094238574363905678947695a2167a93085713625611245021340,
    color 0x0428689a5732a69378949a724587908a6a3615786511342021340,
    color 0x4175093aa89681323517467698a3267859a234578501024624310,
    color 0x2487935a8765089a98037637a61940378a6249756511625023410,
    color 0x89337456678a5a21980475492a720347875849365611625024310,
    color 0x31296078a9407484a573849674a5298a5205819a5621351021340,
    color 0x03436891a6719082a77845857a62a398047285395691524024310,
    color 0x518a9068472a543275072986a79374685a4391686921031531420,
    color 0x014785a944a78732899745826a529056a65a21985631361021340,
    color 0x703a0625561281a93724a591658a4418956463578912307476320,
    color 0x037a3415a8998671298a679558127043889237a45641526024310,
    color 0x07781a9338a65478439506a9578236978921683a5641a21021340,
    color 0x0847756135a893723aa405647912348769a268575611a25024310,
    color 0x0934260168754514876a83456a1789564a3274659a12302532710,
    color 0x39284695a07a64a893820765a92a07829726389a5611341021340,
    color 0x254850a7791964aa376186393489707638a432876912152082150,
    color 0x12a9435698438078435774a967984932525a31965601621021340,
    color 0x24795683a9890473875906745286705188316a594512314016320,
    color 0x074524873469a355965a97839576807437921a48a012102318450,
    color 0x24957381678a3183694607a215837692889a34655601524024310,
    color 0xa7348a836186a2591346576249793746079254385601528024310,
    color 0x1907a638590542a793a5467548a82965063281795641321021340,
    color 0x13081538690a762a79a9487926185793027593865641624024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2192 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2192] treecertify1092_2192 (by decide +kernel)

private def treecertify1092_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x014a3486691b08562a38a24927598795a10978a65612354034120, (packedPaletteRows 16 0xad001502264057140788234212e091304238183c091e0287012b61053042d8106a20)) [(0x0742348615960b5619983a428792ba956303b8965612154034120, (packedPaletteRows 17 0x17820ac023d401e900f4207a083d00ae4417120a84234120e0857030a8125308298114a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x024980686b7869734439528659ba791638751ab121302132740, color 0x49315ba8abb63829471956948a209178a628356012543031240, exclude, exclude, exclude, exclude, color 0x836995247025748402659638790a4638596b7ab112135036120, color 0x04349a6790792b868a7148a1b617ab303b8a956212839031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49318a8967b06b51272765893b547758382b315a5601246023140, (packedPaletteRows 16 0x4e0026082aa0134809a044d00aa6015140a8901c42220857030b812530829810aa20)) [(0x4958bb1334a06a2b98693ab52364776181a869525601245023140, (packedPaletteRows 19 0x4680130413480aa104d02225003202b8a05c422e204708468183c091e028ec2076083b0089440ea02)), (0x415a7ba39b807824197395a6283466378398b1525601245023140, (packedPaletteRows 15 0x56801e8213280a9105480ae2811120b8885c421e120d08478092b0809440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3957427886109478261025a9b36a9073668194575612435031420, (packedPaletteRows 16 0xac021e00a6901340869015441221211084b824540906028ac20b6085300a94414a02)) [(0x0175ba28b8734689279460a34567ab648253a67b8612013435210, (packedPaletteRows 19 0x6802702155001a400d0816600b280691054502a241311098483c05260252c2076081b00ad4412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0845957b72a8379847820969a723685153ab44a121034132570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56b43977a9604b752205839a250961a73657497112413043620, exclude, color 0x358426769a084826a05b9936a90836b71945856712435031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b792786ab498a1231249568ba076548b865a17a502361017320, (packedPaletteRows 16 0x3d001e00a6900b4089a013ca012280510848242410ae0242c2046042300a94408a02)) [(0x9ba537543674b261931245ab725076548614b9878502361017320, (packedPaletteRows 15 0x4f00270113804ba405d082e820522059015442120910c2086042300a14406a02)), (0x41b35a8185706796849761b893523795862349755601426023410, (packedPaletteRows 17 0xf820aa800d022a6007280a8a054482a2115104a8815c120a0494c20a6041300a54414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x734a6428b9150982096b8a2ab678b9a6513ab5646012134534120, (packedPaletteRows 12 0x7e003e801f020f8047c011d08028207408a9804c88160901014)) [(0x748b6972a615082a240ab735b670a873613a74686012134534120, (packedPaletteRows 17 0x17a009a8025200e811330089105c8096281311098844c4126204b042960843020d8052a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x40378a9b5092b2a9647a65276b7a30397a46b70112134634120, exclude, color 0x948b76527a4038406a1b7a32b560a4b85647358121321036420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0579259883a70a3674164a58b4a79683420326494912135015270, (packedPaletteRows 17 0x15820bc0445202e810b40229804ca026441710868425c12060615024b6805b081d8214c08)) [(0x485390abb3807a726478935113456692ab02b85a5612147013240, (packedPaletteRows 17 0x158208a103d04228113300a9104c5026241310868824c409e120d084680a3c04a9a00ac20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a5864718a3b53b6176b46478ab804a372a4849212152058160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0775885940a326b5687b11463b2863906b28939912135015270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02798b05743546a734869216327a53687435a961ba12104613520, (packedPaletteRows 14 0x23200180489803ca0222811108a8824440aa1095014b680430425810ec02)) [(0x0a4326059b8546297b6358158b7b3867948327618912104713250, (packedPaletteRows 16 0xae003e040300955009a4055082a8215408aa011ca00a208f090b812240491820ac08)), (0x90b17a64893456a93618a525317a305895849362b021206523410, (packedPaletteRows 14 0x1f20138087a8045201e601128078903c441e208f102b6803b042d8108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04283997ba0b561878364967b5429187013a97b55641523023140, (packedPaletteRows 13 0x178204a100d00a24055140b89034122e060502426104304098104c02)) [(0x0826a596370457a1183976b713a39782023a78655641425023410, (packedPaletteRows 13 0x178089a404508228113280a8885c422a2097048b6105b04098114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x027b99a2807963a32b748a68b7486710347b965141369034120, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b971a3783b7408a29334657679ba446298b79a101062462130, exclude, exclude, exclude, color 0x03a957a360857919a522783938694042968a356141285023410, exclude, exclude, color 0x0397a680156a8a87624478a639187062187a556241532032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0547157a6ab9bb398236809174b382897a4a98478912351047250, (packedPaletteRows 15 0x5e0803008b4805a102d021a500922018a01c241a1093048a8215c0c2e0487012)) [(0x0698a526ba41043529864371548762745b07384a3912351018260, (packedPaletteRows 13 0x159006a4035082a6013280790154502a2415108a88244241e0851014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8b61083238a93657453a291496530ba5865649a124102462830, exclude, exclude, color 0x04275246ba8a73586679a549b7980723a6798b9112651081250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0794a858261037982495b25467a83b609b76856613521014320, exclude, exclude, color 0x0686219b7043b97954168a4739274350849a739512831081260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0537759a6b98ba37411640a8b342847b3943b8754921a25025710, (packedPaletteRows 10 0x2b04018045a400d040e500d08488244c108a0493012)) [(0x4a6530b279b0797248283965b6589531013594675612417013420, (packedPaletteRows 10 0x2aa00f480aa1055042a804730069101c42221097048)), (0x054735b8693b9a43171640a89182847b97389a458921a25025710, (packedPaletteRows 15 0x560803008b4801a083d0092501522038a01c440e210710468425c121e0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08748934185a97364316095a682956876597865123421021430, exclude, exclude, exclude, color 0x836959bb8a7aba8031796268908725a2b735856171623023410, exclude, color 0x04967a8a9532963212350675467a58495697a84121043735120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b793b8374106489aa69b8592779561048517635612453013420, (packedPaletteRows 13 0x17a003a4015082e500d220b9014c5012205509018243c091e0295012)) [(0x426887b276a9015a740a36b3598a0358939845175612451013420, (packedPaletteRows 11 0x5e022b008f4802a1015020e804d300390144441e1097048)), (0x096478b34a8102367aa278b74968a465035896745612351014320, (packedPaletteRows 9 0x178087a804d200a840522078825c12060855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x560832991ab431968a5424568905a64685ba927102312465310, exclude, color 0x0a7948a3584057b29788297ab859a09a4238656131253023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072a3790a3554b9a8426971642769578a95a78634812013613520, (packedPaletteRows 10 0xf20018108a0814882e241109068424c10ae060d024)) [(0x938b052aa93544596a4b58135677836292479863b012014613250, (packedPaletteRows 13 0xd8109c043e012a90013008940148082220f1047842340c1e048f014)), (0x7b20094a653455863b2789168278437a6a3798659812015613420, (packedPaletteRows 11 0x3e802b0057500ba401d042e811540229100444120855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x895436b5307a369149a08b26854609a85754b8611721321045320, (packedPaletteRows 13 0x11a00ac104d2026810f402a9103c80aa24071026842240c12028f012)) [(0xa3974864a107185604675929756b097a8859437a5623521014320, (packedPaletteRows 11 0x56022f00918023a1034a012210910468420c10ae0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6947a358a31977561a429a545847608a4536914021321065320, exclude, exclude, exclude, color 0x02386940a584198724b37568198570621857356741352032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43827374798068a6959650a252a87a0951894a576511236024130,
    color 0xa84680357a90795124326958475869860239165a5611243023140,
    color 0x8077a085368244291369175a456a5698453269789611302425310,
    color 0x27a64058839079761439a5a916535962048253675611427023410,
    color 0x37958459846a0724061395928a54085972a376986511623023410,
    color 0x6134797595aa26947803618591620678534268595a01423823410,
    color 0x43a31579698709267409583aa7436806a1781a565621245023140,
    color 0x852a09787396478a90a24334657453a9626931a7a311052462180,
    color 0x46a81049558953a2092746a28697356813695a788721034134520,
    color 0x8135059630724986698371a72153a957072a98655641426023410,
    color 0x0649870238595a4289219367687a3756938364755a12401316420,
    color 0x0983370aa249226a196451785464a6859524987a7811302654310,
    color 0x487a35a68390727918095a62715a9076893284675611423023410,
    color 0x8971a0252a86746342691536719058673978465a5a13402342810,
    color 0x0aa426586546593a3167488349698057247851a97912301231560,
    color 0x327403a58079a7141598768931528935047895635661426023410,
    color 0x907957a834684685a9463251a48692a0749743a80512103213760,
    color 0x29a1873976440145866874a99345729a33582a615602156013240,
    color 0x2678601a45994a374935a87247807568454832698912312035610,
    color 0x84a875933a94062741167a193872748939326a585601625023410,
    color 0xa4236078367092549813574795679a86085392165612541013240,
    color 0x7984196a748a2415135796983672a347037264585601625023410,
    color 0x2703983a9a4684a78136491a85995a72079612855642173013240,
    color 0x8a23573756091864073895186a7709826a5926815642143013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2240] treecertify1092_2240 (by decide +kernel)

private def treecertify1092_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x329704648b180b6173a4879b67392ba8790968725621134024130, (packedPaletteRows 13 0x7880bc025504264055110a8484412260855030a8092b2015820ac08)) [(0x036497383a5a741b4625807a6458318a4537b8545921267028160, (packedPaletteRows 17 0x18400c024d400e840740299804c5026241311098844c412a0915042b8180c090a024cc80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39446a8360957b807ab462987a850792a7b2956121134024130, exclude, exclude, color 0x48685915649037a977240389680748562786956331152024130, exclude, exclude, color 0x8363894709a675625603a96a57407518a958757121213023460, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034b9b567280a15a9747829b835a7798530a98b55621134034120, (packedPaletteRows 13 0xd4803a010c882a405314048884c421a180909068421412120254c20)) [(0x094b4a818290a632a5371298a56987865908534a5621351031420, (packedPaletteRows 14 0x2b0113402498034882e404912048823c210a090d030781223081d8216c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3769a416048a49837801276569a804597496356221351031420, color 0x379257496807892340a87a5892046a597489356121351031420, color 0x0419a8a6286b59b47b2568354979048a69ba856321136034120, exclude, color 0x37951bb40a2954aa01293859720894757a35b56421371031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b87a36945b7853437a81580a63b62671b3569b46921a24021780, (packedPaletteRows 14 0x308018049a402508068211280590124482a210f0c098484c211e0845024)) [(0x49170738954b85735b64a368196a9706b25285675621428021430, (packedPaletteRows 15 0x5e102b02135003a105504268041140088854242e0917042a8183c092a0295012)), (0x4987364157608932953870a596b75a20871625785631429021430, (packedPaletteRows 13 0x98804c10560106901340219401c442e2115104a8425c121a0855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x018534764834709782a9ba15a97b39287402b4a75631521021430, (packedPaletteRows 11 0x56021a9015408694044808e240d0c0684834212e0613014)) [(0x01a789434ab723948537b0196975a95a726269b75631451021430, (packedPaletteRows 16 0xad0006100300915002a0144c02a440520288a044441a211110468245c0c2e0285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0634b8946179087251378a51622875608576956321459021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04168a3b35aa75495b25648754b737806436342a3921102728150, (packedPaletteRows 15 0x5e202b081150089800ca006441312088845c302e120f084a8243410a60613024)) [(0x018650373592741946a5896734685687a14b4a624921302728150, (packedPaletteRows 13 0x158100c0255042e804b30089404480962415110b821540c260497012)), (0x09a65b81385276bb19856a93745393804ab6a9324921102328150, (packedPaletteRows 8 0xad003d022a501722058a02c481e2111012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0246ba5382b75aa5615a874845368b263681b69712301718250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x819098a5a46897323851a75a4350798445a9667321102425930, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41932466708547985bb05713a5b87370568874b95621921031420, (packedPaletteRows 14 0x130417810ac0426012a8113300994044808a2405108686034242a0917014)) [(0x34970987ba4b92986410678b65728b864798b4735621321031420, (packedPaletteRows 13 0x7a00ac201e080f01178041a084c80822801104a8600c241a0915042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x017468a5480993a2479158537239a4606897a56221531031420, exclude, exclude, exclude, color 0x3682464110985a8749063a985607a9188b43556921523034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4123557a3849a85279a4703a18687939756869755601421021430,
    color 0x046a8577286958a37a54647091a97136592532488921034132570,
    color 0x4928536a3892a97387a471651968560a192754695601437021430,
    color 0x0678a565647a87131945a09772346398a62985461421031235870,
    color 0x472956783419a178a330a569683a72a8957a98645601124024130,
    color 0x490a6a8a6137359853641273893869a5704a64650921201521430,
    color 0x02384758459370a983956a377a985a296506a7845611124024130,
    color 0x03424855719a673a19289046675389a61858697a56a1234024130,
    color 0x0328a9375790a849676a8513a51381786a025a675641429021430,
    color 0x70156739238489a539748a627134587a904856540621102452930,
    color 0x0785a93641a380579348138795a699257a64597a5621421021430,
    color 0x054776a347963058923483a52a387925670a95475611a21021430,
    color 0x071843a84a9a5039377349683a6879267a06978a5621124024130,
    color 0x0a798968332049735465739aa385924a78045a725611681021430,
    color 0x8325a1986a067346750a175872a389704a6678425641231021430,
    color 0x7a83485941a39086829317563aa2396a658264795601421021430,
    color 0x570981473862879459869630426a56a927834765a412013253710,
    color 0x13a2346956728944a758871687a5674082a628755601531021430,
    color 0x479501679838a75645a039622694364327535764531201a2a9710,
    color 0x177945a943835a321638476965987829170286955601624024130,
    color 0x246346892980a7581a80174637a9109582aa79635612354034210,
    color 0x1aa4968579073327a80386197923a850a472964a5641621021430,
    color 0x3a97813648209652130936a8785a3a04872289a45641176024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2306] treecertify1092_2306 (by decide +kernel)

private def treecertify1092_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7188352b2940547a94b624b968416b86817927655630315012340, (packedPaletteRows 18 0x1f80178807c103e022a8403402898054880e24170c0b8424c10aa0615024280a5320298214c08)) [(0x209654a3b59b36a163587a634294a754675a297b8510102724130, (packedPaletteRows 12 0x2c203e040e501714018902c409e121304886404b08218210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42755b3197a2987b49308a75298b8a5b9ba5165130342021340, color 0x20556984966a45794a8782116a79476592576a8310102712430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324767a8539b1921a80894a74785aa7959a182765620631014230, (packedPaletteRows 16 0xbc201e0227004d300b8a034481a21110c088425c122e084303046404b042d8108c02)) [(0x32878459536b12a1a304b7864a7b5a2b56754a815620631014230, (packedPaletteRows 19 0x4e202f08078089a400d080a80513007940444822210d10298604c24261097042a80a4b04218112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6029b679488493563b867435763b8417948b3a8210102752160, exclude, exclude, color 0xa300469784892a7a55428132519445893975ab8121703531720, exclude, exclude, exclude, color 0x24756249568317a7936a7185469a646734a5908110203934210, exclude, exclude, exclude, color 0x63a584b950873562789141864945709578b4379012163432560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40a517a3578562b68392184aa386167538592436b610204324510, (packedPaletteRows 12 0x4e003e1027020312098884c241e090f04298184c052d8412c02)) [(0x5794a8b3404361329786395a98b472784b2561876710125025130, (packedPaletteRows 15 0x5e00aaa01530049102480aa2815108a8814424260917042b8093304298112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97624b7b82745382a4528ab3b915a8714756308110304531720, color 0x476297568317793163185945469486a65984708120203435210, color 0x74615a36580492856ab5745a7627a6a62b8748b013128723150, color 0x72b8b66449a84730a849521a9b3562a86923795130714072310, color 0x45a68b96252ab8738214673a4856478167a490b120301431520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78b2964ab3908262498b69a325462a5186b365745a10413013820, (packedPaletteRows 14 0x1f400f8807c103e041f0111500a9405c80a62813108988154302a1083024)) [(0x6a738951852b2649468349216727ba959a8364750510301471320, (packedPaletteRows 13 0x178406c0445402a9015410991044500a2111102b8605c10960489014)), (0x2b866395974a783438270592867a6421697375649410415015320, (packedPaletteRows 12 0x8d0016202ea00b480ba105d042e8107202a8a054302a0843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20733681a768579562a9b4518745694866781429a810302421350, (packedPaletteRows 12 0x2c085d04164407120b8881c40ae120308448245c0c2e0297012)) [(0x21658a23a98b89549b73012765a5772a99754ba85630431012430, (packedPaletteRows 14 0x2f08098202c014540068403402698034881a404912088845c301e1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x623a871295739576150628445676b98934657ab013412042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6085b73587462476990a648b3937b579418b345121024321760, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3824a9b9a38674548ba30561b1a68729815462975620135012430, (packedPaletteRows 13 0x138803c044540228053280190154502a221510298483c212e0909024)) [(0x8925457b2430a96147637685a982765893769a525610341012340, (packedPaletteRows 13 0x11a00bc4046100f00534809a1055022e5009108b8603c242e108f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81733175095873a29a695659a22a8794587a156420431021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x20a56814328197b3648762157b5985673b6743599810402352410, (packedPaletteRows 15 0x5680131005802ba0154c02a5015220a90134501a21171021824440c220291012)) [(0x2854ab2137a06343646937b5b5a174678974b6827b10513052410, (packedPaletteRows 14 0xb10058088a8045201a82114089a012c80aa2815120a8884c40ae0913042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x509b84635b4a64657923714aa28b967351a623897910201321640, (packedPaletteRows 12 0x5c202e0217005540889804ca012441112088881c302e0845030)) [(0x7025469361485934758b7142a28395789b95873a681020132a540, (packedPaletteRows 12 0x7c203e02268415408ba0124c00a4049108b8811c240e1083042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x78a0b9354656a21283647b29a797b0136b759690152137235a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x547750361084ab7564b5168b4527488a4317696013621823750, exclude, color 0x526b3589a6a7b95125748ba895976374a81b90b610201421650, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x34871a58679a29594537072816a985a8929183756510342021340,
    color 0x7a339452a5890641864319355628349a68416a5265028a1012430,
    color 0x3285a584671a49876909365492476892771963586510123023140,
    color 0x291a48938a27569387705a145376449a81a452698605231041230,
    color 0x69842a55347726837264016829853794685a5947a910132015430,
    color 0x807953a6a52a57434641287576a98287632874699410104612350,
    color 0x792647a34058651a76386954a4857678a2a381478910123023150,
    color 0x24879567aa972842350356499168478613a192576510385031240,
    color 0x6a25398514984239724a795126a2875473a365740810601761320,
    color 0x23586a43962a1878a567769384456941a478a2510510203713260,
    color 0x3a18439629a05847154a47899746aa561896723a5620762012340,
    color 0x27a89426a218179365359184798a4457256398a70410603532610,
    color 0x466a39735574695721218546a846987437254a19091020132a760,
    color 0x0387669a471021582348195a3a956a8609245a865624531014230,
    color 0x096258134599a4226789832714a76234736473657810105365920,
    color 0x7a6931726810829a56388296475464a91532897a9410352051360,
    color 0x249737a7395150a89a658621a839748756a528495602631012430,
    color 0x0875259a67454694636928358397a487a32684719710102312450,
    color 0x638737a79245a25a961a9453a1493467094518275602165014230,
    color 0x0987a653642357a53125874956749674334219769310102426150,
    color 0x1346a65897193a79830478a589a2437629a237815620561012340,
    color 0x15298426aa96864a95085a319a741857971823565630243013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2308] treecertify1092_2308 (by decide +kernel)

private def treecertify1092_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0849368b59a79046274517598a42828a190a17565631327021340, (packedPaletteRows 14 0x2f10174808a104500ae500d22038903c302e1217084a82134092d8408c10)) [(0x0896a0895ba37542a3b753a91645614b758b168778212034312a0, (packedPaletteRows 13 0x18048a40450822810d280a8a0144826181308438212c04999012c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x37553449176498178658432267906547a975b8b021213023510, exclude, exclude, exclude, exclude, color 0x3173a96576a49a26824873b4b26b974a8a4b950021013423610, exclude, exclude, color 0x459386a89107952963407658766307897a53856121245021340, exclude, exclude, color 0x75542387806a4826514a0b7a4b0684156b7439b312723013820, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094a204651b385473b178a94456b968a583a697b5a21203731240, (packedPaletteRows 14 0x1b10018046a404d0826811528089013c480a204d09078120c0506024cc10)) [(0x094a3a96584780181b1756b9429294a60b27685a5631328024310, (packedPaletteRows 13 0x178026a404d00ae404f140388134301e091704288181409118208c02)), (0x4137ab88b49ba039632084656a2056a8b382b5675621914024310, (packedPaletteRows 14 0x1300434801a103cc01e5007202989054442a20510c0b8244c0c0a028ec80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3752a6961868041595438465708569a48937689021213473210, exclude, exclude, color 0xa750139874869850b394a46585a2473817425b0221013473290, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0197804b73754286b9943765456a5614b63452815621203831270, (packedPaletteRows 15 0x6012e900f220690144442220970c0984854212a049301498095308298212c02)) [(0x094b8577a6904a374237149846718a560258193a5621253031240, (packedPaletteRows 14 0x2b04134203a084d02226015220b90134501a180308468211b082d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x534708b843767a62615438610a67486875429a0112503238710, exclude, exclude, exclude, exclude, color 0x74a08962453726a3780b639b78391ab73756498112024641a20, exclude, exclude, exclude, exclude, color 0x0696897485698743870654561a54295718324a5221013473260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b8a46845156076379b7563b42b3175320958414921824021860, (packedPaletteRows 12 0xbd0055402a6017202a8a054481e221510498812c1226084f012)) [(0x0697384b475a60353987753b142571856208195a4921423021870, (packedPaletteRows 14 0x2f10158406a805d201a840d4106a044ca02a2807102a8605c212a0911042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x098a79136556874866510a3253375928813a9b972102a321760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9183a40578b7b692476309654653651876539721b021042521340, (packedPaletteRows 13 0x11a009c104e012aa011300890154502a2415110a88254408e108f048)) [(0x08a3498951439076732b27a8b64186350725b3815641257021340, (packedPaletteRows 13 0x15a008a4045021e8055300994034882a404912098484c212e090d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07386ba534387b725207a6ba49a83bb27a36556141215024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b78a64632b865425315407858b47856a9456b133912321017620, (packedPaletteRows 14 0x30801804aa805d0426804f300790154502a241310288604410920493012)) [(0x05a786594b6280369745932bb461695407384b963912713015720, (packedPaletteRows 11 0x568016810b402898054a02a441520288902444222097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x879602584372365216874a78069473578a16990124501431520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a4698192807351274765a9b4979248093764585621315034210, (packedPaletteRows 11 0x5680228115300391054809a280d12068825c120a0847030)) [(0x9850a46672318743a90a782546515792636a1579b712043236140, (packedPaletteRows 12 0x9d004e102284114088a012ca02a2801110a8821410860487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49809b71208985a373a89a57b75a2039824a756121354034210, exclude, color 0x7351622857836a7967482b564b6a15a4b68135a012307834120, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4937579a9461057281a62a156893a859787524695601284024310,
    color 0x92880576415538a6a3756094a794a6793379a4610112021437820,
    color 0x8145a766397752983a70294645696815a3268495a501312024370,
    color 0x014a875a59727067326492a6854656891a095a875631342021340,
    color 0x01398a56473a579a6342908795837658a784a9355621214024310,
    color 0x0a98846a872052479395671a45617a950631a9825631342021340,
    color 0x283991a56a7039517a04278664570543a38756295641612024310,
    color 0x8253306a7692975968a564781245670984a58a490a11302421360,
    color 0x6380947a579173652a18048a1653968754a635897821024524310,
    color 0x397a608a476267897a34295646510a98458293470581302421360,
    color 0x092737545685687364618935a5484097278236949a12301412750,
    color 0x544980536987572684217a43a846037583a521690716201321540,
    color 0x29a84637976a4354671452a94655061879a253168701302152340,
    color 0x652878394250658a3416809a374a3370652369a55912149012640,
    color 0x1387349a98528a6645a7726019475573a9a216385601942021340,
    color 0x986745373a124a5397486942a4915086782196755601382021340,
    color 0x45387a52487064329880935663997063a5371984a912124015720,
    color 0x2408379179aa5628348a10674567683a9a5316825091042621340,
    color 0x648397a25091825a984086a3796380617a7164395612524034120,
    color 0x9237813572908a51367085498a60849266749a525641315024310,
    color 0xa2683136708593758490275687679082125169785641345021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2312] treecertify1092_2312 (by decide +kernel)

private def treecertify1092_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x3a46274b2378695796835b811b587086457485299710132014630 (packedPaletteRows 16 0xae001e020aa015480aa1055042a8115402694014482e181708448091320258408c08) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x4259b4723ab4596733491139a8067548a7592ba610152012630, color 0x07140665345a18b47297684a5b97815a3ba75a8123203523160, exclude, color 0x481998341735695343271a368902567827b8956750461012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x716b2a952ba8416a9837944356769715b9524b360b100523421a0, (packedPaletteRows 15 0x3e2023080f8024a040d00a21807090882444108e060d024380a4320218110c02)) [(0x8a4b58a12950523239328543567693a4b96b318a7a10142046150, (packedPaletteRows 13 0x118088c0255082a8117300b9404c809a1093042680a4c049d9008c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3280396417964548795716584578625794623a9120013523410, color 0x03aa90267558785829643567698a35581926a9211703263a170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67205a4349a37853711b6aa41b5287564475a6b9b310023624710, (packedPaletteRows 15 0x36101b01114205980448826281112098601c2426091103028121308098104c02)) [(0x6a85147b30528847393672435677a365827b683a9210142056140, (packedPaletteRows 14 0x2aa015480aa1055020a805122059010c480620570c0b8485c21218112c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x655190268049a7896544375678a459942a85bb9012172472160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x750928b6b3443a882b36145798276a6574835476b410021715320, (packedPaletteRows 12 0xac02352016810d28089104c420e205508448240c0c2a0495014)) [(0x849a2a672b8a5b4675b8189a532780b369535467b410721051620, (packedPaletteRows 15 0x4e801b04118044a10250412811330079401c808a24150c0184854120e0847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8a9378576a591a27368257296806a8973657449210315016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b8a29531706a269b098164a2580945a9538456415321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x950629872353749a38978ba54566438171a23654b510012412390, (packedPaletteRows 9 0xf480aa103ca02a4415120684234091a0291012)) [(0x41a72853894b19579513872a67a02a78595a84715630439012430, (packedPaletteRows 13 0x15a00bc2026080aa005300a9405c500a2105102b86034122e0853012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x044278329696a883a76a279534670548a695479181132042630, exclude, exclude, exclude, color 0x89009365344379294b8a6b3356b648a54a6895b121021821430, color 0x1387548297a436974683b6b10964584a6128756230792012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95682737295065a374834545689b713691324976a410812062750, (packedPaletteRows 11 0x4e802f0089408b88244242e108904888185c092e0291012)) [(0x45a6293137bba5437473269b47307195465248798910612062530, (packedPaletteRows 8 0x5a4054c02a5015220a9015c50260917042)), (0x6a072937456536a3548237983541a7864426a875b510012812630, (packedPaletteRows 9 0x13808aa803d202a82154084a012480a60911030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x67a948283604614419535927937468516798387120521053620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78051a437a6b594ba554684b568287463627b841ba10021621750, (packedPaletteRows 11 0x3e101f041342039404c882624070c0a8245410a60605024)) [(0x650486b37a7947b46a1758928762846534a23186b510021a21470, (packedPaletteRows 8 0x9c042d4016810b40289801c302a0905024)), (0x48069b43773a617293564ab29842875636a781b9a910021328740, (packedPaletteRows 8 0x4c105e021682131409882344086060b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4987433783a5253616a48a7659528697a297506110024524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4275947361a0a892a48359918a7a39487789354a6510512023410,
    color 0x3957a2982a3872768a0749564896075481984356a441321061320,
    color 0x9a57473289a53063a6890351614a9706458425768612142012730,
    color 0x56732977834a9126238497345670146934a168329210852054170,
    color 0x24376836a05488a95175423465798a7435174928a910162023160,
    color 0x1327198a20327a485687622a95656719a79568a36540493031420,
    color 0x29019a6476aa4795849285137a23565137a354673610024751920,
    color 0x2a06327694883475734996a84567563144173852a810012512390,
    color 0x1839058637aa79292a73588a9754068577564a815624361014320,
    color 0x2504729419896853546a273941758a764a7365498a10012762510,
    color 0x57066483792a5842a33849a961378961a21a47864a10012926750,
    color 0x39785a7628125921382a476a29704786515746985640361014320,
    color 0x620a2584719983584951378675894597a3437465a310026467120,
    color 0x257148993483a06697a31a75a49657a898735a965602142012340,
    color 0x360a287581373a96498192a5456a5943842793568710012562310,
    color 0x920731524a37985364a895857a45398744a582376810012472310,
    color 0x2a95486536228824a369a1785a906745834189a5a910341016320,
    color 0x750831736869549a58564394253a2476827836496310021421750,
    color 0x3a0962983807461758a269785a39745a0124a5985643612012430,
    color 0x748a3438a1706915620798a89756097a4391548a5625321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2320] treecertify1092_2320 (by decide +kernel)

private def treecertify1092_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x095678a134b385727456a483b4692470692a36478921198026150 (packedPaletteRows 18 0x30801810bc044d200a84174089a013cc006500714078842c240e091504258182b2029820ac08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x02463b15844807737546882ba6798360a675956931125023140, exclude, exclude, exclude, exclude, color 0x0764a88419927679456381983a380769a698756231412023410, exclude, exclude, color 0x08b953b7967825aa5486b349ab4701931ab3989621208324160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3ba842a179408a346015982567107849278459a35621573032410, (packedPaletteRows 18 0x2f8007840ba805d202e8417410ba045d009a220d0909824340c2a048d01468095304258110c02)) [(0x013a8a4b4490859737b9182567168b940948b6327621763032410, (packedPaletteRows 12 0x5a10150222600b220990114422e180d08438182c092d820ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x68a924a74b4363865497b489276950139b762b9021173032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06b8346931a56272a9458a67a4398870253735a91921901583260 (packedPaletteRows 16 0xbd0056021a840d408b9805ca00a440f20278812c3012120b04848184409120289012) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x03464b53a987b6aa52964748a6870153937a829112902583160, exclude, exclude, exclude, exclude, exclude, color 0x01750673982536a4564529458a38946a64a9349821102328150, exclude, color 0x438096a12576765a785b286a496b87a41a346b0521102428150, color 0x0789138496ab34625a469b4738470983a173889621102327160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07978b65341384769b15a093b39269874a4537b84921025825710, (packedPaletteRows 10 0x340158026a100d04264051108a88154109a0605024)) [(0x07a549784132709ba9928ab51ba385a7069243575631412023410, (packedPaletteRows 13 0x15a007a405d081a8051280b91034809a20510c068215c090e028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x05a6a4143287869358792631970836437856179221405165420, exclude, exclude, exclude, color 0x038813a7270887bb5624a5b476a24064b57a3a9421513053710, exclude, exclude, exclude, exclude, color 0x829314a5905b65a0b1692791a5084332648a556431286023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04743bab5761809a9b271692157694a7b87526495631253023410, (packedPaletteRows 11 0x5e200300894804a104500a2405310838815c300a0611012)) [(0x08a73a449162407b7595ba1359a75634868497535621912023410, (packedPaletteRows 16 0xad0006010ea0114808a1045021a8047300a9405c882a404504298185c091e028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x467384b578742ab83651935aa0738b38b6a2756021512023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398704ba564787a32059b815789b8a957498a2535621312032410, (packedPaletteRows 12 0x3c045e012684034084901045002208d0c0a84834121a0857024)) [(0x4183249a5780965490b768b598307b893398b6425621612032410, (packedPaletteRows 11 0x5e021300834083a0154a01a440f0c0a84854211e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4985658301734108b76a519b0789b539b745256221493032410, exclude, exclude, color 0x4a70546918973760715b518673659b89352b656921432032410, exclude, color 0x67b554479696aa5921339b711067482376ba484021302132650, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x482653793719aa4820985738a477a5893175392a5601142023140,
    color 0x0a584967435920a87a2387966a43737569092a655611142023140,
    color 0x3120536487aa7965096834849a27a4962658974a9621013423510,
    color 0x23457a4960a9748680135aa7261680a27937a5465611523023410,
    color 0x03a98149695086588365a272196a7654028453a95641213023410,
    color 0x05a748614a56208748837a629a675385760913755621142023140,
    color 0x0837759843a920546523987aa6765a980a9743855611412023410,
    color 0x03973541493a20576886a56a1898576a04975a635621412023410,
    color 0x86123049547546a6a937844785970865263789210a21103523640,
    color 0x02a3864482a0598778953a65a37397a504735a825611412023410,
    color 0x027a3953414782a83876a46958a83a170a7165295641652023140,
    color 0x75a7910632986a458630a81424937486a79684970912021371520,
    color 0x1778489a49385712a63a2068634a9387992316a75601642023140,
    color 0x60988702394064554aa5896125a47a89034a16977912126518420,
    color 0x1369347a578289479a26389785682064a4a628755601513023410,
    color 0x12754a3a84997258378654647588371a09a3185256016a2023140,
    color 0x9423715a90946a78605a4347365380569856a9315612271031240,
    color 0x7236913876809256a0176897a51098573853a4295641452023410,
    color 0x8a03593517048276186a79a527662845037846955641a23023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2336] treecertify1092_2336 (by decide +kernel)

private def treecertify1092_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x21837948936a193ba60a43b267a83b41a8942ab65610682024130, (packedPaletteRows 14 0x2f008f5001a103cc026440f12078883c411e204101456402b0815820ac08)) [(0x285a73668499317a3b0325b939746b4976a4ba265610172024130, (packedPaletteRows 17 0x5820bc0245401a90114208a08450222805528018903c40a6084101448092b2015840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x87ba135652b53b483782a6435670a785b24a7985921014204a130 (packedPaletteRows 17 0xd8808c0435201e841530069405c4806204d0c0684214108e060101496404b0425810cc02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x347269a83b859b3149576695870176585146b56720234014230, exclude, exclude, color 0x4725287a8932896096a4792a786193a837465a8150514014320, color 0x659347a2958476847026a45608671921769a859130312a12340, color 0x0778463a62a718945966517991057a495836756232314014320, exclude, exclude, color 0xb8a7524b6179406729343657976a8b392685a8a110342032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x426875b3457a5971630854978a3023689197364ab810124a26150, (packedPaletteRows 15 0x56080e90054202a041500a2404f11098843c41160915024b6101b04198116c02)) [(0x602b1865b36984577a9236436578597302457398a910142342160, (packedPaletteRows 11 0x3e041e821730099105c8086240310258602c24221094c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a9828356975b02547843657857a19589721ba4110462092160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96452835b271a83a97079681a279678596a36475b610321015320, (packedPaletteRows 8 0x4d005602169009280491014482a2101014)) [(0x5a784231294988b45609513723794b78596365746410321071820, (packedPaletteRows 10 0x170115500aa4045082a821540848825c21260841014)), (0x48a82639327146a5470798615279676589436475b910321018320, (packedPaletteRows 9 0x98088a0454c026501520228904c30160901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a06183794a258395a9807b2456b49875325847a6b10312724310, (packedPaletteRows 5 0xf88018905c412e0493012)) [(0x123848b8247a59a5620315676ab743a19b53a6785670625013420, (packedPaletteRows 15 0xe802704038029a105d00926007280991024481e208910288604421020297012)), (0x3a892746295489a278016375b97785a691736a585650123013420, (packedPaletteRows 8 0x3c40550406404510848605c12120841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5764b9b8839473669015835628395ba19485303120421521460, color 0x596323911538671b784624567084956428a7989012302574310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x316a4b589342b7192ab965a8725056ab4945b86a5620819014320, (packedPaletteRows 18 0xf40078203c021e0092a0034081a0144a01a440f1204884143022121504898213c0c1e0481014)) [(0x3475298973bb8817a60365a91b71475986b894575620613013420, (packedPaletteRows 14 0x2304158083c012520128415408298034808a240510898604c242a0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80b44632398643759a72547b49a178a60a5297835910312a12840, (packedPaletteRows 11 0x16202e6017280b9105c80aa204d0c068243410a60613014)) [(0x2a0467353484b3649b327576593158970892b576b810612912430, (packedPaletteRows 12 0x2c403e022aa015480aa08550222804b28058602410a60611012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50ab19335279627882654b697b848765073b4659b710312824310, (packedPaletteRows 15 0x5680170109804a98054a026441520218900c4212209109068241410a6048f012)) [(0xb4971a43627532a9620547a69b5047568857b3697910312524310, (packedPaletteRows 16 0xbc105e042b01178048c0135041281094023940448086240d11018844440aa0905042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa5272a3869597438a701342938496708456976456415182012730,
    color 0x05399764a976278276205a34657a541398215a942811032435170,
    color 0x053a928874a8596a72809434657a76435261549a6911032432180,
    color 0x3427a718a59286390493579a358a9645886594a26510162024130,
    color 0x253894787a5544a392769318692a301895a36574a410624061520,
    color 0x9537a9428a557734a842069545601746886293476a10312812350,
    color 0x179243a58a7a23986249678a1670379a8764389a6520614014320,
    color 0x4a86264a843763759537245798301376832759a66910512012a40,
    color 0x9578493362737851520649a165406754864298578a10312426310,
    color 0x97248a36975628a358961435a94064857814726a4a10231071230,
    color 0x3a7427542685a97218038a94685948947a646375a510123013720,
    color 0x877496363423725918185093493a87a64a1294575602165014230,
    color 0x57843977283a92a164062847456681a59936a2454910312068370,
    color 0x61a37489532478427a95a62973838041717a49635602516013420,
    color 0x25a74189a7384463680725398a704587376a42395310612962410,
    color 0x077a68935973218526534959a1884a670a392768451021362a710,
    color 0x893a62a4375a25870415699762165891743759685610324014320,
    color 0x7242a8496126a7580567a197836a8672421485795630531014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2368] treecertify1092_2368 (by decide +kernel)

private def treecertify1092_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x247392ab738608aa3b1701562895b84056717b495685132012430, (packedPaletteRows 14 0x2f10158204a802520128417280388434302e121708468243410aa0615024)) [(0x8a7392ab739904643957026581187640587276595651132012430, (packedPaletteRows 14 0x2f1011840aa4025082a8215402b94024880e21170c0b8485c2126090d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x32a584a305b7a18736072b47641702ba91768564b2318012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x219482689533704a16890725b5a3970564a69a585634812012430, (packedPaletteRows 12 0xac105e0212a0034081a0154882e210f084b82434109e048d012)) [(0x04b835238a667457984b174624968950238ab9355621197012340, (packedPaletteRows 10 0x308074807a1044c00e501110298423410860615012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b75a9839718062649678a3a48b36735a0356a45912251017280, (packedPaletteRows 12 0xac0425200e8051280b91014481e210f10218214c0c260293012)) [(0x47ba0283284059a86b98546117436296ba06958a5631135014230, (packedPaletteRows 11 0x564013008f5007a403d041a8055300a8844c24260605024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3829a648390547978708564438170a63ab76956612215013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42075363787a5a6b48196045b874652b678681b79013021521340, (packedPaletteRows 11 0x26102b04178082a1015020a805522038601c212a0615024)) [(0x03785035bb7a9238a4a6714b94a7268ba521b6854912401521870, (packedPaletteRows 16 0xbc2056040300854203a081d020e805130079403c8826210b0c068425c121a0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b73945620789a83649480756917420a316875625623518012340 (packedPaletteRows 13 0x158204a405508268217408ba0124a01e440714068844c0c260293012) [exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x18746a0958a258b27a0543876bb0a368628a356435162023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x785342a4a980257946186037a378690728a6a9855621145013240,
    color 0x071863934a4761586a692053926455a2748395844827013512760,
    color 0x4a30595468967126782784a3689a30a7859729a65631152024130,
    color 0x3a79274846309a767493408625a82542105878695615316012340,
    color 0x047625846793a98893a791a025546a8351629a175713042612340,
    color 0x9273046a895015684697a275465875792a027a896513341012340,
    color 0x56378204a950497374897a2597a65215860a53846012314812370,
    color 0x09575a4378a35673a121764834697980653a58694612201829570,
    color 0x49654a78303a6126782a7093784699074588a9245631152024130,
    color 0x47a89366a2825797481213607591a48a369395685602147013240,
    color 0x63407452816502439a719a287696a84952078a63a612713038410,
    color 0x459396582a71a847418a72596784528096aa27985603361012340,
    color 0x740961aa984485668387203a25983632549354765012017372410,
    color 0x3984257987a82736296580411743624a689a26975601135014230,
    color 0x967204a59573a6385985716a34a69085743a37894912241081260,
    color 0x6934283a54a769514821754a7489518a970a53165607396012340,
    color 0x70539479a83a69a754105826a486969753a3a2575621142012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2562] treecertify1092_2562 (by decide +kernel)

private def treecertify1092_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x249049aab528a2972610836538ab5b583a7685b95631146013240, (packedPaletteRows 13 0x58044a4025081281011407890044122181509068215c092e0283012)) [(0x04a159b63a798ab5b8267083b45733741a97934a8912258027150, (packedPaletteRows 14 0x308178080c022520128409410198034a006280312068603421260905012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0653137558043872634859456a4716a07483a89a12278026150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49b80a4632905273762769b5a7878549019573645612316014320, (packedPaletteRows 7 0x454022601720288904444222055048)) [(0x3842938a5939078b76045b681457b043968495315621126014320, (packedPaletteRows 13 0x158807c0255202e840d402a94014482a181509078424c121a084f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x09279a834b7109a6ba86915a496a7568a734b56324823013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1870b62673a9052298b7963819ba93b1043b9a685624416013420, (packedPaletteRows 8 0xac020e00a2900f20248815c0c2a0495014)) [(0x0ab4236789a87b62693a2b6987295038713b78a65614491013420, (packedPaletteRows 7 0x6101e9005420aa045ca0122043042)), (0x018254ab48297067b64b9aa9682617a9038ab9565623314014320, (packedPaletteRows 12 0xbc4056020684034081a0114480e20570c0b84254121e0609012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a048563764b55b9109347952a3b976457a651988b13021421630 (packedPaletteRows 12 0x6c2016010b0055420aa083d0082600910848815c211e0857014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2653707416a8608a941193a84a8597862745390315026423510, exclude, exclude, color 0x7950ab378425a7806934259a417658298a475ba123012519730, exclude, exclude, color 0x065a94270874316a438a4691586a2043592a739821357076210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x256a3149a05b78243b4765437567983b0b6371429701192b23150, (packedPaletteRows 12 0x2c202d2022840d300a8a054482a2215108a8825440a2060f024)) [(0x082b895b438026274739a1715a9a92750129a57b564315b014230, (packedPaletteRows 16 0xac0245201a84114107a044500a6500320238a034480e180704868183409120289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x586023a344a769163098526824914578671a6954a927013513720,
    color 0x041492739a6081879378a58a65378a59059a82746532214014230,
    color 0x703052443962897568a176299687569a574473658a12301514320,
    color 0x26780a33498415767997826554609651a5329781a81a302512340,
    color 0x67718202496a59848a95365364730657882a53679a01142372140,
    color 0xa6401893926752448036a5974a823786454783a96812015a53210,
    color 0x8060469379576743217548a798349a56356381493a12201521670,
    color 0xa86602594372152909486a43756943a8772a94838011052374150,
    color 0x9402789435175a836489107556713685973a5396a01204a361240,
    color 0x18645a72935370697884537a739689816a148259560221a014230,
    color 0x93520198574a4794683a85675460761a96947a317612203a31250,
    color 0x75a42a98a343706265965794278683794134785a5601125014320,
    color 0x41792386984a72a53597a68a745140578a7526945603216014230,
    color 0x4762385a8a592364891065749a89a657358291370612041371240,
    color 0x9234957148419a8725a38443567185a977635a296901062725140,
    color 0x83a8227967203915603458a156905782918259a75643614014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2592] treecertify1092_2592 (by decide +kernel)

private def treecertify1092_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0598536b748032368976ba5464875174650ab2633912213017280, (packedPaletteRows 7 0x4c80a222090c0b842241086048f012)) [(0x08a4538977894b3576564238149b52705196b73a3912613012780, (packedPaletteRows 15 0x6102f04018108a405d08228109300a910348092240910448815c0c2e048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1a4690372784942b7ba61b8a2970358468ba989032136416720, exclude, exclude, color 0x01639b5718734956570a8b498a489512a849b89212047572160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50724766b3807874b9b691834569b81601369a57a012243831240, (packedPaletteRows 9 0xb8205c082e01064045120b8881440a61097012)) [(0x8a1034b635a81756423671894569075842b87645b7122035a3210, (packedPaletteRows 9 0x138040a8055082a821540219104c411a1087012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5339ba287494b8660847a456a6291b1729a5389012013713240, exclude, exclude, exclude, color 0x9a059446b55329a387146b692086b561b52a98a142301631240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xab97526372804463a91458678390486275168a798902135415230 (packedPaletteRows 13 0x15840ac0456012ea017480ba105d0216804f300789034120a0843030) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b4256883170667aa657b874a3858ba3093854a13912231015270, (packedPaletteRows 11 0x56041e811340249104c808a240510258424c109a0493012)) [(0x0b7857aa627039b416328a5423b386b706348b154912541018720, (packedPaletteRows 12 0x8a8055202e821322069014c482221150c0a8423410a60607024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09546b280359b163792a4729879430736b81549312541017820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a85359a164916b139a425b894064785b4326587801203423610, (packedPaletteRows 9 0x5808ba0144c02a441520288a04c30260857012)) [(0x26b167285b938b9a0b8967437569a7865569a872a9011325321b0, (packedPaletteRows 9 0x98083a102502062409108188124120e0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x691a53843779a36546b437560b74533a5b297a7201102492160, exclude, color 0x4b2a67157a398398641a17b89376ba86a743b05102204634210, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5679135a8362435610974882a5946a7957a294539301023427610,
    color 0x0964a018a7523582472378163769891673a47365a612405351420,
    color 0x28a70493749369457a85914665807658a6a358725311204621790,
    color 0x285635a3776054a62971688947310845395184a2a401246321570,
    color 0x09a427628869447373a165356a158076497538a26a11302452810,
    color 0x5a480276795765a4017648349a8985632a3851292912031631540,
    color 0x487933720851736a53a64896273825690a5481726a01194524130,
    color 0x856a065914795237947641a554378083769a72683912231081250,
    color 0x15a540934978642671237a5886971673979823466801205325410,
    color 0x0962538744a095684a3716a9546947810a3619748012253a13250,
    color 0x916745034a3654925a627826a9458361415748938a02017317520,
    color 0x476a0983526576738526495382a09765378a54319a12104318720,
    color 0x849630a3517a21652968475a976174680783294a4601253723150,
    color 0x79857349416431a616a859286a76297835a29387a701025325410,
    color 0x8465936a4152715812a3496a8795807469532a687901203423510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2688] treecertify1092_2688 (by decide +kernel)

private def treecertify1092_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6b52a19749b7aa2583074836742b3431579374658a10026364120, (packedPaletteRows 11 0x5d202e8417410194054882628030c098244c10aa0615024)) [(0x4b529975a83a16a291064837a2879183459374657910026364120, (packedPaletteRows 8 0x4c045d402e900d420ba085502221811042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x498082734306a68794756a93a29b2951019a65725613417012430, (packedPaletteRows 11 0x5e01130045480294044809e2217104b8421c121a0497014)) [(0x379b3a5970824146298a063745669728426a84755710513483210, (packedPaletteRows 14 0xb00575008a081500aa5013202b8a00c482e2217108b8825c40aa180d084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x87064ba5597859b26597a3569a827b617b2a8a7124401812450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0ab249574786364387386b8169a490857178654a5623152012430 (packedPaletteRows 12 0xc20554026901542099400c808a20530c098483c121a0483012) [exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x6826478274933a5b70594a1b825b3a8737456b5120016416320, color 0x693827ab73a8a578b065945681793b58372bab9120012512360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9761882b3074537556029448679ab97682594387ba10312562310, (packedPaletteRows 10 0x1301094082a0144a01a4043108a88254212a048b014)) [(0x86474293693a83750b9254a4785153768528397ab710012512340, (packedPaletteRows 9 0x158086a8015201a820d4086a0124a01e2213048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28465371b4578453063a41a46b39a862553281abb510021a26840, (packedPaletteRows 12 0x7c10160227008f42039403c4826208d10238423c0c1e0493014)) [(0x745983728368234a05b64969517a345181628547b410012625390, (packedPaletteRows 8 0x7c103e0126a00940839404c502a1095014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x062737738554a399650428764941367889627a9125012816350, exclude, color 0x6487375946736a9714892a672805461a96385ab015321821370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x84297623857a44a59236289771a52a96710374650510813613420,
    color 0x3792665948247482a909473545651a2687a82356a610013513240,
    color 0x07459865a9a8318674269529a7671029aa4192576533415012430,
    color 0x463286138a7643750297548a41559376895264837810012592610,
    color 0x67a89379a6551a672503484921772a64938645270410813523610,
    color 0x2a9a75410367132883709a3865704785659172846546251014230,
    color 0x37056a3822a758215994207a4692875a948574636918013413520,
    color 0xa97248724189a3469742106a6158469589a82567560335a012340,
    color 0x36627a2895a34439a608296554694851a8513a947910012412360,
    color 0x3518229434706a29757a519a678683749718a6535604125013420,
    color 0x62091367a84654755a80932597379a264a8362974013018582610,
    color 0x6a13425977897385498031a478981946778146a55602265014230,
    color 0x57a613742352a9380829457684a39a64783a47969510012627310,
    color 0x9063527a7481834a63789579153807492218596a5642516012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 2816] treecertify1092_2816 (by decide +kernel)

private def treecertify1092_3074 (α : Type) (reject color : Nat → α)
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
    color 0x7283976825405471347a4085a64289a0687a38625661315012340,
    color 0x01532646a987305945388937a735989a7164978556214a2012430,
    color 0x0a96173463853878292490a6756a28a5937374659712014524310,
    color 0x4a582799310659764a06837163a58780659364755a21421013420,
    color 0x7926415a64823234a7a9617584295503468375646a01701581320,
    color 0x23a1269953853047986aa7081464a584a39473658601721471320,
    color 0x6967013849a27a55341805a61289348567337489a912042526710,
    color 0x268839a3752450671894659a19a27a27468976825604135012430,
    color 0x87660914378278954a9547623465a084593a93485912102326170,
    color 0x94a28736238518429116a097a76935967a83647573014210a6420,
    color 0xa57704a594896239853581a69476a0628a7638798912301631250,
    color 0x76a83a69225a443a5219278684597586794374659701301451320,
    color 0x63a9594a80742485a6704831a187589052a172a55623193013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3074] treecertify1092_3074 (by decide +kernel)

private def treecertify1092_3080 (α : Type) (reject color : Nat → α)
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
    color 0x05793742a86a407865121a591694859a0794a8166532623013420,
    color 0x5a4208996a74958364674a3583608657231627a87a12301512940,
    color 0x06875893741a5a76349a7041567243658394a1858612021529370,
    color 0x316a494787215a52362869a1456508694694a3858701302524310,
    color 0x4682067738aa7898495a05136234596527aa39285912341016740,
    color 0x8754253937637051894729a6836a89a65a4298675601412012430,
    color 0x718a29634a947059145385276788547a929578615603132012430,
    color 0x70680a324656748892451937963385946539871aa912021415820,
    color 0x9794568375a9268a422370851a8813679a4137565602415013420,
    color 0x09860a374579632974264138a5874856a8a127494913201621730,
    color 0x2a4a1879359419a46316825745665948a32698a47801302562310,
    color 0x7059a39a260842a517183256a69874690914635a5642173013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3080] treecertify1092_3080 (by decide +kernel)

private def treecertify1092_3088 (α : Type) (reject color : Nat → α)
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
    color 0x60492a82945483a374376551769a708698a935627510512612840,
    color 0x73459303701868641a9645429152a4593a5297486810728523710,
    color 0x1290798a376a4849a208675a792a3471947186936532816013420,
    color 0x207659136a854a978542a853927438304a7453764a10126376120,
    color 0x871247a63459508475631978a9681691538195765602342012340,
    color 0x20aa315325874095783986a46459584a748792a56910312472310,
    color 0xa8342199527690876325a4568a40874563a648597410312562310,
    color 0x79563984a87a2216453057a9128147698873a4965602513013420,
    color 0x342831a56045778456693225876a6049897684a55a10213723410,
    color 0x62a289743890a12857492aa876204586775a94185631361014320,
    color 0x2428a7954870364983062735796907651a8675195613452012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3088 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3088] treecertify1092_3088 (by decide +kernel)

private def treecertify1092_3104 (α : Type) (reject color : Nat → α)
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
    color 0x08762055a5981364467a957a5369316781864932a421402372150,
    color 0x584696a217918365139274a24852045789782a354801603a32610,
    color 0x3a850694376273a97875149684a7506285343a686912901514270,
    color 0x74982a3948635072896734a5a365865a818527695601217014230,
    color 0x597206484a30637a69359a17389781930631a7544912425051620,
    color 0xa41683a23793705789674114528954a38894356a5602126014320,
    color 0x6a342958a2976376248075975a21584a979483565601316014320,
    color 0x7a680a78508366842536473451a975a30536492a4912412025810,
    color 0x894a643657648375159274672932879635278396a901501312840,
    color 0x81293293653673744608a56a5797504699465a82a701a12452310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3104] treecertify1092_3104 (by decide +kernel)

private def treecertify1092_3200 (α : Type) (reject color : Nat → α)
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
    color 0x783673559372a864a2614768a944086351492a689501201421370,
    color 0x94670183757a6236a5a5491764739082596a26438912301541270,
    color 0x76856073543a625849195843a2645376a97421868a01201321750,
    color 0x487207a91684753649051368a63361874745689aa912025351720,
    color 0x27817503696878a63483454579364a527a2356415901021421680,
    color 0x8032695376a35584957046546a74876937916842a012012412850,
    color 0xa59647336a7435a8856149724582a0567172896a9601321021340,
    color 0x5a8a3359386197252591467a865469738623971a870120162a350,
    color 0x965a437467572389178046a873959864324531898301021621570]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3200 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3200] treecertify1092_3200 (by decide +kernel)

private def treecertify1092_3328 (α : Type) (reject color : Nat → α)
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
    color 0x626813297a8954a287593216945a207549a753647510103463820,
    color 0x9623878244705a359785796421a68291a19835625604315012340,
    color 0x9a53848635a7123a65824659546649781798412a0610302124350,
    color 0x8a8744379609529153506897a6804586735968745612321014320,
    color 0x787912693a36465339a2845a348048a764286a976810102472130,
    color 0x3799a6a48028316504685a48936a0472925846715612531014230,
    color 0x9648a65293445a167254393a496085736a3291585610102328140,
    color 0xa8523796038376a90297584516798061a7938a165614542012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 3328] treecertify1092_3328 (by decide +kernel)

private def treecertify1092_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x045248a12376a578396829786a57a29386097357364601104354120 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6146] treecertify1092_6146 (by decide +kernel)

private def treecertify1092_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x183682942a3874055947647536aa3678a71991a2568650215013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6148] treecertify1092_6148 (by decide +kernel)

private def treecertify1092_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x36035219487aa5396a9787920545469473582785a46801012462310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6152] treecertify1092_6152 (by decide +kernel)

private def treecertify1092_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x583a8697a42821074269a359179a2817368a9371458650465013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6160] treecertify1092_6160 (by decide +kernel)

private def treecertify1092_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x268062a4395645874739870455a193745a63a395762071012312680 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6176] treecertify1092_6176 (by decide +kernel)

private def treecertify1092_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34a982565694732a183437085976a81847697182956650215014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6208] treecertify1092_6208 (by decide +kernel)

private def treecertify1092_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x399504874643a55a62328a53967519806741a274916761203128450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6272] treecertify1092_6272 (by decide +kernel)

private def treecertify1092_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x389a475628710319736079a4584a964037a6a364581652521014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6400] treecertify1092_6400 (by decide +kernel)

private def treecertify1092_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x790326268a80474a35852a7913715698a470a467918651532012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 6656] treecertify1092_6656 (by decide +kernel)

private def treecertify1092_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2603a53278a079198348126577a925978650586791a654341012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1092, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1092, 7168] treecertify1092_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092 : Classical.choose (branch_form_goal 0 4 [524, 592, 1092]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1092] [1168, 1282, 1288, 1296, 1312, 2066, 2068, 2084, 2096, 2114, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1092] [1168, 1282, 1288, 1296, 1312, 2066, 2068, 2084, 2096, 2114, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 1168])).mp certify1092_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 1282])).mp certify1092_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 1288])).mp certify1092_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 1296])).mp certify1092_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 1312])).mp certify1092_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2066])).mp certify1092_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2068])).mp certify1092_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2084])).mp certify1092_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2096])).mp certify1092_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2114])).mp certify1092_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2120])).mp certify1092_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2180])).mp certify1092_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2192])).mp certify1092_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2240])).mp certify1092_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2306])).mp certify1092_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2308])).mp certify1092_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2312])).mp certify1092_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2320])).mp certify1092_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2336])).mp certify1092_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2368])).mp certify1092_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2562])).mp certify1092_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2592])).mp certify1092_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2688])).mp certify1092_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 2816])).mp certify1092_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3074])).mp certify1092_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3080])).mp certify1092_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3088])).mp certify1092_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3104])).mp certify1092_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3200])).mp certify1092_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 3328])).mp certify1092_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6146])).mp certify1092_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6148])).mp certify1092_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6152])).mp certify1092_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6160])).mp certify1092_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6176])).mp certify1092_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6208])).mp certify1092_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6272])).mp certify1092_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6400])).mp certify1092_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 6656])).mp certify1092_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1092, 7168])).mp certify1092_7168 ht

private def tree2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x72463534a608b798b972ba69735a414b2a898b34a312013016270, (packedPaletteRows 8 0x2a4024c012441112068843440960903024)) [(0x7b9136649105478396584159a78a9a85326275685623027021340, (packedPaletteRows 14 0x1f1003500ba405d102e8417410aa025d0092220310818815411120615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x354b77a469739725a06a4836581825b983645a5212013016270, exclude, color 0x4175b540783628364637815a1996a47b8b65956321025021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2497a1683b0b23a897abb492a7b6438176a169875613062021340, (packedPaletteRows 10 0x2b01094804a103cc022441112088181c092e0297012)) [(0x36974b17a404785b592389ba2831aab9241485975621035021430, (packedPaletteRows 15 0x1e202f040d5001a4035101a840d4086a0235009e600f12078844424220611014)), (0x3274796a48083a5879a6b892a46599872561a3655612041021340, (packedPaletteRows 11 0x1e200f0405408694024482e2203102b8485c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa052837956169533749426a565a97b32467467a18712001412350, (packedPaletteRows 9 0xf480ba0214422e109704498185c09260293012)) [(0x645798825b18b5a374ab2675957b62a9368b8271071a001612350, (packedPaletteRows 13 0xd8809c0425201288094104a04250112804722038905444260915030)), (0x57a26883240639797b37a468b49781492ab683494812013015270, (packedPaletteRows 11 0x2e2017020b808ba0454c02a5013220289044212e0907030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x591435786291638279a64a43573a9425164a808712006425170, exclude, exclude, exclude, exclude],
    shareMany (0xa8372994580564967817962ab214727a1386a3855631046012340, (packedPaletteRows 10 0x2b01094208a041ca02e210f10298604c212e0903030)) [(0x49a836374204515b7a7a8b6461a78218763b72655623015013240, (packedPaletteRows 14 0x1301135009a404d0826820d4089a024d00a2601528088904440ae0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x514b7372605483a5967a49436ba45671754a86a291032012530, exclude, color 0x265a839b6543591962ba8ba89414876089265ab014532042130, color 0x3027667344585298193565984794218771894a8162003513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50a9272447936837b416487574b686892a336b59b812005351240, (packedPaletteRows 9 0x13300a940448826240311098843409060283012)) [(0x542a6537682b47ba8419b8539a53787632ab81a20716001321650, (packedPaletteRows 12 0x5c202e081282094084a022500aa600f1209884442126090f030)), (0x065b54293ba27132699840b7a5814795042437658412613035610, (packedPaletteRows 9 0x13810ac045d401e8097300b89054422e2053012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x659a476493134562073a9a82153692a44376589012517027610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4237833a46a269868794079a129a58193a6956785611042021340,
    color 0x67345737a5024682a96382958914758194796854a511032021630,
    color 0x43a56a2694a91757890842a583794751839925676511032032140,
    color 0x2a3486341792696753079458586a764851a759a68a11032024130,
    color 0xa499a28439371655830857262174962789a765a95613045012340,
    color 0xa481533a843956729a05168492647271639398a75671025021340,
    color 0x874aa15693287679a30516824965a239657387595612048021340,
    color 0x4687a9285763924a78539138a43971a5218974560512006461230,
    color 0x2574a6684a0a98319843a429769165495a8812655633012012340,
    color 0x4a6769389252487a678289356154692514a283970711003513260,
    color 0x794375835704a6912368a1495649191a84768425a521032027830,
    color 0x29896aa65967483375517324782493845694a2180415001312670,
    color 0x19672aa254857876290538949473638621a216975643015013240,
    color 0x3426385752693a8795918743492a7896a257a1820716001521630,
    color 0x87479a6502864234655491781958761857a7a492a531032021630,
    color 0x255917a376083a27a89437689546569872a8a3944912013056210,
    color 0x17934579a12a5066537a9782a3698485796826955604132021430,
    color 0x9a42168469580433580923766589775294834765a312013752410,
    color 0x2a9358684797aa56244780311476871568a839265601253013240,
    color 0xa8860437372144579a9267587a45909651a259815916302126370,
    color 0x76249a83074a5456a324a971a8756892375358165612081012340],
    branch [
    shareMany (0x5296477394068a2ba8375ba9846571b5964a52464812013015270, (packedPaletteRows 9 0xf4803a0815011a601320238881c0c060487012)) [(0x59a1a338458b7524360724156458a26b3787824aba12061071350, (packedPaletteRows 12 0x3c40360226a0134808a204d082682134089a0254a01e4049024)), (0x603a48178924735435b9513673968524678847929812001621430, (packedPaletteRows 15 0x36202f0215500ba0854c02a2815120a88854422a205709028245c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62437514a705968a61b78a39587746a828936b249a12013024610, (packedPaletteRows 11 0x5e04230057410498044808e2807120b8485c0c1e0497014)) [(0x35474515a7b72946b106732598a29b6748436259a812013063b10, (packedPaletteRows 11 0x1e202f080d4205a024500a2405714078843c40a20851012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x974366827056b48b4b83957219b8673745196a6212013097420, exclude, exclude, exclude, color 0xb025482938756494631a8a628964a5347586959112003631b20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1763ab8a49079469b7b53aa9583487a1924179b85623012012430, (packedPaletteRows 12 0x8c400e020ea00f408698044a01a404510288605c24120497014)) [(0x98bab6379a6057414309b77268a2789654ba95165615431012430, (packedPaletteRows 13 0x78809c041d202288114202a024500924055120088834300a1081014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x039734156258a3a157086a676a7032832a46956142814024310, exclude, exclude, color 0x40586972a5636973984834577368a51658347a8212001741620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1278b39b46ba23960487a5a85964a5916691a48b563201b014320, (packedPaletteRows 11 0xe020aa0054102a043500a2600f28079014448261207024)) [(0x18739698b4ba3267074859a93464129a6645928b5623018014230, (packedPaletteRows 10 0x701038028a1055021e500f202b8a01c442e0917044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x039484b767a8a16246b9889b68392a89b236756123714024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x413866749a938970ba483987b6b8a979b8a2156212074014230, exclude, exclude, exclude, color 0x546854739589326713493671746859a759468b8121002327510, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x378189b65a243436096345679582459789854261a512071071230, (packedPaletteRows 6 0xf010f40289405c302e1205084)) [(0x5783b4b327a9895806314aa4853142b37632ba494812059071250, (packedPaletteRows 9 0x158087a103d021a804d20228a03440ae120d042)), (0x603a29988b7634352951a67a982546978148b3a7b812001671420, (packedPaletteRows 8 0x6c043600aaa0153004890142416108b044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x59ab9278952a4370728b5b7434876173a15b9b8112035031a20, color 0xa83ba6b592744368475b768a2980739ba428175012461091260, exclude, exclude, exclude, exclude, exclude, exclude, color 0x716a33624875b79a691455b6897ba298274ab49012504521760, exclude, color 0x51295a806b7335b73588431572984a934782148612046061250, exclude, color 0x54630378b6879706145a98542b593812438599a016421521360, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x241869759aa723898409586a4753a165768375925613042021340,
    color 0x602aa61a6437198538589643576893a47794815a9821002752160,
    color 0x32185948730a8796a2986597a366354977946a235614012023410,
    color 0x4823a5651770327806938a5347673a865985a627a911042625140,
    color 0x801396a634658474a1736a592a489571284725a89412003523160,
    color 0x3097195351834a244a786128a56867a3297436256416004527310,
    color 0x1927a8527436964505a467496a8213a98378a9525683015012340,
    color 0x57a86431982349548378216a69a2893a765475630612001571420,
    color 0x69241954277538a345138796a756169759874a628001203632410,
    color 0x328476a932584276a9956a47456786921279a3180611003513240,
    color 0x27a6137829853a19a849364357614a938569824a3901072642170,
    color 0x6497245378a15845378694493a78a2961289a3650512005613240,
    color 0x54319468372a1a670625a4435679a538727153687981092025140,
    color 0x269a9847682535368971543a8417a6492475239a0511005427610,
    color 0x75a52864861953466028755394793107414827a94a01236732150,
    color 0x08821963717a935346496785953a65a92712754aa712004541260,
    color 0x259475368a083245a8a3695446569271884163a77a12013016250,
    color 0x279348839718a056351729a586945a78671629485604231012430,
    color 0x27a63735699879151980467a49345817a81a24675603256014230,
    color 0x0795a826769233466913758367a289574453798aa812001541260,
    color 0x125a496805a92817a483569846169785171258695632073013240],
    branch [
    shareMany (0x50484535972aba3b72167395749156a13942b948b812008371250, (packedPaletteRows 11 0x4e102b04115006a022488222811120684234112a060d024)) [(0xb8972843a8456256a9079654697ab157283574983412014017260, (packedPaletteRows 12 0xac205e082f020d8088a40551022810b202a86054112a0843024)), (0x86ba964394286574830674522a8751573683a579751201401a320, (packedPaletteRows 12 0x9c2055401a811730059101c80aa220510898604c12260883024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189a18642475ab724602679872b4a76353a564915635031031420, (packedPaletteRows 14 0x2f04114808a205d0822809140299804c882a2415110a88414302e0617024)) [(0x42a17b7802b4638576609852b978149a79746a515631532021430, (packedPaletteRows 10 0x1304138026a081500a6404114038900c4202088d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38b96079a32ba37a4b97676447b6956a493b15612102a041320, exclude, exclude, exclude, exclude],
    shareMany (0x8a9265b20547632869718a175a967a8494a978355634023031420, (packedPaletteRows 11 0xe022e90154401a0414421220570c078485c211e060d014)) [(0x26ba741294a874732502868a562346587738a1655615031031420, (packedPaletteRows 13 0x138408c044d102e601722079014c502a241511098604c12260893042)), (0x986412170a45b23687b685a73927a68413b5786a5624035031420, (packedPaletteRows 10 0x2708138209c0145022e221510848813c112e060f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x524a581387926b39068b9774613978b2363b74a53812015075210, (packedPaletteRows 11 0x55400a805530049103480aa2415110a8843440a20911042)) [(0x59b1ba864738a78506723a24a6b321968a3814696812057072150, (packedPaletteRows 12 0x5c045600a6a0134804a204d022e441720218a02430120887024)), (0x72a96443358b6b9309a856684a91572848a9b743531201301a260, (packedPaletteRows 8 0x7c203e041b01055002a014480ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31949728ba76a38b01b8a9ab7387ab924894a2175624031014230, (packedPaletteRows 8 0x8c010d081a440d12048845c109a060d024)) [(0x839a681a74b619b7057368ba1964b95a22756ba95623017023410, (packedPaletteRows 11 0x46022300474083a021d00aa6005202a8883c30121089024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa07b95469b6a5149a826824945378689a465bb6212001814520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x094aba3786896a3b0813896b6870491ab294656214231012430, exclude, color 0x96547416a6849753642849353759182168b790b123002523140, color 0x4a3593a81768505793263a759147a8764921a28821062064150, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2085a66231649753489a75866458957a14759382a913002172360,
    color 0x263856a23089575492719a1978a9a64854897a635604123031420,
    color 0x0683274189406759953a282175aa9853072a4936561a416032410,
    color 0x4023657558367193869425534769a478328349a7a911002782160,
    color 0x9043268646179218455a943678a9567589153827a712003513240,
    color 0x306976487125694a58349224a8989a4716514387a712003513620,
    color 0x319573a27866a473046198958a442859a87a46955621036041230,
    color 0x5443866773a98a96329a2158283a589a654675430712001541620,
    color 0x6351973672a358a296978543487a97651291684aa001402421630,
    color 0xa24569677382a394689631455462a5978849275a0711003531260,
    color 0x6702165a82049752894823436751863453859a16a991072436170,
    color 0x7a96424256789473293785a589489a16432541a60311003652170,
    color 0x7668a0349175a879409756a273621683a98234511301524524870,
    color 0x64758447925832a9387645a93169a637121537890512008631240,
    color 0x688a54027989453827953a43675a3917675296a83911042026140,
    color 0x23897a34640854953605a467a7659517382872a97a12014912860,
    color 0xa3742837860799465a0581a7465256189579a3266812043153240,
    color 0x18934789275066938aa812a576946a8797a219465604132021430,
    color 0x2374563409826759840a526597a517386a7683599612014a14320,
    color 0x066a27453873a98684136797846273a4978a39425912001412a60,
    color 0x67151739568a4392014a954769a89546795843765623021041320],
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
    color 0x8075649742127866389559238145949537636754a621001314720,
    color 0x289891152a7063867a384531a3429539148365474901627075620,
    color 0x0852031549673923587421894695897354637645a921801671320,
    color 0x29703aa352a6864231580267174828713a9356744901516875320,
    color 0x7635288251968a3a879314379539a1449a2684560521005461230,
    color 0x70a458948262a375322697a8892a15768a137654a811004614520,
    color 0x503234948721a9682a6a9825a87944a8613376547411005653120,
    color 0x289254989751316a544803676378a76103937645a001524378120,
    color 0x5a843962731982a83a272a9851976a58397375467001601516320,
    color 0xa53258493204a37687418697a35987852a4374659712016065210,
    color 0x617285a52943a97529879a83847169518a4364577801023431520,
    color 0x4587832159a562834907943286a1964a358375469a12012067510,
    color 0x4196987263a495746295738a23a7183579137564a801024513620,
    color 0x4966789285a972753a0a92845861378629337546a312014046710,
    color 0x28a56973758921432a46a289a8941954381376455001706416720,
    color 0x94a216a4795847375a8909832638a856934374656312012052710,
    color 0x86572026919308749386a145a2796168579375465701423431820,
    color 0x954613a648736298240958374739a275894375468a12016075210,
    color 0x87a20959233144268316987a65a7897a65036574a701421469320,
    color 0x50621839a9072687548493a2438957a4896376459a12012453710,
    color 0x65831a35745a24896287214a96a78a78356374650521001461320],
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
    color 0x5069748637214694a682935a275a9485134a59767812003153420,
    color 0x825448359a7a62892a376578465174059a7365946901312014380,
    color 0x0279a5427637908a486839a5a86865a7295826475611413032410,
    color 0x69a8291263738397412045784657594a654a78698a01312042310,
    color 0x5023989a35298a7762a583576146567219a8a269a711003613250,
    color 0x903852651a7a8194634739253a629847aa1497585812005742130,
    color 0x5076a435a26844679521836a897317589982a1347a14002321560,
    color 0x359a76910271a852a4170936465982675683579aa421083653210,
    color 0x435634974a510a826518089763a947a5941375648912028617520,
    color 0xa8928643576843a7564a0237983956715172a5965691012012430,
    color 0x23418a7528584939a76367a84568a974563974a2a701012562310,
    color 0x76a45281453867954803762991a2865745637948a912013032510,
    color 0x8366a77264395a579327489645659371a19382459401012512360,
    color 0x539452a6987a371459046378a16284539863a7426712017082510,
    color 0x53759648249877934a628415465175689a8219378001302621340,
    color 0x54778a6342a513884a5636925195623947a734980812001612450,
    color 0x1983478a61295046724a7698a8748569a74a69815603132021430,
    color 0x0a37869814493176898792a53565428a326a74516a12001532490,
    color 0x7453262859874694859a607189619a578a2178955603432012430,
    color 0x7372944656389a485705a68363a85746193681744812029051720,
    color 0x609417a9703a42485395783a856a46890485a7915632127021430],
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
    color 0x24893574930627893764a9588a538195757618326511042021340,
    color 0x416364859a208a478a2913a932637694897418365602175031420,
    color 0x0278644912349786598057a175658604997468526513213032410,
    color 0xa439851297358742a30169256748a59649136a755667021041320,
    color 0x8952743427064955936876846a5374861752658aa711032012930,
    color 0x62358094a502791867748937564897a454517a32a910162425160,
    color 0x564780a209128869534a5237564a7954323475a89810162347160,
    color 0x0a942798348056274a98a58126a164780485a1975673523031420,
    color 0x495378619228397578a27149a9564863a45374560612001451320,
    color 0x48536169472a78373a640789a1895a986983a5615612042021340,
    color 0x36823945a3917a8579a17816456867539a6874350912002562310,
    color 0x786245396a057684739a4543a7158746161548a7a812032012630,
    color 0x738057294a038a32989a5742765897a501a359785661421014320,
    color 0x98353947784632a8643765a69854652786572a910712001521430,
    color 0x295878a60a253874a2a926695a849563814836955631041041320,
    color 0x83990a436227489a874273816451359a134374560a12608176920,
    color 0x2047166a3959708384798a266549876544598237a710312542310,
    color 0x2355a0a6897469536462474976881305a92578a30810712412560,
    color 0x472368932479a871a22056685a21a6597a1367485609413013420,
    color 0x0a363847745134a795896337849295817596472a9812006126530,
    color 0x379a83790743a69a74a1639a86545168924168975612082021430],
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
    color 0x90a2567621836153571739845a9589a626498a754a21003732610,
    color 0x7820681924647a33743a65a89154058675a463929601213572410,
    color 0x506448a693986a4521358449a35385169835a6277a12002123640,
    color 0x8927547a6898335663285446a955496701576349a401213012780,
    color 0x70363228a4547193748649359287a49186252867a911005652130,
    color 0x67483193481a247539576445896a9186252a76980721003623140,
    color 0x5036322a94817374769835a7493879a62295876a4a11005652130,
    color 0x5036763a897a437567a924924754283651a94368a821001512370,
    color 0x04660395612489a37479a845584a7a97563785628a12102521640,
    color 0x52349aa9841438736596712468a793675876935a7a01201562340,
    color 0x8430877462567a3364174685a9490a872629831aa021501512340,
    color 0x24957396456359737448257586aa9386717382468a01012612950,
    color 0x8439285279536374274635a6354784a69149678a6a01012512830,
    color 0x8430a6a8a46533742983656538990586456419277012102521a30,
    color 0x8429a4939a345356162784294a80a2675658a2197051301612340,
    color 0x0455738651278933746891459346571946339862a912002621750,
    color 0x08a7a457431839a375638294934428765a9728519421001512730,
    color 0x697a8079328a754354238645a96105974249a7355301213412780,
    color 0x8241759547596364763825689a75684704728639a901213032410,
    color 0x89a5965308376374641a854568a24796376a4159a912021021780,
    color 0x04719624643813758359747946558a9621895276a521003632140],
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
    color 0x830a28a5734797186997642a4566918402619a385910312462370,
    color 0x42396a91a707572983876565824a53869871596a5a13021081320,
    color 0x4268953a54a4856a074368928a57a1625837169a5611023023140,
    color 0x165aa63892573542a489169738424678049187658602531041230,
    color 0x034a75569a7019817327a9468346a4678a0984656512132024130,
    color 0x295579796aa848a4072a89345678439656a831244611062025170,
    color 0x7534764305625489328156a928389743a96a43876811095027410,
    color 0x91888457076634952176a8a73253a98757a651495642036031420,
    color 0x658476216991883529a7483675923387519473650912004354120,
    color 0x43896262840477596387a594294783682a1298565613015012340,
    color 0x281326596a9a8685940a98414567834a646a3912a713052012350,
    color 0x4a338787267051238504a92849607486595a46315661a21014320,
    color 0x2356944352738465918763a832482957457498120916001712560,
    color 0x6a843145387958365749328395a2769187952a160a12004624130,
    color 0x378a1a89a938796201375a94a8727684949521685662041041230,
    color 0x4032879a24a1857a837560146239487391a564733410625156820,
    color 0x068327a2749154a65959a487456753a8626938718713002162340,
    color 0x37226494781926849a28a1a7958486079891a743560a361013420,
    color 0xa24310874359a5649a2863739a868947049387650810215752410,
    color 0x78946746a973694a6a103827a56085429942a1375810321321460,
    color 0x736aa5980271729593a468481758529a761379855624013013240],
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
    color 0x08250436735a492a731a9758968a2794646789236751801321450,
    color 0x5760843728064139859256a641385694342693579401712327810,
    color 0x2475698609854374a427969854763a15837912655611032032140,
    color 0x2498a537526175a38379426a817795380593478aa601412024510,
    color 0x403135376a7955624a7256489587489623a9a831a821001621340,
    color 0x40953437632a487672485a27918986731a6587198a11005625340,
    color 0xa896549372458a791637547598a426839374a1680421001631250,
    color 0x25333786254954a87a095268a7317603847691a3a001412827450,
    color 0x0a945837769048435a2847596189a5768107325a9a12312012340,
    color 0x25949336672a493a26746158a648573421a347890881001721360,
    color 0x05494836a93056859227654a5a848761081a36297a12312014350,
    color 0x7481593689364924534857a584762758326937a15301021721940,
    color 0x8432a8365970457370395667958067398a1897629612412012450,
    color 0x24374935a569468386a147689a4a3792517268395901021721340,
    color 0x648736508349a634139857a736984762024a917679015a1521430,
    color 0x405764369a70467395269a54a4895517680532878012312a12340,
    color 0x6a38943694a054789a1503464580273585a381697821621521a40,
    color 0x76715a355a30448936697582a76206873a9248719601421821450,
    color 0x6452083603874735a739567653951768098476528012412912430,
    color 0x7831a736865462a35960416795a207358a2358479501421427360,
    color 0xa43a3763784582471609539a8657460a824681a78701521521430],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x34156a3947a0765882579a92856a897963a128316a7651042021340 (packedPaletteRows 6 0xf10078204a104ca022440b202),
    shareMany (0x21889347a5330294649a75a13a3687476a589741682560162021430, (packedPaletteRows 4 0x2c100d021e5011220)) [(0x4a25798391a038577a342845926574968a57817639a651021041320, (packedPaletteRows 4 0x4c0155020e500b202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03773964a1529a0864858279aa1835853790926a843651412023410, (packedPaletteRows 2 0x12500f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82147a83a722699435610895763574a98724794625a560531041230, (packedPaletteRows 4 0x8c104602230053220)) [(0x19a278aa938276732460461783657484295a48162a5655031041230, (packedPaletteRows 5 0x38809a104d04268113402)), (0x12a799aa316835974324051865267438795a8475369650621041320, (packedPaletteRows 3 0xe008a9011202))] [exclude, exclude, color 0x9480a962317a79846208353457676953a257a3898a10142352140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2364475834607925a527379a8219186a617485a5986581032016430 (packedPaletteRows 1 0x7408),
    share 0x07a45074869821356892398a735467a3795497234a5691102524180 (packedPaletteRows 0 0x0),
    share 0x08952067a931454a68552789334576a3489668239a4761102432150 (packedPaletteRows 1 0x11408),
    share 0x83a179316054627928aa451861763968a759429a587562034041230 (packedPaletteRows 2 0x230107420),
    share 0x5284a397a8638a794763291765a2948569345837564061001541320 (packedPaletteRows 0 0x0),
    share 0xa8829764593031567461869a275172a928a1215a378563045012340 (packedPaletteRows 2 0x2b1015840),
    share 0x563a736a928278956894a4178624568a145993412a5021002541360 (packedPaletteRows 0 0x0),
    share 0x8a59728138a076a992543197a26754396875a437158654021041320 (packedPaletteRows 2 0x230411808),
    share 0x4562528763531a79374896a2598765a948672a83941071001412350 (packedPaletteRows 2 0x130209808),
    share 0x43a22479a849865728306a951386a5852a947195628651031014230 (packedPaletteRows 2 0x130109802),
    share 0x482a9a53679284a57466143585264a8573293798162061001321740 (packedPaletteRows 0 0x0),
    share 0x41a853567097388a436178a956257493a67473a4156562021041320 (packedPaletteRows 0 0x0),
    share 0x04a92939365372187682a42587985a7957a63137546681004145320 (packedPaletteRows 0 0x0),
    share 0x0864357967a432187a934a269484658a39172539871591002126340 (packedPaletteRows 0 0x0),
    share 0x29843857856174a361a343625a369847908a9a12768560291012430 (packedPaletteRows 0 0x0),
    share 0x05788726923a649736494638552a683915722785a31431004152760 (packedPaletteRows 0 0x0),
    share 0x718465a3a92296a736819a7549583446785028471a6560231041230 (packedPaletteRows 0 0x0),
    share 0x04579843643215659a32976488657936781a72a8561a81002127340 (packedPaletteRows 0 0x0),
    share 0x2119a3768a3875724630836a59a7568549a765a7841564021021430 (packedPaletteRows 0 0x0),
    share 0x63189792aa75388a95201756425674935678381469a564021041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2308 : Classical.choose (branch_form_goal 0 4 [524, 592, 2308]) :=
  from_hybrid_multiple_tree 0 4 [524, 592, 2308] tree2308 (by decide +kernel)

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareSome 0x317432659484b9a8b5086b34ab561b987612b8655621093013240 (packedPaletteRows 10 0x270403420aa043cc01a500f220488444120a0841014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x563879375451a9341719a2827a98b287505648a142031042530, exclude, color 0x0b29634727ab4835778a695641ab96106ba9256121347012340, exclude, color 0x364a27a4b32b5a901b7938593aa5697497b8a56124051014230, color 0x7965a6753425964487b31a4b37375980b61858912302102b640, color 0x48971232a8a7352358094b874557498a9584106102371451230, exclude, exclude, exclude, exclude],
    shareMany (0x8493267a3418962a7bb31a692960967ba18a94b75671023013420, (packedPaletteRows 11 0x46202304178104a2025082e820940438813c30060901014)) [(0x7293458a9416764812093867ab5b87a34914b68a5613026013420, (packedPaletteRows 11 0x5e010a901330089401c422e1095048b8220c10ae0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6304682a4a86793746298b79580937a19281a4a113502512360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b95a439826a68b270365a98251a7654988a4975625013013420, (packedPaletteRows 15 0x26201f01038044a400d010e80533004940348826221110228604410860481014)) [(0x9a438513765288a37907527b5a927904a5864179b512431021430, (packedPaletteRows 9 0x138808c1055201a80492203884344096084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86a12b35a825679807b326b38595b7a932843675961201607ba10, (packedPaletteRows 10 0x12804728079100c4212204504848212c09020289012)) [(0x5b078623583a9a3217046864358862a74b3463799812051416250, (packedPaletteRows 13 0xf500ba405d102e8217408ba013cc02a440f120788414302a0603012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5082723a9b34a3b16047974b9a7ab2434739a38912051417250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x459a8b3727616253820457b841505674389795866713012a24310, (packedPaletteRows 13 0x17808ba044cc0265013220a89054442a2115104a88144242e0905042)) [(0x526134834569367207964574859b6492783a78313812081071250, (packedPaletteRows 14 0x2704178042a205d012a8053220b8825440ae109704448215c09020295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x596833725645979425343758019743688349aa8126012017650, exclude, color 0x5349a65473b5a16ab54a435707492a63b913748212091071250, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x34972968a4287235a164988753904182a9797615561a036014230,
    color 0xa360164297a87a42638459714962908745159a374012503531260,
    color 0x38122856937a7681057943194566497a2587a8565642013034210,
    color 0x36482954a3a982938a0583767a413680712495649112015765230,
    color 0xa2405a9437681257818067a338967798064748295611352024130,
    color 0x75a387624857a8a3599802564560164937a2a6974613012912380,
    color 0x02427535678a99786396246348776904158a59675811432012a30,
    color 0x25a4397a4869537658a234347a801876359825a79716012012640,
    color 0x8a34926948a716a504782912576a316798598a765625014014320,
    color 0x739463472468126a02a5343957aa6715938689375815012027640,
    color 0x25a6178991a7843a83792649a530498571a627845631052042130,
    color 0x483627853995617654219078a41977821357a5865602346012340,
    color 0x8340452517724a496190786369a6a5280743a7955712613038210,
    color 0x91416558273a6758623a142a798865049a764859a903421031620,
    color 0x06968a23184392378a795459a187492a58034576a812016546210,
    color 0x057413786a329358a8924757892832765a0346759a12014654310,
    color 0x32a5a724768938670834616a793894652a74581956120a1014230],
    branch [
    shareMany (0x5a71953b5ab2643709731694ba827469a586b2758a12041041230, (packedPaletteRows 11 0x1e20170115420aa081ca01a40470c028424c122e0881014)) [(0xa29856538b47963178694b17948094b2673b73253612015075280, (packedPaletteRows 10 0x171015810ac0456010aa01130099014448120841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1794a564583822170536a8a7635b87a518a412695623074014230, (packedPaletteRows 12 0x1c0446009e8053300694024442e20870c068425c112e0481014)) [(0x21748b692a8a33b50a5749a8927ba897194753185631024014320, (packedPaletteRows 11 0x25401a900340869404c80a6204d0c0684834212e0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2605775b3a788420b65382a69840a747683ba56131425013420, color 0x40978a19b7b24698345376182a896086432a7b8132014a63210, color 0x4268575496ab20ba936816351a2b579856ba456393014014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb347251876a85861025ba45a696a8b75324b76386513012032710, (packedPaletteRows 11 0x4e0126808930049403c4826209308498225410a60481014)) [(0x524145b28767a8a906924b364a8675943795683a9a13012032710, (packedPaletteRows 13 0x178805c083e00ae9005402b940248086241510468605c21220601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21463b816a753921b79aa874605a94b7637b65a25643012024310, (packedPaletteRows 13 0x158088a404d08068111280490134482a210f0c0884844212e0601014)) [(0x2b434a98a66351727846a9257045678398a637155615021014320, (packedPaletteRows 13 0x5880ba804d202e8817420ba045d0122805328049014c301a0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa168b4763a27194564785b045968377396b2856325012024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x826b8aab3784370963751349b94b12a687ba82915712047041230, (packedPaletteRows 13 0x118082a204d011a600d28069015c482e22070c0a8484c21260481014)) [(0x927468b5873531ab45681493507528b436583b473812016076210, (packedPaletteRows 14 0x2702138046c0115102a820540249805ca02a22150908824540c020295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x720896a67434251763849a95a274860159743a850a12103536120,
    color 0x209389436a75619a4758a5763782561904718a568613024524130,
    color 0x2418876937a7a9a8961594271093a48276a573945613026024310,
    color 0x25a638782657a3a2048936496a89607418a374658711025954120,
    color 0x32a23987467a39560465a8658718a56374a738515611024014320,
    color 0x788375592aa5749604a2855466a08431721379469213012618350,
    color 0x6a7185827636992772a843567a41358692548913580104234a170,
    color 0x488256936464840723a575a92a108756436957a85a12013713620,
    color 0x1a741864917856a94751927a60829357627653985633024024310,
    color 0x74895a57276561492837a186308374596329548a6a13012024510,
    color 0x2847617a8a9a61075982149579348567a7923a545635012024310,
    color 0x8056a97514269345473186a95730392a8752a8799a12401731240,
    color 0xa5397648697252981240a5671a98471a6843a5675601385014320,
    color 0x6a837452969284867602a545607384a192817934a913012517360,
    color 0x4376299218a958a35867256740985736a3a761845614021041320,
    color 0xa7571637246894932856456980985437a6258a74381a012025710,
    color 0xa814145723639a4865a2618970347856992a63875675012024310],
    branch [
    shareMany (0x5b89a435724234651763a8a48b6063289746a8b94812051061250, (packedPaletteRows 16 0x5c044d402e900f440ba105d042e809330098900c442621070c018483c121e0841014)) [(0x24b1288b9a4a7893047691689a17539186a37465561302407b320, (packedPaletteRows 11 0x16080b01094206a040cc02a441720288483c110e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a75b324b813874074856b57698367599835a625614012012340, (packedPaletteRows 9 0x178089c014d00aa441320278811c30120901014)) [(0x3864b8a791b27a96012798b592a7968ba186ba745642051014320, (packedPaletteRows 9 0x7820bc041e00a2901140849802442260841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2369785466749478b38ba236798504195b72b8123014012630, color 0x760878b798231a21394b364859437629746b534401502526710, exclude, color 0x8675774a268593ba624a4b354538a1ba2483507101202341860, exclude, exclude, exclude, exclude],
    shareMany (0x754635a89a7164798962533460897645a2b76854b413012018730, (packedPaletteRows 7 0x16008a80530c038241410860481014)) [(0x36848a1792579451b59362ab8085934a72a395b85614012023410, (packedPaletteRows 17 0xf820bc0816009aa00d4406a105d041a808d40279103c481220530c0b8484c122e0601014)), (0x57b138643592867907248545684a657399b85726a613012024310, (packedPaletteRows 11 0x160827004f4809a015cc02e4413202189044110e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14a2787b3a68917ab9846a9140483ab67983467a5623012042310, (packedPaletteRows 8 0x6a044c80ae220510298215c0c020297012)) [(0x86a918782753196bb748175460b4a9376493768a5623012024310, (packedPaletteRows 14 0x2301118044c01352026601522049011c48262213108b8481410820297012)), (0x2971766b04a378bab076485b7a0635b94843a9655613591041320, (packedPaletteRows 11 0x16080b01158049a404d022a808f20218814410aa0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x50a1767a4568423648976439a278349a0936b425b812015953210 (packedPaletteRows 8 0x9c0115012a6011220a9010c421e1807090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x56783874353760751949345729b4385a85a9bab124021021870, exclude, color 0x06793a72863765ba18464a48b0975697648b2891215025217a0, color 0x7483a92173295974aa286505a976383a9548156618021014320, color 0x0a65949737a7b4061297b687643059913475a56125321014320, color 0x5947a83664b7149533b98427864590a9b6178b4123021021630, color 0x186213ba69a0a4978a762494a3b8764b3a87156723021041320, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3708a641a4667345596278268459520a714497830812103532160,
    color 0x813928a77a69612745986157404938576328769a5645012042310,
    color 0x42189337867a85a9675185496035269487896a525612047042310,
    color 0x3998a6a4279612850632877a895476158a9473655812013073420,
    color 0x94a1366a8532813937925a4365767914875298a65201042746130,
    color 0x628347a649575a695972844560756931a21398769a13012012340,
    color 0x378913a9738194a68a656157404a536874a672595625012042310,
    color 0x4798942664737552a786395a87683a940a1286390815012312450,
    color 0x78a8341a9351870a518943657967253a461439a75922061064280,
    color 0x4372a63565128968054789417078452699a64783a612013934210,
    color 0x9a73a23894769a247685615740349658a82365795615012042310,
    color 0x52a2184a8496789305697a9874a369a8741375647413025065320,
    color 0x75a107346879624a28395789a35986351421569a5301402621470,
    color 0x37962489584746a806a3754564507a2182318974a812013513260,
    color 0x49712695a7634157657961a840583a964873495a5623012042310,
    color 0x038925342977364a5862598a67613589065a9437a812014614320,
    color 0x4918a37a813796084265615743985764a846a3575625012042310],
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
    color 0x36798a8a355a11859306927449258740129a8465a521036462130,
    color 0xa99243472657335885079a62a98043a8176375647611025814320,
    color 0x78527442458689a19608a5524a909a6514737564a311028697120,
    color 0x8659a286423165a35a3872794a804751689376549321013047620,
    color 0x42368456788a998263159a27a74939745a8375647a01201514620,
    color 0x4260a35931a84936848597a182567098352375647012104562310,
    color 0x51386974266594978287352a351968354a135476a701027413920,
    color 0x0237066a41489984589a7385a23963857a237564a412104532610,
    color 0xa204985364a64a37965072792641743968a365748501215719320,
    color 0x72506887a926371986374a49a585402a689364759a12103435210,
    color 0x938a6a722a8a724341925882694048735967689a5613071041320,
    color 0x75a60113694588642329874aa7293a87153374659401206357120,
    color 0x695421874aa3918a397908368760693187a365745a21024764120,
    color 0x678815329a9374a2978a562576407536a84a39875614021041320,
    color 0x7955176a5823942689634a469850489765236475a31201a028710,
    color 0x8975125aa93296876a087373a98067382a4364754812015365210,
    color 0x289664785839a624780325a6574174a9086375644501213a17920],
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
    color 0x025847793a98162781a890433765a4680574a9725611362024130,
    color 0x893768574923898a02736436547a93458642a5194511052026170,
    color 0x2488a049985573a60a257935647798a146914728a610162724150,
    color 0x4174326a8976954301784a95864a756827a285365623051012340,
    color 0x7952a3639443a817a6520789a854909583a465733916017815620,
    color 0x254689472385938675067284546a7641991463757913012012380,
    color 0x182475736a31298a367a416592a039658a9348765624091014320,
    share 0x56334941528ab4752697839a386b19460ab642957912015062480 (packedPaletteRows 0 0x0),
    color 0x1633a272396891a50794a345893a8592698576a15624051014230,
    color 0x79336847a762846505813a563496a587481a57464912021021730,
    color 0x8938a287739395a201a65425674653a894a963585614021041320,
    color 0x2940388375591456a7684129a9854794a15574633a10206168720,
    color 0x489087573a7949a243a47196546391a7568a35122016202165340,
    color 0x64739a56291838a4375471257840647587418596a893021016320,
    color 0x787029258141a4655a68936894791367432a4697a910302372180,
    color 0x83a73445956a9786570134639a708745924195a64512021621830,
    color 0x1465675a7a22197305483694375a9415789742615632096014230],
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
    color 0x5069847439278126838a2765456a846539079a546931012524310,
    color 0x50a879623524962a7856a945619837a4093a8472a731012618350,
    color 0x3048469a75895271269a43594678039454869537a011202376810,
    color 0x5348a293204174a978a562465607458399628a748901312576310,
    color 0x09486a45a8587a89547650913562a4960789674a6712121023450,
    color 0x2846a9a367375168375a4829456738456953a2877801012542310,
    color 0x56a138374982a28a7924864560486573aa9647359671012024310,
    color 0x94765a5143782a643572a8813086374292438956a312015089410,
    color 0x369138946a526a790724854565846793a82547a6a571012024310,
    color 0x5764a94884a9a7366981353562803594aa1948370312021521460,
    color 0x3657a1929372649808a26745674038a5989736515712041841320,
    color 0x09a213534643968974897615356746a853084973a612021571420,
    color 0x398207a2731a48561459416745686573a76249586401302582310,
    color 0x2973588a424767564a8632a7514a9708568354975601213013420,
    color 0x89773264a5273948064523a49451976a85368a493812013015720,
    color 0x8672a954a677398446189535405478963947518a5812021061720,
    color 0x13856a4749287542a827599a70479351675a94835623018013420],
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
    color 0xa3407593578642746368a17519a40a61789894275612132029430,
    color 0x58327098476929254a6334567073418697614932a210152634150,
    color 0x856630979264798275463564704195a382385749a210132485160,
    color 0x964223a74718a4151a967198a05368974a7569325638052042310,
    color 0x845a8994723487138207352756a59a16748374566a12013059420,
    color 0x2194536397968742890856a78218745198a456735631026013420,
    color 0x7092439a6883463948467a456a587391031769285612012a17340,
    color 0x48378291566475743546a7615067a283928956a75912014032810,
    color 0x3942858a43761a73a9684267508369a54759a4315617021014320,
    color 0x58374645a379154349686a958068a347529678533812012026710,
    color 0x8943732817532968a597275460947635845379865661021014320,
    color 0x76aa64498223734a988937561280897641a473569312013016420,
    color 0x8792369243397457186053a769557816918245675601482012430,
    color 0x863719597a238364859647546079834a54a67358a812012029310,
    color 0x59406a2917896465328776a146a79503445287a6a710312342510,
    color 0x784689459362596a05735a638a9173584375a1484312012027960,
    color 0x94a97824a798746503626a3823457a698198a6475621051013420],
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
    color 0x409a93153a9583755872466721472a89340384798a21015472310,
    color 0x367156a539476482037558a920a278569764589a9421013823610,
    color 0x498189a3659375570246827a4092367487563489a621015472310,
    color 0x24a275685a3376630795967581039a7488754392a801412912460,
    color 0x74957321866a33768631a49348704627859a8947a812021041530,
    color 0x285573673495a364794285a4893a89673182764a4301012912650,
    color 0x46370851698a4376269a359460a318947978a321a012502521860,
    color 0x27498313a58343646527579a608716953a5682796a41012072840,
    color 0x8042a84a2393755293769734a19568340638a954a571012612870,
    color 0x74568346869374095186a64979872345a21985375a12021071360,
    color 0xa2088395657367978624526384872695016279a57501431412a30,
    color 0x046248546193a376a31784879a460a172597a9857812503531640,
    color 0x94670987426a3375192864a2638829763237861a5801401312740,
    color 0x846a0274285963741846956949035a86765738120921301512340,
    color 0x8431099825637365924756478796830452758396a501412762310,
    color 0x9630893a8563764671857562950a397422718a39a812401471360,
    color 0x710248695933768659a425a789a382057a9453726701414852310],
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
    color 0x64415637536a5637978a5272948087342963a9748921015024310,
    color 0x76443537586a460397488579aa6285971295617a9811023023640,
    color 0x6394255469564a82014774598078652391396875a821031731640,
    color 0x72863745684759658a4396a58029753615a36479a311024021780,
    color 0x76a9a537856a568329085758769018743964327a4612012912350,
    color 0x40686935146725415387499574a8573606798351a921021328640,
    color 0x79aa703660746a8320854758301465893836425a5812412312670,
    color 0x374829a89a727463976a427560a963854683a1455615021041320,
    color 0x4a368537846743267a495864a019753687a362959512012012340,
    color 0x453a68367168a502495389a136803459a9a374687521012924610,
    color 0x387aa29387829329a5744267504763a586a958715615061041320,
    color 0x0582973693745a388a5647798466413589069542a612012412370,
    color 0x6a34083628752349952a4684915a3548117495387a01602521360,
    color 0x70698a37a365a6344392584386815479025a86478412012512630,
    color 0x9581393640762438845aa46532a5048937924a518501621a21960,
    color 0x09347536637678295a438a435781654905794286a412012812730,
    color 0x5163374368945a74a856a897207894532632a4899621016027310],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x02349a53857a867a963417625671455960471a54798861232014930 (packedPaletteRows 2 0x30205420),
    share 0xa48993a23160292747068a534567679085a356a8239851142076140 (packedPaletteRows 2 0x2b0109480),
    share 0x0576a39a84292893772684a3546783106a5969a4283941152056170 (packedPaletteRows 2 0x3020b402),
    share 0x741852a3968595a41029a6819764a467893583259a4563012042310 (packedPaletteRows 4 0x7c403e081f020f802),
    share 0x964532a78425a924586023867a7952618754a9374658a1013013420 (packedPaletteRows 2 0x274013820),
    share 0x195238a63590128a3479640a1a479806475847a8295782531016230 (packedPaletteRows 1 0x3802),
    share 0x2398a2476434a9895736587a4456017683a93a65972571012012340 (packedPaletteRows 1 0x5880),
    share 0x3449728a18569782569a5672576407639a4898a7154561021041320 (packedPaletteRows 4 0x3d001e200f0407802),
    share 0x6285276975356437434a926793a80143a958a8945374a1012012560 (packedPaletteRows 2 0x1b100d808),
    share 0x08a742964a573256a759081297568a3690749143756561321014320 (packedPaletteRows 0 0x0),
    share 0x580437a364572a451723946876499108567a6927538a61012928540 (packedPaletteRows 0 0x0),
    share 0x1379a976839a4a73808491562574a4853697851437a562021041320 (packedPaletteRows 0 0x0),
    share 0x2873a68825191a5794209476a45a383a71456836475641029093120 (packedPaletteRows 0 0x0),
    share 0xa478426879a186325989170462519a673918693157a560324014320 (packedPaletteRows 0 0x0),
    share 0x3675298a87345954a67872a694560916538462843a59a1012012370 (packedPaletteRows 0 0x0),
    share 0x43a4628371597682a399584256740983a576785913a561021041320 (packedPaletteRows 0 0x0),
    share 0x2456473389a7a43758502766a5930316584a9264853a91012812470 (packedPaletteRows 0 0x0),
    share 0x24a5958365673a894071a564897a8206437976a3148691021721350 (packedPaletteRows 0 0x0),
    share 0x4115889a7796278a3a829469a762026a389764327a5563014024310 (packedPaletteRows 0 0x0),
    share 0x49128925a673a846907a6152567474956a388a17394563021041320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 0 4 [524, 592, 2368]) :=
  from_hybrid_multiple_tree 0 4 [524, 592, 2368] tree2368 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1092, 2308, 2368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1092])).mp certify1092 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 2308])).mp certify2308 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 2368])).mp certify2368 ht
