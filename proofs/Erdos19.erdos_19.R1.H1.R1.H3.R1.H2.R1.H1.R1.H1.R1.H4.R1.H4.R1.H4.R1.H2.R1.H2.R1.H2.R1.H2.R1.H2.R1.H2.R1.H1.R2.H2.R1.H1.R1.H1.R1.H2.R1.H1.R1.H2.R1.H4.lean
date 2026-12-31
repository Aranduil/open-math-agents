import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x07426397a1358754698251687a45869639082a55ba21341021340, (packedPaletteRows 24 0xc2055201e840f4087a0254a00e240d02446405b102d8416c08b6024ac02d5016940b4905a422d20968c0b4423a121d0886824)) [(0x03ab278984566913a1745a9620936482b70956454612431012530, (packedPaletteRows 19 0x1d201e601128078a03c441e211109088425405159014c20a604530121600a92084825a21150896824)), (0x915563a72734409b5b8a6075866489a8340629a7a212321017350, (packedPaletteRows 23 0x4e802710178201a200d081a810914038904441120a11044b8125b2015840ac08b60252c02d5016940849022421d1086824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb23964076a7b78a33598059464655143907aa79121512024360, exclude, exclude, exclude, color 0x0724731a43984089a4b98a79a87b26198a70565136263023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8265207168407a45a9b8b797a49b539a28744943153210315b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x128370546a3b9b43584a77b61ab36a7a5b4264255601621021430, (packedPaletteRows 21 0x138409a203d040a810114088904c301e121305098244c1122048f01286404310258410c0855803aa015240a908)) [(0x12b7a86994313740aa9740a75bb365959a71b4566821234025130, (packedPaletteRows 18 0x704054202a042d012260071408890444422211110498482404ad900cb0004a032480d210e848))] [exclude, color 0x927b668a3a5093a287759b48364514568945654101237026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x3895b0248b96403aa657928151a3987518456b1201236a69430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x395708a14b429a8a631a5b3293b8a8456b42656601521021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x238b0944941978986b3b52a5a81b748b53a6965102312032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a456907b5340768a854481a29139646857307a53912132012740, (packedPaletteRows 25 0x17880ba4055082a811540499805ca0262413104b8605c241a108d01476205b042d8116b0065405a502d2206908546042242d0a16848)) [(0x23856037957484a5ba59401b271748979430a6a9b912132012580, (packedPaletteRows 16 0x3a201d0226501512088604414120250c8086085b0219600ca8034a05a440d21168c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x284159a7475a36813a660243778b35756aa9556011284024130, color 0x9812a437357bb308ba8089547456749a5ba6357122413019280, exclude, exclude, exclude, exclude, exclude, color 0x89527087489417565643246506390172896a8a91323150327b0, color 0x0255687731442a5894a48b0a794387059aba739113132027540, exclude, color 0x297540613575a8a890b27a94ab87735b08b858931413202b1a0, exclude, exclude, exclude, exclude, color 0x2756407732404ba695289b7a581984b930ba239113132058470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x142b803779638361a5793a9487278a99a8b126455601264024130, (packedPaletteRows 13 0x3a004a405cc002220f08426105b042d8112a8034905a440d2114890)) [(0x0b217398746a675b938a2a4038a83698ab5294565611254024130, (packedPaletteRows 12 0xbe004d082e821740839800ca00e280f0907842541209810eb00)), (0x16a7834a8759a97b2b3802794393b65b25a784565601254024130, (packedPaletteRows 21 0x3a001c400e0827010d4806a2035081a808730008885c41221815050a8245c05298414c10a6044aa02d2412910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83a4905b6091a2a8649b856136b575a43065a56122319034210, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63941082b470b7a9364a475197a4516970b537a122623031640, exclude, color 0x961a60847a530785303856428945b5614a5497a122123436180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19882407693bb587352927b310a650b7682a97a85631961021430, (packedPaletteRows 15 0x264026810930048a024482a210910468601404919008c20460222a02d2088884)) [(0x0a8573b62394647b76b84279809641930684bb468a12312012370, (packedPaletteRows 21 0xba00aa4055102a8415410aa040d0116600b28038902b2015840ac1056025ac01d500a92054882a4115120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x127a83468b395a696b5947a6a9726019484565a031235027130, color 0x0876154b53974a69a233259a02688a0976a9746131245025130, color 0x9283145747606135b180569ba9a390526762476173524024310, exclude, exclude, exclude, color 0x7135607352409a78a6587659a6a453869062949218312012370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267ba0b814869365a8293b4a795388195b7624565601254024130, (packedPaletteRows 17 0x5808aa10350206501512078840441061807090a812440511900ec20a5801aa02d2406908)) [(0x29a8148b13ba3659a5297438b95a80b865a126455601264024130, (packedPaletteRows 21 0x58083a203d0426808f11008820c301e1207048780a3c048d900ec2076043b011d6006a8074903a421d208e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x57641293436640292870248379850568478b9a8131752051630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x142a74876355a386a5b9829ab8809512b69a465031624024130, exclude, color 0xa3614534a15387b254789b2976270619a569a95001234824130, exclude, exclude, exclude, exclude, exclude, color 0x2487014a67a64983a3682568714379856aa9765102312032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b007435a6b3a2689458128057683a58470a62b97611432a21430, (packedPaletteRows 16 0x9c102e00ae8813420ba085d022e809312038605424260492c4096044ac0252812908)) [(0x0439659a7a424639ba26128057359b8854096ab96711532021430, (packedPaletteRows 10 0x1e900942079402c48222091024a8094304216010920)), (0x9187b4a9a766093b37a12340978536a067845546b612182082130, (packedPaletteRows 13 0x138202c084e02270049300a9402450122105090560452c029220a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a58263976b56034b6754b9139a43b9a5074389211217057260, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9746b30239309451689206185617057648ba7a7512832182930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8177443a3499056265890687b29742b30a845564a912321051370, (packedPaletteRows 17 0x11a008c044600ae810f280b8844c142e0913044681253101d8414c08b60252c00d2416904)) [(0x5a27930824a4b89783b70765b492a173a90486a49811325051320, (packedPaletteRows 14 0x17800b8205c0155082a8209140b884143009880cc20660433012d2808908)), (0x08a9874343b352b76b78260aa746813ba6058b275611642021340, (packedPaletteRows 15 0x4e8022900f30099403c4112181701256204b08258112c0444a04a48252112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x36b9a6587657289a983562597a4839a067b2474011321021350, color 0x842674923810869b507859567253904786a9476311321054320, exclude, exclude, exclude, color 0x941356748602913387a6587ab1967058698a4b5213524024310, exclude, exclude, exclude, color 0x95138474860935816075b7691832605798ab467213524024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x02473a89498b7512a6395078678498a6130929565613245023140 (packedPaletteRows 20 0xba200d080a810f300a8a054442a211705068245c11220496c20b6085b022d8096b0084905a441d2116904) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x468b6098b7058a7261372962a3745927b05ba72311251053860, exclude, exclude, color 0x6927a0637b0689b154327b78248439652053928411281053670, exclude, color 0xa5801494036b3683b906a461a96207589489595212413b32810, exclude, color 0x041348a6897a68265295038a7239a7501695a56311248023140, exclude, color 0x071863b4a6a28b48a5180291578250746a7a656314523023410, exclude, exclude, color 0x0498567635089326374584798b12894750759ab211213034260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78b4526326708154ba58643a59539b71a864b917a904312012850, (packedPaletteRows 9 0xfc007c1036040a220708408283404899016c40)) [(0x28b6759935b7a43138a2043879a17b8192b75456b901214045230, (packedPaletteRows 15 0x17001b40114808a022cc01a500f1405884041419900cc4066105b04198106a80)), (0x257b896a325764318a6204387931a781b6a754566b01214045230, (packedPaletteRows 13 0x114205a044cc02a501312098845424020a1102496404b08258106a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24654739540b68a8ab53984712b958b21a96ba8103123013540, exclude, color 0x0756371384147924b746a504a56bb36a7969bab251312025340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3184008726a869716ba4243590b7a9a068b37a785912312b32610, (packedPaletteRows 11 0x24a02620910489812540495900ac405610230415808aa80)) [(0x319a70842a5948578654283790b4a507681347566a12312032590, (packedPaletteRows 12 0x1a405d022a600928098a04c122d9016c4066105b042d8096a80)), (0x5ba4908127b8715a7354283690a9b308759a46479b12312032510, (packedPaletteRows 14 0x17400b802ba105d042e80892808860441219900cc406610530419808ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6ba547251643068a75426a7875304579187851b012132832460, color 0x091287a3714a802547425896a33756918089a56123534047120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x471608594b27328b475a610b54301589748ab93613532021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a568779640b96243b5b3146274a3452a79698aa5013210319b0, (packedPaletteRows 14 0x1f100942089802ca0222811120888444411e1201044a6103b02118092a80)) [(0x16394a6389a0749bb9252a1876b83820b4a694565a01231821430, (packedPaletteRows 9 0x178206a4035101e8115120788444091d8816c08))] [exclude, exclude, exclude, exclude, exclude, color 0x29b716a4048567a483627435716834795a85459102312032810, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x78a99323760238a814b3a846ab796a472b45654102178016230, exclude, color 0x28563773a4a498665b957893a50724938a9144a106231021650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa856408261b3046553437589b7a42126748b07869b12123037150, (packedPaletteRows 15 0x56802b1015840ac0856012b00514208a045c422e090901296402b02258092a80)) [(0x915b60827ba73a69476807528a345308514695baa212132938170, (packedPaletteRows 12 0x9c044e0092840d410098004501a120f04868092320118208a80))] [exclude, exclude, exclude, exclude, color 0x327908ba16978498b75365764212469580659a6013b23523170, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4836082b175682a9a451035749a097423bb9878512371034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23b784b1976865a3890748b39526bb1a589266495601254024130 (packedPaletteRows 16 0xac1016040e900740879800ca02a24030c088245c09020292c80b6102b02298092a80) [exclude, exclude, exclude, color 0x295647b864a57394608347483983a5927615767102321018540, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x394779953606228b6805b496b481208b56a1356142813013240, exclude, color 0x63ba34a5b605271a60846426a8284039578455b172321014360, color 0xb76928428a7a646810a393a29b03947856a8b96103421b13420, color 0x2846753927bb3a8a176498ab270493857b57865104321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a3809b90743869baa8361b738ba9b64a2804255641621021430, (packedPaletteRows 10 0xa811130078844c1126029501256202b0815810ac04)) [(0x1273907ba8b3476948a3b6107a839046b9a784255681621021430, (packedPaletteRows 11 0x15100a810540499804c442a024ac4056103b0415810ac04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2b504694738b68567682068751403175ba3aba7112432032460, color 0x239847a407539ba5079817a91b48a0b293356b9112425058410, exclude, color 0x0a651aa5364b658238067847b1486750a93747b122813032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083b361977a4534769192850925682870495aa575641231021430, (packedPaletteRows 16 0x8a4045081a500f140388434301a120d084782414092d9014c40b6105b040d8116c04)) [(0x192b0a9b870435438a38a7192a35b675942b08525641a51021430, (packedPaletteRows 15 0x3d102684134086a0234411e180709068423c121a088d024680a5b2009840ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4797836a09a34618b0a7b3b2682a50b746a8556124631012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x173908bab842034967a3ba9617932a8876a904255641621021430 (packedPaletteRows 11 0x3d201a84174107a041ca026211705028224409220297012) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x065217a2747a14a2573806589ab4185074589943b42130382a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x259487a463810745a5466a8029b980965738473538126120127a0, (packedPaletteRows 5 0x1542099405c422e0903044)) [(0x059638462381b69a87462970484a37485903aba6a312712072b10, (packedPaletteRows 10 0x16900b4405a102d040e600314038880c301a1089048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4819307785662a53b5480697a1798276410989a55631425021430 (packedPaletteRows 9 0x9880bc105d080a808730038901c421a0917024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, color 0x09b27534b728513a660a94529a5a936074b97a6714321014320, color 0x270678654a912984a0975a18573954802a54685132316a36210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x058b673a2362470b3b136458964a3b5897a204a97812571019260 (packedPaletteRows 13 0x13808aa402d022e8091300894034501a241509018281c092e0283012) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x0a827535292865691604a648954653b0788a5b9134321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x41ab0967235584935b2864976547b36b58170815b702312812340 (packedPaletteRows 10 0x1340098207a404d0806810130079401c411a0913024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23a9745589041a68a9039847175a8ba8092354568b12314035210 (packedPaletteRows 13 0x5a002c1035080e8117404798034481e209708498245c111a0497014) [reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x594604795a820817386a673849a37648a19267057212325035140,
    color 0x39568792163437259426128a90784595376846a3a501871041620,
    color 0x0950289372a7356985a4427a80654a61048356a99413162812370,
    color 0x5427408869a03a653a69273992837a97548207866511451021430,
    color 0x8638a0463a505487565437192975a7a9382409284711621023650,
    color 0x4237a08739a6958a539837402975305a687126455611264024130,
    color 0x7398a455769403829707286a35897206348a94655a11231021470,
    color 0x135673a8482415792424756995a87675310a848aa106312026390,
    color 0x7980aa1433a645948317396053267065792a84826521951021430,
    color 0x3752a4365295411487813697967036843a052a547a01801286592]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 1282] tree1282 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x49256207357417b5a6318b4680795b208265aa648a133210143b0, (packedPaletteRows 14 0x1301098049a404d102684134109a011440ae1216c4065404a4225090e844)) [(0x048572b632741628563597608985974946085ab4b913321017320, (packedPaletteRows 23 0xd10128409410aa012cc00a211510298423c05299014c40a6105302296014a80a4a052481521148c0a4423212290888824)), (0x015574368264943ab768bba0563ab5868a049a482912231015430, (packedPaletteRows 15 0xd1006841128098a03c4826181109098243c092e0296c0875803aa02d24168c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x748896375693019215a4065479b5864a6823aa2312521018390, exclude, color 0x392b770448324195165ab3659a232a7845a4565016691012430, exclude, exclude, exclude, exclude, exclude, color 0x2a5543616979037a697a82b37b967a35b686bb8012231051a90, exclude, exclude, exclude, exclude, exclude, color 0x59b0239962508743a1574657946537469173a6a120182412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x914710342a93853963ba8a86b44257165b1b86515602a59012340, (packedPaletteRows 21 0xfa009c104e00ae804528008a054442e20510c02848441222088702446403b1011840ec02b4903a420d204e8c0)) [(0x652450461367b875489473a95621ba998a5a793b7a01123023460, (packedPaletteRows 24 0xbc2036081b01114203a082d0216804114088905c3006121308428245c110d9004c40b6041300ad6016a8084a05a48112050848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x492ab2083a89175b53644a57819a128789a6b65063315012340, exclude, exclude, exclude, exclude, color 0x25849679461034858a74a2079b9778623715865113265021340, exclude, exclude, exclude, exclude, color 0x0845a712649a0316b9a7b966397b9a78b768458221134042130, exclude, exclude, exclude, exclude, color 0x2a497089436798a164096a4384a687096573156132271013240, color 0x722801937690849543a94538a65246585436836107163527190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07856357273462508b9693186a1a6974590894b7a412123013560, (packedPaletteRows 16 0x7a101c40a61209044480a5b202d8816c1086045aa029210a902b4605a242d0a04848)) [(0x03aab48392461497b265b9507663b9a7a038516a5612245013240, (packedPaletteRows 19 0x1d200e805530099405c4412211308418280c122e029101276043b00a1600e940848842421d1208848)), (0x6137b37994860248a4568a703b289a6b796a56b95912123013480, (packedPaletteRows 16 0xc200d0406811540248901c40ae1081044a6081b0091500e94004883a421520448c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x03671438476b45ba765203827896857ba8b679a121243023140, exclude, exclude, exclude, exclude, color 0x317548629b75966a74089379265b784b8b436a6012123043190, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1884209932b7b8ba5391a40a678906a77ab6865423261013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x349950248b2a756914b9b81734a76582675617895603261013240, (packedPaletteRows 23 0x1e800f01078024a402502225001110a8843c30221097050a82414092e0297012a6104304258114c0255401248292214902)) [(0x362750ba48ab84751ab2b79431a485b26759178a5603261013240, (packedPaletteRows 24 0x3d001e020f004d4401a1035021a804928008884c408a1091050a8245c052e0244c8096080b00a56010a8094904a422d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x453b538968a0429a9b106578a2b523486b9a492110326146350, exclude, exclude, exclude, exclude, color 0x6237953a764079145904a358197448673a8415812062a123690, color 0x937545642178628b9a3605771589687bb69788b102213035240, exclude, color 0x1398a724a5a982b8507539494b81837aa31b865402215013240, exclude, exclude, color 0x218908a439b7ab894b7a469a7891178b6b73856302213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04657286325493467a8b632078895148029b519aa917213015460, (packedPaletteRows 16 0xbc01250812804510898605c04ad900cc20b60842c02d501492034884240ad1216884)) [(0x2745680765b436499a5307253bb89487029139b8a911213027450, (packedPaletteRows 16 0x3a203d021e805130088a044481a120d08448125b20118406c02658052482d2050884)), (0x729988043a5b07545286b5479646b162840a31986413215013270, (packedPaletteRows 20 0x7d003e201f0417810ba0855008e5011108a8811c242e0a17014a8095320258416c028540124829120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21368049a7b0574768b7486498b9684084695ab312213013270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a50359377b85a27409514a28b476382b13a89b140231421750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47897b58625414692b6a3a478ab95013785a91765602216013240, (packedPaletteRows 19 0x260813010f4203a083d022e601714038885c4086090701286401b020d8046b0054901a420d2046884)) [(0x26317a4998a37b8689533154ba761015a784587956022a4014230, (packedPaletteRows 18 0xb1005820bc044d201a840d4104a015c422a204f0c098424b080d8116b0075405a482d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2437807369b321a5168898a149a978349b7a2651055a2024310, exclude, exclude, exclude, exclude, color 0x072938a4691560a45a3958a16227386039a5665114425023410, exclude, color 0x72808453497b5529103766a194b57682a653849110243623510, exclude, exclude, exclude, exclude, exclude, color 0x257a046382526836b48ab6b485a7485691b5756103321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4273869795a803a6a568b341791a8375276729480610524124530, (packedPaletteRows 26 0x2f0215420ba0815021a6007280b88834421a20510c0b8485c14060911044a8125c052e0256c40b61053022d8052b00b4a02a48252116902)) [(0xab960345437138959526284a6082a1b56b97b5810610234124530, (packedPaletteRows 21 0x15a00ac2056081f0057480ba083d008e210f102280a3c049d880ec2076083b0225804e94074903a441d2108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x76230869a7018424545398a2a9365761897a6a6130524153720, color 0x5728a34436089b461295871389b7947b1745606610235125430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x433018684793a751a97a430ba857589ba2b7806210124524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b9a14549b3740a652b26a9b9578825b70a316b5613241021340, (packedPaletteRows 15 0x46011e900f4107a014cc00e181108468124405218410c0285804248112110902)) [(0x716359ba4a950238ba8505678291a23791869384a810126726350, (packedPaletteRows 21 0xf9007c103e021f0049480ba101ca02624131104860242116091702446202308118108b0044a02248112116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x53268349a7809267945067527894a437b8a744b110321581320, color 0x518b7947b980234467b0586a472369173295494610125625380, exclude, exclude, color 0x670497a9b639758ab05681a2948ba04735684b4211125856320, exclude, exclude, exclude, color 0x29903484677821aa3890765a5667395856a748b110324524310, exclude, exclude, color 0x824579694303a379a08576a142237916a6384b4510128728350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a48348bb6979a62753920a597b362a30981539b5611245023140, (packedPaletteRows 17 0x15420aa045500a25009140689024422e108f0507822340911810ac02b58042481d2110902)) [(0x61945b3824607552a97430869a61430a845875a9ab12217073210, (packedPaletteRows 19 0x36401b040d8046c014500926017140b8905c442e211710238424c12218410c08358022440d2106902)), (0x4831507ba4665992b830265b2675458b069b96377a11243023140, (packedPaletteRows 16 0x4c805e00a290114409a104504228111402a9401c242a108b024b6104b009d600e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x319647aa87065687953478951425684974968b0210213423610, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94aa8863465639582b5a102497723bab5a1685b60610234124530, (packedPaletteRows 18 0x2740138207c044e011e810940288903c4206121708468245c110a049701476403b0829820ea80)) [(0x83460b719635ab389ba8731650a295645a9682890610421521430, (packedPaletteRows 22 0x23400f8108c041d081e82074082a015cc0262417110a8843c2412108f05048123c051e0248c8076202308098112a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2195478346861368a6a24799758a70a498475a5013312027360, color 0x9245687bb05365ba20394171637aa2819b4658a310264154230, exclude, exclude, exclude, exclude, exclude, color 0x5910963a57371281482a5404628aa4897678907610235425130, color 0x6a048337928b52b6439254058b9ab561a843ba0110612523690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8271467459330487a28479a015b690a8692931585613265021340, (packedPaletteRows 14 0x234005408a8903440921217048780a3c04959016c4076105b041d8056a80)) [(0x71984674563305872b74b240a99a40ab697a3b515613265021340, (packedPaletteRows 13 0x11a007c010d200a8411280b8883440ae0a0502486404308098210c02)), (0x7129467b573305842ba44ab019a9709a672836575613265021340, (packedPaletteRows 13 0x118024a080d00a66013280b8605c212a091101286404308218210a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x432b56834175669151074ba76b9a723528ba656018324024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04159663a7604a2b35b8a174653ab9707814287215342021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71445362a37025765974864b91854a698b163b85b802123013740, (packedPaletteRows 14 0x1f008f8021a104d0226211109098240411160495014a6404b082d804aa80)) [(0x36a56271274085b9813949b37428ab987469b867a701123036120, (packedPaletteRows 18 0x1740078026a4025041a810b30059401450120a01044b8122404a9900ac40a610230229804ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0493b751848350a67932672b84a891302765b65142985032140, exclude, exclude, exclude, color 0x958347628aa80632a73347957a810195b84567b102214914230, exclude, exclude, exclude, color 0x146547297429873b856149852a0b576887953a6301123035720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b4a24915a3985742639206a879a26a90b87385b5613145023140, (packedPaletteRows 12 0xbe000d202e88174087a01244206108d04428123c04918116a80)) [(0x59279a83675208694508431a8a69114856763a59b710423143520, (packedPaletteRows 13 0x74809a103cc00a28050c028243404899016c40b60813020d804ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x873ab85b6043a4504261736a7852716817829ab210534142530, exclude, exclude, exclude, color 0x09966a13a7824764575805a28178596a24739a5310523823610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x894451631672186a87092456a65897345985279ab70a312024360, (packedPaletteRows 14 0x2340118023a400c42062055048782204052d9016c20b6082302118056a80)) [(0x27856678a24169a59234a9624138a0354789b5a7b901312038560, (packedPaletteRows 15 0x3f000b004f4807a20250216601128068902442061815024080a2304218054a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x753948234bb9792350873a45ab73a185794658b10221401a230, exclude, color 0x189b7843573625796496882b5906b785a914765203514014320, color 0x5a8769293574a45417369a69820375683257a98102624043510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb69510674451783a5808345a9685283601724a96a712324036150, (packedPaletteRows 14 0x2f8017900bc205e082f0217808bc0216009e900310298244b10258412c10)) [(0x478a97535b0284869409136565419127354236a85a10728321790, (packedPaletteRows 15 0x5e101300574407a104cc02e280d108b8605c141a0917044b6105b042d8116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27369a14505b87b856106784498568b637a371b55642231031240, (packedPaletteRows 15 0x16200b04154807a0454a002281312018884c40aa1801044a62053080d8114c02)) [(0x014a48a9338576798695b07a21684672018b37565623145012340, (packedPaletteRows 11 0x5e0086820540889404c442e2053050980a4c04919016c10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8b9375980347aa9254082192a38b5628ba465b2110234a41730, exclude, exclude, color 0x0854a7b661a25468a654b36598728453b59819b130721413760, color 0x29689385057a749053b4a487a971a8593a57856142213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a48791b4876839582425917093765625498456b910231621430, (packedPaletteRows 10 0x340074805a1054c02a5011108888134211e088d024)) [(0x5b9a13b82a130784a7890824597932a2491b74566b10235475130, (packedPaletteRows 9 0x17480ba205d042e811128018901c30221085024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27b59365a9810547863b04b72845638491669281a710392412350, (packedPaletteRows 8 0xbd0016401e840d402b9404c42161207084)) [(0x9ab72388ab91057478640439584565279a6359676b10213413280, (packedPaletteRows 10 0x270411480aa203d082a8215402b980144806088b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x382a027486990b47157679bab49a8a72190692585613346012340 (packedPaletteRows 9 0x78803c105e02129011420b88454212a048d012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87356224560a71a67903531782098641a784665423185013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xb906647832558726451053797589a27b46839b84a210123413650 (packedPaletteRows 10 0x2f4017900bc205e042f01134803a0144a01a2043014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, color 0x95b378b6392454583a64774896157860685b920012123613540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0156897756490a3794284537625a44a9180b1a36a432213015970 (packedPaletteRows 11 0x5e009e9003408ba0144c022280d108888114241a0917012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7506b5437106346a4828a759892174b6823a39649410215325610 (packedPaletteRows 12 0x7c1016041f008f8028a042d00ae6017140b8905c442e2115102) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7508367438559a17a4956728902a39892a4816458010236126430,
    color 0x815643a279818a047249a476399a586a768396756502213013240,
    color 0x743083645896a391962a28517065457a819a29760910542127340,
    color 0x1a85639743a416899847742a298a7376058a29515602361012340,
    color 0x74502379a360269154368a758726a45876168a19a910423153420,
    color 0x255634797a49818a7672403aa16944957281385968012130235a0,
    color 0x83543684707645a95140273962798256178789519a10263123540,
    color 0x9645632a78174567287382462947a1469a05a139a805213013570,
    color 0x69408925a74a3681790a158917468a83067253765632145012340,
    color 0xa840737690395a1a48641987758a4915670895625623152012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 1284] tree1284 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb54979a4b29045132838706187a5b053278a9685a021341637240, (packedPaletteRows 6 0x2f0417810bc020d081e6008c08)) [(0x02b1486813a90b78525749a265378b37591a09a8a921534034120, (packedPaletteRows 13 0xd8082a045c4116121108468245c092e028cc40661023042d810cc04)), (0x478a02b85b5167639559476037b98206819739a81621314034250, (packedPaletteRows 10 0x2f08074087a0154c02e1817050282214090d8416c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7a45086b2b65ab354093674a273517209a89140112324731560, color 0x4a694817b029a231683618b9a4390286a76857a021341b38240, color 0x62300847594688b709562b75433417906898b8a152132637150, color 0x523146a6ba79612475892ba9733975b1a06ba78021534034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b383a4578392769754a89530726b520186b6b75641429021430, (packedPaletteRows 13 0x17a00ac084540068203408b9404448222115090a8281c122a028d012)) [(0x0893a6b45367829b629329701337186158076b585641452021430, (packedPaletteRows 12 0xaa8045082e805530099403c502a2415110a88454411e1805012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4788495396507126509a74667ba9261875978b6301234524130, color 0x93664837528048173043759786932167584a6a7105124526130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0858346435aa71b9647926b0789a41532b08aba47921317082360, (packedPaletteRows 9 0x158406a10450096600928038901424061085012)) [(0x0b586a44316260858453156973a593790846a9487921721321450, (packedPaletteRows 12 0xd0006042ea017480ba2045082e8217404ba0134422a0905044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0258a783546548aa47336801774273205ab6449112326061580, exclude, color 0x092865832415347648a745aa784678a0527a859312619012630, exclude, color 0x079865839273564582543a0b98a620713818939412614012650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb81aa4553ab309b7741907849538a287091a54566921234028130, (packedPaletteRows 9 0xf820bc045e0122804328038a05444161805024)) [(0x07a494bb518482a337951890628792950478a8b75631521021430, (packedPaletteRows 12 0xad005e201e900d408998054a00e240d108b8605c242e108d048)), (0x5306648876bab193798b275498b3612904768456b401235725130, (packedPaletteRows 9 0x15840aa205450221803084a82854122a0883024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6307b6248b134078a725419ab6388a6512456b27012341a6730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074893ab36556a04ab87462364b581584a9303952912192087160, (packedPaletteRows 14 0x2f100f5007a402d101e810f4047a015ca0262103104b8605c24061091012)) [(0x03b8547639126108a685697494783175349807824921532027160, (packedPaletteRows 7 0x5e800e805730069402c48162103024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0578a6938215207b7796aa4756263958a086169312951013270, exclude, color 0x02986343a675954a690526439b7548109337bb911247207a160, exclude, exclude, exclude, exclude, exclude, color 0x8b0306541309a566957839ab8416849ba0456ab231245928130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b47a36571208a289492836376459856417084a5631952024130, (packedPaletteRows 10 0x2f40158201a104d011e600d28078a03c44261095024)) [(0x04973a66498701891525847ab87951257a8b0ab95631234024130, (packedPaletteRows 10 0x2f010d4802a082500a22407108686034241a1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x47a99883a1937175b30b5482837b5891a7b4956021524024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41807a87b3a31b5182345909b7705948ab9a856321572024130, exclude, exclude, exclude, color 0x0469a347609126594265a79ba3289461705a7b7351235024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423814697a7b04796b609823b53710389b64787b5612912032410, (packedPaletteRows 11 0x26802b0817808aa2054502a180d090a82854122a088d012)) [(0x4a9884ab717609398b2036856571303b7685979b5612412032410, (packedPaletteRows 14 0x130409804aa2055080a8215408aa025500a6601728088845c300a120f012)), (0x42781ba96639083975a05927b587107385ab68a35612512032410, (packedPaletteRows 13 0x9a004c2026082b02178084c0235101e500d140a8484c211a0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x49285741369205a438a96a18737935878a945a495601721021430,
    color 0x68502089716a436839a4436527a411827405979a5021513732860,
    color 0x3724a9686371083994158a15695a7276854a9546a501231026430,
    reject 32,
    color 0x3641736781929325a7902548897464a596187a865601532024130,
    color 0x014a68389256a38739a3701932578792460a89a65641721021430,
    color 0xa235a389a0719612869067587948384701a926545641236024130,
    color 0x0a48580372661074934a247698a69457563a98058912312512340,
    color 0x9457438351aa350712658607496a79806817578a0821234924130,
    color 0x650986a2893730949a73412078456a734518938a5012562412360,
    color 0x0897630549a730918615a87539a4812478690456a521235624130,
    color 0x7205491693a80651463107845a482287049569a5a613723823910,
    color 0x2538097648a7a3a9388a43709375670a618524655611264024130,
    color 0x066553437478a598a63298602a4768920415aa547411213023560,
    color 0x086a374319210a37a5835697a9783152a86902645641524024130,
    color 0x2a7943513563490762478519a697685769a52a875601231021430,
    color 0x30985a4832567509a4872576a849a061874397944912312612350,
    color 0x07758361a69431579854904a36a7960295817546a921234826130,
    color 0x50784902365068792565437284765971a43803a8a912192384160,
    color 0x14984a38937871a3783756496529a7295a61026a5601524024130,
    color 0x94736186580a572539487096378a109278365a535612914034210,
    color 0x320798351a845727866918a0759a310a496529675641238021430,
    color 0x0a70863a4593611265962a803879a20149875a548741236924130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 2306] tree2306 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3328 (α : Type) (reject color : Nat → α)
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
    color 0x79827368a5a639a528045971639a447a120984568910235147230,
    color 0x85736259443506a1741869379a1824789656435a7602123018420,
    reject 47,
    reject 47,
    reject 31,
    reject 31,
    color 0x869545727613a6794893607246805274981943873a10523124560,
    color 0x2a5328790674875408795a7546119a065326a9215643368012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 578, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 578, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 578] [1282, 1284, 2306, 3328])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 1282])).mp certify1282 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 1284])).mp certify1284 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 2306])).mp certify2306 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 578, 3328])).mp certify3328 ht

/-! Split the outside-star certificate at the next block. -/
