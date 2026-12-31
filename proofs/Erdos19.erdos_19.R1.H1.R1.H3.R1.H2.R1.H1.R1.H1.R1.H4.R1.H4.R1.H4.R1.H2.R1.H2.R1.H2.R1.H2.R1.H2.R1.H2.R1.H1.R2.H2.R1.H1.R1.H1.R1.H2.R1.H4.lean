import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1156_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa6293765176084a35359a546845924089672a847b910321721350, (packedPaletteRows 25 0x15880ac0456011a810d4029940049026404f12078842409218816c20b6045ac02d5016a40b4a05a4819211690484605a122d0896824)) [(0x06bb3765176829435358a5462a5b7a8906792a8b4910321721350, (packedPaletteRows 22 0x3400d4086a015ca022481320278903c40a21811050882454112a0288c204604229011240890844825212090888824)), (0x78b36138ba7405a2969ab5462476b054387a35979210221451360, (packedPaletteRows 19 0x47001f200f8208a20350822811140239405440ae1209042961042c0195000a403490423021090a824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x265036817690857378a95468b92aab57b39a2a9310221751380, exclude, exclude, exclude, exclude, exclude, exclude, color 0x093a8b29258ba7a9b375084a794703863789456112145041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19447053a98638594ba3887b3267a247678a96255601521021430, (packedPaletteRows 25 0x3880bc100e00a684134087a0154a01a480920208a05c481a181509068285c09118404c0846015ac02d5016a0254902a422d20468c0)) [(0x3287b6541a507ba93a458574927b5b38741387268901421021350, (packedPaletteRows 19 0x1e801b2007820aa104d021a6001140689034421a20950246620330819810ca8065205a8099180c848)), (0x2b83a09b1587356ab87a5574ab948639b41378269601421021350, (packedPaletteRows 20 0x2e00160213004f440ba011ca012404114068823c121e088d02476104ac0155014a02749022422520468c0))] [color 0x4396a084925b89a4a3657638513616542489a56102a12012430, exclude, exclude, exclude, exclude, exclude, color 0x31776b42890653659857491867a387423871684902412012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x291a4784a303a94b7859896367525a749278a65103821021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32704129ba6ab9765465657196a78580a798a43b8010432132460, (packedPaletteRows 15 0x1f000f0105402b9405450062103102b6204300a15008a40b4a01240a11210848)) [(0x3964225a8a714790674950486754a0657b9a5721ab13263013240, (packedPaletteRows 22 0xf10078021a204d022e805128019205c808a241710258480c122e085701286043300a16010a0284844240a91210850)), (0x394b62787a462a10b465a05458b490958195a68b8513223013640, (packedPaletteRows 24 0xbd001e200f00534201a015cc01e5005108288134301e120d044a80a0c04a1810eb0065404a809d280e90874815a30090904842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0xa74603924572384958a8a97186065723617a986110243517240, exclude, exclude, exclude, color 0x13079a3a68289a65465574095824b8827193a6b031226471350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0938924a67434b09a8171b87b27357ab8404b7895616231012430, (packedPaletteRows 12 0x9a104d020a600d28028811c3015840ab0055402a4815208a890)) [(0x09a782346b53460aa7591287b537884a560472855616231012430, (packedPaletteRows 14 0x2780134409a044d009e500510838605c12220494c0895404a48152112890)), (0x015842b668339745a9b77290b3756970b65425965613412012430, (packedPaletteRows 17 0x15820aa100d02226011240890154481e121502478092b08298114b00a5405242292084890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x41275b0937b734893872a9568b5a98578542b56013412012430, exclude, color 0x4126520a982837473459a3756a8a4562a678556013781012430, exclude, exclude, exclude, color 0x2187a78694349a8a564802693a67459a4269756013712012430, exclude, exclude, color 0x3749721b5a95348192a9669a37108a57a627456015234042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b29825aa944a73834760a79571b6705613967b28b14312012340, (packedPaletteRows 11 0x37001b1001810ba102d0226600105048242ac00d404a902)) [(0x253476489a3396548b6a065775a981348b9857a4a802712012360, (packedPaletteRows 19 0x16200b004b420ba014ca02e404d108b8814c240e085701236100b02058054a8095015a4811210c890)), (0x581431952b93a681b2460657987ab74386798324a402612079310, (packedPaletteRows 17 0xbc005c102e021700474408a1024a012481712018841c301e0482c0835403a80a92114890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4788634127045963567605797168482b59134a9512312082360, exclude, exclude, color 0x5b1464b2a39ab873a60579b764709832a7964a9132612072310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6253914758a048379b86a2b9465b086a583759267a10342125340, (packedPaletteRows 17 0xda006c40150802480312018820c40aa0a1704498124404ad840ec0275804aa02d2410890)) [(0x3265b9a3a9445908649b02767b5106758b5162398714312012340, (packedPaletteRows 18 0xf040f40859403c422620950c0a8485c10ae0250c20860142c02d5010a0284905241212044890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x735b39a6a57629ba61679465507318a2b134524012442015360, color 0x014b2798a745a3b65ab784097aa308752b56a56316216012340, exclude, exclude, color 0x01b3aa7865b83349b45909a779045a824539b56216216042310, color 0x98b51236ba047658359572a4657048b948731a6210342182350, exclude, exclude, color 0x23b58606783b97a941948465a437b038a194550012562412360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2978b46054334a177a85b2a369805764818b42576103112582430, (packedPaletteRows 16 0x2e004d102684154089a015442161217014a6103b02196012a809501324825210c902)) [(0x17ab4490263a3714579339634ab05764882b56949b02112652730, (packedPaletteRows 20 0x1c040e0096840f402b9805ca02a4811202888154302a089104286104302298050b0085404248212112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x438629893515437869526a7469564751672847b001231042530, exclude, color 0x94285a6a7358749467826781039256315926468103124053970, color 0x28a57407b39a539759ab3678056748a8592b761103112b82530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9483a125a48427055b93632756a057648b318495761b321081420, (packedPaletteRows 14 0x2740139009c0406012e4051048b82104051a0250c20760452c0294040940)) [(0x81367342b8429053a678975a69805764879841a22010231561430, (packedPaletteRows 21 0x9440aa105ca01a4055120388424302a0493014b6205b080d8116c02b5805a90254056940b49052422d2096902)), (0x1342790a8405932779646bba276a364b8487b5a35621551031420, (packedPaletteRows 20 0xbc040e008e8407408998044a026211310498814430020a01044781254051a0254c0886014280812090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6290429977ab2756a56ab479ba5097137685440310321561320, exclude, color 0x396254946b4a5a8362387b217518961a5b76960010243132540, exclude, exclude, color 0x8ba44135b03a92795873b2a7987065482854ab7190221581430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x736ba926456804a8471563295b704591853941278010223135460, (packedPaletteRows 18 0x1f800fa007c021d08266017280b9205c80a6240d048a8123308198116c02a5805280a12416908)) [(0x02412785b4937043a63a95659a8a9245087569a25611683032410, (packedPaletteRows 19 0x1502228057280992024481e210f104b84834120e0256c20b6042300ad6016a02b4905a42212096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x237a942468407b38a76536ba89086a91a672890110243136240, exclude, exclude, exclude, color 0x2b5138446a8a43780577a82b3794865647b236b011225035410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b327404579b59a2863a746b9ab56053a826910011241632540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41395a889b285ab7ba470716627537b4058387455612631031420, (packedPaletteRows 12 0x4d0026200302174209980149026404d108a882143029840aa80)) [(0x79369ba347a024352675128645a9b08674556b948a10132521730, (packedPaletteRows 14 0x26840940869405c48122117104a86054142a0895042b6101b02255000a40))] [exclude, exclude, exclude, exclude, color 0x46a728596790293260283b649180b6543745615815113034720, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7621574b603b83675b37a8a4b9096748ab86998210123a31620, exclude, exclude, exclude, exclude, color 0x35865a694a07983429607827a69194067554618213112025430, exclude, exclude, color 0x0a62a934a530b79b41892b395a2769a09246a56413551021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x179523923665a84ba8b6065784619b3989783b144b02117072360, (packedPaletteRows 14 0x2b040f42059802c808e2411108082854092e029301256202302295004a02)) [(0x493271b38665a84bba48065771569a378827a5145b02114072360, (packedPaletteRows 14 0x2780098806a204d0822804528008285c092a0286c2036014aa0154812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x83776a2a41853a95860571495a0648526319495432112062370, exclude, color 0x01488529a1a033b59a7597a8159b40523978465432712042310, exclude, exclude, exclude, color 0x8163b74b83294569a8675a048a27561725a8ba6504321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7256857b25804a3613789617465096158348b295ab10342142370, (packedPaletteRows 9 0xf88039014430261211048a6105300a15000a40)) [(0x725609bb258a47391375591b4650b46873489a12a610342172350, (packedPaletteRows 18 0x23080f802698034a022480720288a04c482620910c088284412020883024a6204300a15000a40))] [color 0x624507ab410865295b84a89b74896a4b3647578123523013620, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2995423ba083496716a5a7185a60754848576a6130231712430, color 0x167885a912094a39786047573a064853a678965421529041320, color 0x477a296841026a3b689a55640539a79653872a2314112078340, color 0x2530a78a57689637556ba465140b87984a6317b012342142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x269a85b73404b72845351a9ba46107568867531bba10223163740, (packedPaletteRows 16 0x7c4016020b00494208a0154c02a5001240a9012c4222205304846203b009d480ca02)) [(0xab2683a93b048521465b692958a1067588594b617610423153420, (packedPaletteRows 15 0x57002b1015810ac025600ae8817420ba044ca002480710276043b009d500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x86237524905a7a949a3763980586475a7649891130112862530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7684629b2334ba53769a458951705864714b5792a103112052630, (packedPaletteRows 13 0xfa007c40350092601309038240c10820290c209604430099500ca02)) [(0x1b9964737b840978192451ab7250586475284a796030231512830, (packedPaletteRows 15 0x5602070057440ba1055022e805124048842c40a21815048a6104b02195004a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3865677845963b45847519215b01486997b262a103223017850, exclude, color 0x6585273826a37464159927840415877a14538ab103623041620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3850b717473462594a84069b254886a075275a36511223031740, (packedPaletteRows 11 0x5620270415810ac041d082e8113120b8244c09220292c08)) [(0x0255a4716487963562494982387647a805b965a7b311332021a40, (packedPaletteRows 12 0xc800604228805402a98044902a241104268125b102d840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5702649815374b2510827389b8570193b847b921433401a520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a6a1474a423b26751986b847905684792b18a45700132921a30, (packedPaletteRows 13 0x7c003c401e0222840d280690154482e211510498813c30198416c02)) [(0x6a3421a72886b49a461753b8972094ab634b69785b00123731420, (packedPaletteRows 11 0x36201b0111440aa045500a2281104418091b0815810ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1b0a39b254a96a14260a472b057648536ab177b673153453120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b5086a2087146574197ab217974958086942b59713223053410, (packedPaletteRows 9 0x78026a104480ae210d02488092b0829810cc02)) [(0x3945067b1a869262b8a740496a370459b28341758b12a32034160, (packedPaletteRows 10 0xf00834409a012cc02e18030447812540495840ac08))] [exclude, exclude, exclude, color 0x21b04a47685a94280a2612799a60b7357814656375835031420, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x76b3b9483540a65710971869507648249587b9a112332052410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a4306a58396a7b7891084796829530a648396575615124041320 (packedPaletteRows 18 0xb8005880bc105d081e8115402394044902e240f10888225c09260283012b62023082d8116c02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xb451a9714583657705987b46650748426a83b9a032312862310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa872495639207a389ba216a4389a607654854b97b510231671230 (packedPaletteRows 9 0x9900ac0245080e810910818481410a6048b012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x68213497609542b87791254798056748a72644a310231581630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x729a425a57806b91587114b3b840675486954a723b10362862910, (packedPaletteRows 6 0x1f0213280b88444302a1211042)) [(0x7b4a2b5147604918527639a284a067548932ba74a510312693710, (packedPaletteRows 8 0xba202d08268051108686034141a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7a4a23b967b089435662413948a0576481492a758b10231612730 (packedPaletteRows 11 0x5d100e810b12028845c30261217050b8245c112e084d012) [exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0438a369575974b97482a074b9a17085626958376a15312012340 (packedPaletteRows 9 0x178202a0154c02a241510428814424160917024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4935238a277620a967858451986755018a6564370a10324164320,
    color 0x7004a239a753186467a828504685a0756352679a8914312512340,
    color 0x7284263a853a50896549596165490a614438917207103a2142350,
    color 0x31a746593604783a1968517a5296075488592a675820231412630,
    color 0xa44092585a7689315428946397a5a106737268510910332162540,
    color 0x438437a9569024786521a5a98435067481a279840260132581630,
    color 0x5674628537901485a943652984a90a871a8367290a10223136740,
    color 0x93894286645a093576065747698705348a2853145a12112072360,
    color 0x652a332a418905739507939631a507648142597aa984112082530,
    color 0x3487658a23a5946a731570495a7720856a1975689604321821340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 1296] treecertify1156_1296 (by decide +kernel)

private def treecertify1156_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x84669b3a7ab3024915707645a2976240ab89b3471b11321028360, (packedPaletteRows 18 0x238011a008c8046201704118084a0434a02e2817110b8842c0915810ab0055402a42152088824)) [(0x796a8837b563024916a0864542a56290a47573481411321027360, (packedPaletteRows 23 0x3e201f01134104a042d00aa6015280590144422220970c0b8485b102d8116b0055405a902d2816908b4825a122d0892824)), (0x360b694757912a38689076454b85975b048a98242813221417360, (packedPaletteRows 18 0xf10078041a203502165017240a9010444262095102a6205b02296014a80a484524109090a824))] [exclude, exclude, exclude, color 0x056187566a3ab49483a7043815a70684b473829212152081650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b29017438689630a7576456b594352829b8756013127821340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1785963a8a7025179453a9642765898a6a493268b601224043170, (packedPaletteRows 22 0x710038023a0834c016500b20208a01c24260496c40b6042300ad6016a80b5205a80ad2806908b4815a302d0916842)) [(0xa678902658b13459645ba5487458b347626847a19b01231032650, (packedPaletteRows 19 0x56802b20158801c2056082b0117410290104502e22030c028091b10096012a80950112420d0906842))] [exclude, exclude, exclude, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0b738a2486a3a9674a28790791b890b84678a65113462012430, color 0x64a850371841569a543846797284567293681a9201321023540, color 0x27186a345975430a9765749465497138a9621ba1023a2016350, color 0x36572b0aa1b931452b8641645759a44a762b394071253036210, exclude, exclude, reject 22, color 0x8a49a3116252789a45297803b186b67986b35b7012335051420, color 0x29357068546948527a487a0857083436714a2a4112632031650, exclude, exclude, exclude, color 0x36710a4746b395b95869116457ab4542597a395201273036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09731b654b628579156438508562aa067124873b7931224034150, (packedPaletteRows 21 0x134108a044d00ae6017140b88454412a028d012862053041d8114c02a58052a029404891064814230291214848)) [(0x084794356a292b8755a570b117583b9062891ba43612334014250, (packedPaletteRows 13 0x114101a0434a01e405511068604c14260915014b6204aa00d2056890)), (0x637ab103b4592847a4852460784910657219683a5935112026340, (packedPaletteRows 17 0xdc00ad0036022a601324098604424260a13044880a53021d8056b00b5205a80a921148c0))] [color 0x58ba803946324759b7908b6349281703935b260126516213540, exclude, color 0x9246308585935761b1647468797985a1743295b021381024360, exclude, reject 21, reject 21, reject 21, exclude, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, reject 21, reject 21, reject 0, reject 0, color 0x879521472a83b4964910ab73728ab2186a9b265006436102431, exclude, exclude, exclude, exclude, reject 21, reject 21, reject 21, reject 21, exclude, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, reject 21, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, exclude, reject 21],
    shareMany (0x0837b2786543a908b9189b76a2637946b70476925614231012430, (packedPaletteRows 12 0xac040d04228111402298054420e1814b005540524429208a890)) [(0x08472138a7626ab8b93a502968a549b65a8435a65612143043120, (packedPaletteRows 11 0x60122804330079203c80a6208709028242b0415210e890))] [exclude, reject 21, reject 21, exclude, exclude, exclude, reject 21, reject 21, reject 0, reject 0, reject 0, color 0x46572a08283746589ba356217a3837a83864756012415013420, exclude, color 0x2149730848a24a9b93a75a59277a954887b4956015321013420, exclude, reject 21, reject 21, reject 21, reject 21, color 0x045637aa2192405848a363a968193a60b685456211895043120, reject 21, exclude, exclude, color 0x193b728938716a4286b346a739879a614b2a756000294142031, exclude, reject 21, reject 21, reject 21, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, exclude, reject 21],
    shareSome 0x6387b0358199712b4557a968a4965176429b4863b201223043150 (packedPaletteRows 17 0xdc006d00560216820f280790104442a210b090a8245304118114b00a5405280a9204e890) [exclude, exclude, reject 21, color 0x4351a69a26867457307822945a9a645684713b7102153039620, exclude, exclude, exclude, reject 21, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb623a8375765148a5180b1645779b5987b63a49201392026310, exclude, reject 21, reject 21, reject 21, exclude, exclude, reject 21, exclude, color 0x2897034948b9736517ab87a452ab74482573965101329024310, exclude, color 0x3496861b251475487064ba57b617659b6728372001223853140, reject 21, reject 21, exclude, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3528b107b8a0a947249a765846567835076859b2a913112026340, (packedPaletteRows 14 0x178007a003c401e009688134104a040c40a61213014b5802a80a9220a890)) [(0x65483b0679b387a4270274a54659a7058a8259b61513192026340, (packedPaletteRows 17 0x179006c4036012a805130089405480ae2217108b8821c300e0887042b6081aa00d4050902))] [exclude, reject 21, reject 21, exclude, exclude, exclude, exclude, color 0x09587618366a4953415809743a274063b7834a9215129028650, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x625593a0981a3677429754658095a1134782aa7011362829360, exclude, exclude, reject 22, reject 22, exclude, exclude, color 0x572143898783bb620914a4568b7536376952869014152027340, exclude, color 0x3508879925738a619807246575b41a2b47195ba012342145380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a73574b8a9b8146b34058459305674849758aba623112025730, (packedPaletteRows 15 0xe020300838029a2045020a804f28099204c300e1201044a6044b008d5012a02)) [(0x4679a186a5203498b1350426457807a4b73814565922173036120, (packedPaletteRows 14 0x2f041328099010c502a1211024880a5b022d8050b0055405280a12116902))] [reject 21, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 22, reject 22, reject 22, color 0x2819374a817463249579446505687136578926a102382051340, color 0x98438161b94a7286574a254b50764826b485aba033221051630, exclude, exclude, exclude, exclude, color 0x376a72599328a51a89b6245708a596b9586134b102173036120, exclude, exclude, color 0x278931064a9624878a25a98305674843867a9a6102331491720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29713b845940179ba50865764126403973a562848913225076310, (packedPaletteRows 18 0x2f20134109a044d00ae6017110b8845c412e20490c0a81233021d8050b00a5014242212094902)) [(0x51267235a4384a064b0765b4692704ba896381748a18521071320, (packedPaletteRows 18 0x17040b8085c015d0226804724099015c420e180704498213c09260252c4035804a90252106904))] [reject 21, reject 21, exclude, reject 21, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 22, reject 22, reject 22, exclude, exclude, reject 22, exclude, exclude, color 0x6347456107584a95a0b7852a02b34783b4a26ba211631036450, exclude, exclude, exclude, exclude, color 0x749336457580aab085648a298094676a95134b9217321081320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 21,
    reject 21,
    reject 21,
    reject 21,
    shareMany (0x1486325548320a79879514ba94606854779a4186a503221761830, (packedPaletteRows 14 0x78017808ba0414420a20470c038281c12260296c40b6011aa02d4812a02)) [(0xab7628948739804b752561934b606754851682791b01231a52730, (packedPaletteRows 20 0x4c4056102b0415808ac0256008e88174109a045d009a600928059011c502221070c048484b100d8108a02))] [exclude, exclude, exclude, reject 21, reject 21, reject 21, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 21, exclude, exclude, exclude, exclude, reject 21, reject 21, reject 21, reject 21, exclude, exclude, exclude, exclude, exclude, reject 21, exclude, reject 21],
    reject 21,
    shareMany (0x4695207754328641b30835698749b1680979567bab11223035140, (packedPaletteRows 10 0x1304098106a0414420a2047042b812531029820ec08)) [(0x0935897374a2160576b573696ab241867a026b8a4b15223013850, (packedPaletteRows 13 0x154409a044d00a26015240a8a054302e121705018120c05118214c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6b7126a742508980957634b89650892a365b883213143041270, exclude, exclude, exclude, color 0x245037a7430a6456858297a6984951a095a2786112832017430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16340869ab8514b730742926457547098758a936a922153036120, (packedPaletteRows 10 0x7040380299402480a21811048b8125b042d8116c02)) [(0x73894a8296ba17166490a282b69037658a14b9875b02134734120, (packedPaletteRows 16 0x7c103e020e880d4103a041d008a5015202b8a05c302e0a1704468092b0415810ac02))] [reject 21, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x350689224a77142a9306a879058647a79631894182153753120, reject 22, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x378ba2640497858729a0636b49a1076989a38b175611243032140 (packedPaletteRows 10 0xf040d408a9805c9026405510428092b0415810ac02) [exclude, exclude, exclude, reject 21, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 22, exclude, color 0x475037a728649650a7b8ba633a908626341a9981124320b1470, reject 22, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9367082660a954451a4792a1768538760279a136b842132031540 (packedPaletteRows 11 0x4e082701138043a043ca02a2111090b6205b042d8116c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 22, exclude, color 0x187039623941a8b09479524856704847b1653b4623153056120, reject 22, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 21,
    reject 21,
    reject 21,
    reject 21,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x83526792a8a9071474389062456a89086a5765340612113a35720,
    color 0x4725398a361869a7547a859081a657264629a1439602113043250,
    color 0x82452865a97053a6a607492865434098a93a87166913112042350,
    color 0x87a906291610345a45a789749a853876038579616a21231032540,
    color 0x93a03a45822568934781906475a82075679a68150612431574230,
    color 0x26795361525428846a914338a494207a89143a67a707351091250,
    reject 21,
    reject 21,
    color 0x374018a4516a89a908592376452957084138964a6422163037120,
    reject 21]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 1312] treecertify1156_1312 (by decide +kernel)

private def treecertify1156_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8b69779a6a3126ba345076454582950347839b472410221518360, (packedPaletteRows 20 0xbe004680232011880aa105d042e810740299403c420e0855024361033021d5012920b4844a41291816824)) [(0x96386b7aa83124945a3085467ab85504387349282410221517360, (packedPaletteRows 22 0x2780139009c104e0227008d4206a045cc02e2417110b8825c40aa1815090b60432c0195016a40b46012122d0896824)), (0x6129b3a7b9a7346a45b086452549b4052678734a5810321621390, (packedPaletteRows 16 0x7c2036022a841324089011c4822204f0c0b8483c12220855024758052422920928c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x691077384255b37a5b626584b45961a9438294178900312412350, (packedPaletteRows 19 0x36801b10158206c014d0826820f12028883c421e2082c08860152a0294814a0234905230290910842)) [(0x91507738425b837569a26584a1745896434862176a00312412350, (packedPaletteRows 26 0x2740138809c204e02270045410aa045c901e240f104b8605c142a0917044b82144092d8416c08b6015ac02d5016a0234905a422d2050848)), (0x291344677a50389a94bb7a265ba94137587362196505612012340, (packedPaletteRows 19 0x17002300574108a011ca0122211102b8485c142a049101286100b02115010a40649032420d1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4385976264037569b454179b1584756826b838a102123031690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13824605a68736497a05687b4ab78b90a5947ba38722513035260, (packedPaletteRows 20 0x1e000e400710038401c040e008e84052802901344812210f044a6044300916016a8095015a40ad0a12842)) [(0x09384527659a817b8937a6404a68270951956a382614223035140, (packedPaletteRows 27 0x5d082682134081a012cc0225015240b8902c4206204d0c0a8223b042d8116c02b5802aa02d4816a02b4885a420920508c0b4485a142d0916842)), (0xab1248b636860529a4086a494579a701b13872455923513018260, (packedPaletteRows 21 0x15a00ac405600a68409408ba0144421e208709068243c111e0282c08b5803a809d220a908b4813a301d120e850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x674879302948a656430a87942157a605a367405112823913620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072893846ba279b4191a9036a732b9360a74b378561a421013420, (packedPaletteRows 16 0x7a1034a022481712028605c0915840ac1056042ac015500a92054882a4215208a890)) [(0x4291880aa3b645957b02578b3a497b720a97895a5613135042130, (packedPaletteRows 19 0x26081302098042a04150086600d24079014448222111104686034141a090d044a6045aa02d2404890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0148b32954673a8767508932757a504b4b6895621a631012430, exclude, color 0x714390a4679538a390287945894aa38076a8565216512012340, exclude, exclude, color 0x07394a162a8651596869027a59a90785b859a56312123043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x028a3566742b594a83a80ab628780a6b483b656114321013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a86a827b48049279a90347b45198706819753265616213013240, (packedPaletteRows 17 0x7880aa0825022a804d28088904440a60290c2056044300896014a8095015a48152116902)) [(0x4589563b1642378ab9026a54b1458a849392a4587b01312026310, (packedPaletteRows 20 0x5a1034c0265013240088834421a208d102b8243b081d820ec0876013ac019500ea0234903a441d210e902))] [color 0x31097b434a709864a07562a674607859a6134ab152321561320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1b895a0339b8a72a872454a5b785ba243a75856031412024310, color 0x421763792ba549b3a06575a726046865931b4b9130521461320, color 0x2387a019b5389a3a4279b4718a9a75537b42865105412024310, exclude, exclude, exclude, exclude, exclude, color 0x3645016724a7b86ab9734a8b85764a569753b2a102123034180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27357083a589463b56864a95465609b471486732b912112047350, (packedPaletteRows 19 0x16200b040f408a9404c90022203102a8604414260847024880a530829804ea80a5014248292210904)) [(0x537ba92318975aa651602a5946509638723874618410442172350, (packedPaletteRows 21 0x17a003a105cc02e5017240b9014c48262113102684854091d8416c10b60142a0294056920b4885a412d2050890)), (0x27354379b670a98a5498405b465a0b897198ba426b12112087350, (packedPaletteRows 17 0xba002c40160826820f4087a011cc016480712038820c40aa0286c20360122a01d204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23475b946859b61130479ab70687458571b4647012123963820, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079b731a16498723894a055a4618540a964298a7a825312024310, (packedPaletteRows 23 0x5e801e840f4086a011cc02e501724069011c40a61813048682144051a0256c2096045b009d600ca80b4905a422d2096902)) [(0x14687539a25239389a6524b9845056748942678a7a01312086310, (packedPaletteRows 21 0x38801c045d022a500b120b88404411620550c068485c12260256c2066045b00ad600ea8045015a482d2086902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4687130a6b3a58276275b38705764827965b4ba104132521630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4589a8bb3a604167525328955067482b154869a013231612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x319a6ba94b504974b308562b74a65089798a71348712321061320, (packedPaletteRows 19 0x1e800b011528059203c482e2217104b8812c3016090b04268124c04918412c0865015248292090902)) [(0x29639137b440a9a58407658a4975406787816a346712321051320, (packedPaletteRows 19 0x16022684134109a015ca02221170c08824540915840cc08b6015ac02d4810a0234905a422d2090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87605744612756b5803962346894137aa8294a5310225134760, exclude, exclude, color 0x3b79a46847975a30685a2861604387563a72428110225456310, exclude, color 0x3486923a4207949b708567455804671a7b8347b611321968320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2950864546573a41b0a7531b628a6b48173b48268910223136450, (packedPaletteRows 15 0x3e008e84134109a043d00aa2097090b8282c122a088ac2056041b00a9240e910)) [(0x73a08a2546579674148652b598660731a83621492910234138750, (packedPaletteRows 20 0xbc043e008e8115300989054422a20570489812530811820ac08a6015ac02d4044920b48812422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23410524659968a71588a97469807a73589a2a8016235732610, exclude, color 0x6590725463784790781549a6851368a95a496a8210234136270, color 0x183a392a9265740a5787864b570a46624ba73b5041213763210, color 0xa10409890583663745845a1b82b6903b86a59b621241393a210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3428706b5a5b47267514a960a85466078457652b9a13132021730, (packedPaletteRows 13 0x78803c042500a26011280890154422a0912c2026084302255012a40)) [(0x92a7305346b6875287409a5265491874096a74981b13112024730, (packedPaletteRows 20 0x9d004e2023008b4206a041500ae4815202688444412e1807090b8285c122e089504258124308158110a40)), (0xab8167593802378593392ab8643b9579a60274564b16172021530, (packedPaletteRows 15 0x57002b40158800c2056082b0117420ba014ca022240f10888122b0811810ca80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a19bb6295034674b3428ab96a9481765352a8165605312012340, (packedPaletteRows 20 0x8d0046201f040f4204a08350226600720278905c422e2049090082823081d8202c0876013aa00d480ea02)) [(0x391b5744790286a94264a8398a79417652836a175605213013240, (packedPaletteRows 19 0x5e801a82114089a013cc02e501724029013c481a2201050a8125b082d8202c0886012aa009480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0174a29b239857a3658540a679a648b793926a475613512042310, (packedPaletteRows 17 0x178800c2006012a8411410b94014441a20930c088485409220256c20b6085b00a14816a02)) [(0x972368b28a1049a4b90b4a76465ba073963a97825713112062340, (packedPaletteRows 15 0x4f001e840f40889801ca022241111088825c1106084ac2056082b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x79858762434685b3903ab57265b95086a569846112123031920, color 0x3605785872b9b76268a4545689b7a0142b597a7013112428360, exclude, exclude, color 0x0b5a8ba281637347a78a25048b970854347ab65215312042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19835b7a640362295462948746554976842683957a01312058310, (packedPaletteRows 18 0x710038089a045cc02a500512088845c412e20550c0a84804112d840ec08b6015aa02d4816a02)) [(0x5b049956ab3104749a0479a654b1708562317ba88b27312a12340, (packedPaletteRows 16 0x5c402e10170057420ba0815009a500724098844c4126204d0c086103302215006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x356527714826568baa793b7a599ab016986ab4b101223037150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7388ba95a495764503649164a5210786529763a8b610223183740, (packedPaletteRows 16 0x7c401600928415300594054441a211510428814c12260888c08960152a0154816a02)) [(0x786a8243459567450349816b78410586752973b6b910223163540, (packedPaletteRows 15 0x5680228411402a98054a026481520228844c3026091304436085302298050a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xba378968b726a46048a19531107856a97864396210324143720, color 0x27583094616ab469418a387560895b8ab96437b012324153620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x71b56078349861b67935946049682021a4724578a413523025160 (packedPaletteRows 16 0x7c403e0206840540289404c902e24130c048244c1126085702438095308298214c08) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb78a274136585a1a03b6952b784980b5395a894012123537120, exclude, color 0x6458977240a63973430a5615a92807a9a938743112523015860, color 0x07518672463754597406a965a48a506926985a9312123031840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723aba93989b62575098a44b815056847816537b1860113753620, (packedPaletteRows 16 0x7c4026020a8205408b9805480ae2409108b8821c2426091304498211b042d8108c02)) [(0x3528a417b61a98ab279054ba689057846417b6286903132427130, (packedPaletteRows 15 0x1e200f010b4205a042d00aa600f280989054442a2095102b8244c0909840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04a5927b2468857a1368907924a68079a3684157a713523061520 (packedPaletteRows 12 0x4a100d0416601310228605c241a0483014b6105b04258114c02) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4b823ba924339a80134976549a70684587ab6ba160221916830, color 0x485057b306879b8837649a479214a02734951ab112523031580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb371a427519878a183069a2467b05864769b83759a02123453120, (packedPaletteRows 18 0x2f1017820bc085e011b005141059200c80aa2115104a881243012120b04808224308198112c02)) [(0x942826a9a17b379550b643b6714058647786a9521430112572930, (packedPaletteRows 14 0x2708178089c021d0812804d28089205c42161215050a82454112d8210c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x065ba369543197b67924a7b04915a17085673b698a24312012340 (packedPaletteRows 11 0x5d081a811530059202c80aa2405110a88254408a1217024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x07918356a3267438745108576a27085665a979aa14321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x162a853a7b3096437602b79ab959b075479a42b65641316042310 (packedPaletteRows 12 0x8c800e2022600528079014448222211108888244408e0853024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, color 0x1397369588073628b7045a810b4658486b52956249712024310, color 0x638a4bba413695720897446509876a72a93868b910312712340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5467305264183779848a509268a04b5a6a3986b4ba12321016320 (packedPaletteRows 14 0x17040b8085c013d08128115402a9011c4826211109098240c109e0491014) [reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x58b9147738a16b453079626b98707346828b36549620512423510 (packedPaletteRows 12 0x5d0056100e820d408b98054900621150c0a82854122a0895042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x65087249372751a6913086a95428a89a651763454a10423153720,
    color 0x9847248a3979256a5935a0848147a5176127a3895606213013240,
    color 0x45368a969a7243a37608217664550714927983a49410852158360,
    color 0x28a995314737496357a286819a576084552768a94a01312062310,
    color 0x4a083269476548645738a12957a76a950a3751298010223153640,
    color 0x94a92341a765365752a8497165465084787259364801312062310,
    color 0x85086476a63557913069489378279513a4235a912a10224134560,
    color 0x527656144937a378278a501864594785635a86248a01312026310,
    color 0x3892751a0683735620a5741a785a9074887253a66541612042310,
    color 0x4825356a31576a79a29780745691708569327a658904312612340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_1344 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 1344] treecertify1156_1344 (by decide +kernel)

private def treecertify1156_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x095b448151787236058b63794aa982b5a9b6a3782631221031540, (packedPaletteRows 17 0x17a00ac04254026840d402b9805ca01e481720248a0244812210f04878223aa0114816848)) [(0x09ba839171352a3b4646562085b57685807854b77621431021430, (packedPaletteRows 20 0x9a204d082682134088a0154c02a5005240a9011c420a0905042680a53101d810eb0044a04a42291814848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96735428616a83989707645a4897420834982b2051321514360, exclude, exclude, exclude, exclude, color 0x8469220b853a936a7a955393716b07567a59265114274014230, color 0x5832b409885b9541761a65097b2806373497671142231032450, color 0x341806782455a709b459a68287567b30a341b0a162231632450, color 0x041739388659a825b2963b016ab6236709564b8152241041530, color 0xa597340195b2049734a907645b72a6b86b4588b361125621370, exclude, color 0x085a48151785396b46a9ba2294389a08b296a36421331021540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354758796a6b1a325491a065472a7499378639b4b201221016350, (packedPaletteRows 20 0x8c801e200f04115005a102d0222600f2807901445022240111088844440aa1209024980a4308218110a80)) [(0x382176894763b4a38546a075469ab152738438b2ab01126021350, (packedPaletteRows 15 0x2e0827010b4208a045c9002220d10278605c14260912d0026042aa0212410908)), (0xa399368b48655162317a9065472b87a7ab8b78394501221018360, (packedPaletteRows 15 0x56802b10058085a201d08265017202689004441a210b04858212308118108b00))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x259736016b598b73b46907546172a4588b942a5301126421370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06471893a3849286a2675180744515a7049a9647b532132021630, (packedPaletteRows 16 0x7d005500a64811120888444412220530c058222c052da00ec2095805aa025240e904)) [(0x52a3416987baa3b0983b406548b5a403297689b49712116026350, (packedPaletteRows 16 0x5d002e201704054202a041ca00e4043102786054142a089504288124b40298410b00)), (0x06491193b38782a042675b8a954585a6940a984b7532132021630, (packedPaletteRows 14 0x1a88174106a010c44062103102b84844112e028ec20b5803aa025240e904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb27a801b15654773480654858484a067493766a321321021350, exclude, exclude, exclude, color 0x9685345a313407a4190564849a3059677a92627821221015380, exclude, exclude, exclude, exclude, exclude, color 0xa6794698a25407632a085468ab408357b48191b312112028360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9588a60414906752b9a7328915a34369870a7683b321152071650, (packedPaletteRows 11 0x4e020a8409280689024242a084702446804308218116920)) [(0x09618753bb45430a3296a43984516376b404b9282921152081750, (packedPaletteRows 13 0x158207a8045021e600f14078903c409a1215024661052c0292114904)), (0x854a960819306857b92324891a3b4b537a02ab9343211620a1560, (packedPaletteRows 16 0x6c803e082301118045a102d00aa480f12068845c112e028ed0046103b021d600e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x308746a2198b37875b56048579b035a7a358449121126a56320, color 0x230a417b2959857859a4bb5834560748849ab49031231781230, exclude, exclude, color 0x0853764b752945532797038643978b9441683a9112612026570, exclude, color 0x0154767ab862902384378a468b78341084b1a39912962027160, exclude, exclude, color 0x63ab281a469870a7b906b5a8596250761975b721132230351a0, exclude, exclude, exclude, exclude, exclude, color 0x7a4025b6835870b4638696b5a43816ab14973a6012752142750, exclude, color 0x4887963aab42691457046b2675305978293877b031221518360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba214845376730a69683a0674556b12245847b389a01127821360, (packedPaletteRows 12 0xbc405e102f040b808aa082d022a804728088844b08258106a40)) [(0x4a513b9a7a6320b6996b4067456741a2478824575b01125721360, (packedPaletteRows 19 0x4e080e8815420aa084500a24047140b8885c422220470c038221c10a60490c40561043020d5010a40)), (0x5431bab836a629378b985076459821b24787643a8401126021350, (packedPaletteRows 16 0x5e002e8017100b8084a80250812810f202a8905444262101050b8121b0829810ea80))] [exclude, exclude, exclude, exclude, exclude, color 0x832471955982643079a677645758a9a565948a4031126021370, exclude, exclude, exclude, color 0xb214379898b54a375a840654b45686ba375a8a9102312012340, exclude, color 0x94a753188983627ab479560a63256957596a427102231051430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a476b6438b80297a2b79058469b549035769a511712112024380, (packedPaletteRows 18 0x2b800ba003c405540228815420aa0855020e501124079015c502e2217104b88144120d840ca80)) [(0x2765a8ab68730462a95b742057158076548b8459ab31132041630, (packedPaletteRows 14 0xb10058203a204d081e810f402898044480e181704298122310198410a80)), (0x82794637b9630985a568a05846a474302977a3411512115024360, (packedPaletteRows 13 0x118808c0235400a840540899805ca02640470c0b8485b10198416a40))] [exclude, exclude, exclude, exclude, color 0x6392aab998714730ab783674574234828a4694b012116026370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35a48143247a7908b836b0a275896067548b7a649021152651430, (packedPaletteRows 15 0x1e200f08078085a010cc02e405514018845c409a1215048a8224b10298110a80)) [(0x6b4831375b64a6b0278329a7a8543076548274589521152081630, (packedPaletteRows 16 0xc025d402e8417410aa045d0086600310848601c24120a0101496204b020d5012a40)), (0x618a427953880473b4576b19b7386094568396519512231062470, (packedPaletteRows 15 0x56802f011740829802ca02a481520228840441161211042080a5310298108a80))] [exclude, exclude, exclude, exclude, exclude, color 0xb6425507786a73b1954785636895368089a429a121234134250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5641006973293a487b9b0a35b6067548b24a74a321152851730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x835a3740b6510439415076454789660397829b875921221618340, (packedPaletteRows 13 0x11a008c401d080e804f300a94054902a40570c0b848340929840ac08)) [(0x97b8512324ab97353a73059a6a391076548459a8a102112482730, (packedPaletteRows 16 0x8d004e081b01138046a043d00ae4803102b8605c141a09170444821330821810aa80))] [exclude, exclude, exclude, color 0x296341566974385ba7329475348957647b942ab001152021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46ab3055b61903a9160574626b945a4893a4880321221415360, color 0x4536a252578a93786330946974067548a986797102112482530, color 0x354418a7a829539625064a73980576488a94768102132721530, color 0x86475b4a78183ba105846b675a5264974a6759b301321017380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65a98274a96410217430654778295206958398a6b531321018340, (packedPaletteRows 11 0x36081b01115005a0154a02a181509048245b40118410c08)) [(0x429953073b8a384b8496815717ba5754ba0871b90a02132521430, (packedPaletteRows 17 0x38082a2015081a8213280589034441620550c0684834142a084f024680a334019840cc08)), (0xa2310456389b47649ba67158918b3869a70764895752132021430, (packedPaletteRows 16 0xae0006402b10158082a20150826810320208a05c302e0a17044b82124090da012c20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a26859b54480a97438b49249b397580238a956131152021340, exclude, exclude, exclude, exclude, exclude, color 0x02457a941983831a380b77834a9720b44b79556b21551014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0276964ba1564297491b5047423585830693b98a8931127073620, (packedPaletteRows 11 0xc901a4053108a8485c1406090b024b80a5340298414c08)) [(0x04753528726810bb4916b4971239598a47086479a931126063820, (packedPaletteRows 13 0x178204a042c80ae240711038821c408a18170245680531029840ec08)), (0x097a2631b6527a8145858b9072a91380b674b6798931125053620, (packedPaletteRows 11 0x3510268409402490124409a1809042380a3340118414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0966154a7754068437578b34289b83503b569b9231127021640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a213878738b594b2597a78b15b042a897ba436051139021450, exclude, exclude, color 0xab0832869b273576567407289a670398958a409131125a51320, exclude, exclude, color 0x076156a9769524248785053248380a5285793a9421139031760, exclude, exclude, color 0x0756179536b8842aa57b013b57380ab26a784b9421134031850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29b5453ab05a439a72b768521937684ab60b4a986861132021430, (packedPaletteRows 14 0xf10018409a103d0416404114048900c421e120f05088123c051d8406c08)) [(0x29a5433786809baa62576852158938ba590b5a670901132b21430, (packedPaletteRows 19 0x1e2012a00f4109a01349012280912078880c42122089102686034121a0891024780a2310118414c08)), (0x47bb84a5620179317a6067459a526360a98638a45231221018370, (packedPaletteRows 15 0x26081301098048a803d022a5017240b90144422a120504238125b102d8410c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6498375415773810aa41b076455ab201478b63828921326026350, (packedPaletteRows 12 0x6c4056082a840940299804ca026481320238903c121e0855024)) [(0x6b34a89595a83190b79530864554a201487468b21a21326026350, (packedPaletteRows 14 0x1b100f820aa803d082e820940239013c482a2215104a8814430261211048)), (0xb136a0577352a489664a80864594b4830575642382712210173a0, (packedPaletteRows 12 0xbd005e402f1017820bc020d10068415300a88854420a090d024))] [color 0x536a2647ab514a907876375469858a354539879012214012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3898ba1614550643a45074926b498250768a5b897921331021540, (packedPaletteRows 8 0x3c045d402a8055202b8a05c482e2217104)) [(0x086916485bab39426452ba7074398380765a6b759a21132731640, (packedPaletteRows 13 0x1a005c403e0222821140219802ca02e280310828485c122e0895042)), (0x01a4387969125384745760899386a8a1065b95a65721432021430, (packedPaletteRows 10 0x1b1003408ba0134a02e405710228281410a2048f014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6095506a467403a72745843a89791680357928a121332125640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a468b77695431b958046196ab8029479584747221335058260, exclude, exclude, exclude, exclude, exclude, color 0x8293b81a346a92546407514ba370246849b689a021135651230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x674b14b6398593a8a9708546b7a9828043795387a521125021360, (packedPaletteRows 9 0x78806c10360206600920218842c30020a17048)) [(0x263816b4a96493b738a075469a475b70a58597828401321521360, (packedPaletteRows 13 0x58082c020d401a840d408a9401c80a6211509048222410ae0497014)), (0x9b13726a28738956a4b085464698aa501875a6328b0132b517390, (packedPaletteRows 13 0x13a007c804e202704098087a805d042e8049108788124121a0495014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x594070173a6349a45907645164a790682895a8a321125621370, exclude, color 0x84190743289b8776916405483107564862794ab231132062730, color 0x3a796b4986b52446453a92597a67015857a9602101223153640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9351458ab7480946a808645895a22093577b95a6b31126021380, (packedPaletteRows 17 0x98202c024d0826820f40219801ca02e4807202b8a00c421e20570c0b8285c122e0889024)) [(0x31a7b576929437b8b54086455498698a06767b3a4a01321621350, (packedPaletteRows 13 0x58403c102e020a8815280b8885c4226208504828221410a60493014)), (0x61438527b3920467a5307645b5928927a68a89b75b01321691340, (packedPaletteRows 12 0x4d0036022e811540289805480a22415102b8241c10a60481014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x9307817a553a426307654876452459aa489a24398601126921370,
    color 0x9028037895a6431a6286a670452695842087a349a511327417360,
    color 0x0314563729689478a8a95a8045276a35890465647412231012930,
    color 0xa5248173989604a6336a406547658a93058973857421127021360,
    color 0x843320967745a7649561aa92807859038762a983651124a012340,
    color 0x2137540788964836aa6936546759238a94794a255a01221017360,
    color 0x03a46728998a37146654160597538546087825a91821132052430,
    color 0x67a35129a980864974356047a82610359684598a8421127075320,
    color 0x387450379a8a91287246a0951676a2358907a5646112231045830,
    color 0x4857070193862934aa839076451648790682a9585a31125621370,
    color 0x3718985aa516723042a930468a4659048715867946123520213a0,
    color 0x789534a9a58201463185364562478368a9743a299a01221017350,
    color 0x569467a8785203a9641076458a421130458a53489231227017360,
    color 0xa76353a768929454938056475729a20435894a588411126026370,
    color 0x09714357386243a09a9286815715a6876a5404968a52132021430,
    color 0x0249189793a5328a65356047728a63760488a6496a41125051320,
    color 0x2484063a593561a1768675408a947709238a29785931125024360,
    color 0x079a31158982356845656740628972604783478aa741321021350,
    color 0x531497153a776a039826a64082a97814068176450821532924530,
    color 0x7aa385746854621093941086452a82093879683a1451126027350,
    color 0x396418a996520573aa76454645269820457543787a01321821360,
    color 0x279815276a30341974a58046769424038678546aa931125085320,
    color 0x65a08a439853492179557046498277265a83287a2401321618390,
    color 0x74a68469313672a3a155864025794803597438799201221518360,
    color 0x3418608483a59a317756a07546a62947038457329721125028360,
    color 0x548a267497330a7186389760459a4093648a36894812112052370,
    color 0x342a0319a687064895497a5165823495a60897655812231072430,
    color 0x83143265978569246a7a98542871a750836643a75901129041320,
    color 0x4759201a408a6799a84639a58693174836036754a312512062410,
    color 0x728589a866041a3295146072163790765485a7489431132027530,
    color 0x9a741816a526738834a67540478692504783249aa801321521360,
    color 0x473859a258a132713a75864026749650487948a67401321615320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2066] treecertify1156_2066 (by decide +kernel)

private def treecertify1156_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x21375082b37868a45b459875b3ab63796b74b6725610412012430, (packedPaletteRows 17 0x5880ac040d020e500920208a054421a180d05098224404a9a006c2096044aa0212410908)) [(0x2177504933b9684b7a3b782563b836998a64562b5610412012430, (packedPaletteRows 17 0x5880ac1035102a8403408790104502a241109098124404a5a00ec08a5802aa0112414908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x5764923a63b557046719a9b76ab40584b417394121223013560, exclude, exclude, exclude, color 0x487636343580679429a8a2573785a1578445691120112025430, color 0x413657a832a08456a874863579a263a67529a56210417012430, exclude, color 0x4326787495308b36a395589896b71a587b89656210412012430, exclude, exclude, exclude, color 0x013a3ba9692783a864780b98792b96072b87656412431012430, exclude, color 0x415a926290654797357a853a376987a6294a656310412012430, color 0x567a237848638409a1298a571b936a9a6454664120531015230, exclude, color 0x246507823baa94367a64578837959a754576a56110231012430, exclude, exclude, color 0x2814ab63707a4b97b8712868b673a9864286b56310432012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5123a096b4b5957a88374285ab7a8b74aa8b62376410312012350, (packedPaletteRows 19 0x2e08268803402398024a026480114098601424260a130449821440919a00ec20958032808d2412902)) [(0x2346805728b7b634a971b1b86548aa375735168a561024b012340, (packedPaletteRows 15 0x4e080b004742008a04c482e085302478094b40298412c0255804aa0254052902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0749178335aa275428ba83970ba450b79528a46132148021530, color 0x31b5696448b04385859b7256a95796a28936464210318012350, color 0x82b794ab67436805a678536875b74543865919a120123031420, color 0x4126a87b3580435ba386b4875493718b31a6556210672012340, exclude, exclude, color 0x465709a2736a38459a86197a62458395218755631024a012340, exclude, exclude, exclude, exclude, color 0xb992043886b475a258696b2585169b3a147b9a5210413013420, color 0x29640a48783a8b398b792644b796713721b6956110aa2012340, exclude, exclude, color 0x28736585b079869b545972b46ba93617b824664310412012350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9832856144609586b5a3725612a977b48a549738ba10213032410, (packedPaletteRows 16 0x9c10350822810520208a02c421620950426812540499a006c20460122c019210c902)) [(0x2b47aa683460ab9675136754592b6857b13794289b10324023160, (packedPaletteRows 18 0x1701174101a013ca0064041140a89054442a2115104a8812c122208910248680230825810aa02))] [exclude, exclude, color 0x7a6398379a2b801550a86b849a01474b8269160213246143250, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x6143820b7459647b61596a57685874973452882013221035460, color 0x41667928158340ba97567387457a95a328b645b210432032a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a5790a4685ab721b457983ba38b1834b12667010234134250, exclude, color 0x963458460957a65437658b21968a4b5b4813218210213032460, exclude, exclude, exclude, exclude, color 0x896753404586156ba576326715782ab283a4134010324127860, color 0xa32874460a98946b372566b8a7b948724a63886110213032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23b6aba5971096345a5797938b83162187642985561042b021430, (packedPaletteRows 13 0x118083a1045021a500920208a05c481e221502478092b081d5014a40)) [(0x5246893739a0384a7825417652b7659785649568a610132021430, (packedPaletteRows 17 0x17808ba041500a6600d28008a04c4826221710898825c121e0496c40a6105302215016a40)), (0x2b97b0358a936584ba729176525367a6a954a6789510132021430, (packedPaletteRows 15 0x46202ea017420ba085d0212804f280490104500e180d02446104302115010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x9267b538b5375a09638a379288a91647b5456a1120112062530, color 0x2391a0b58b48273a75a997a34a347b4b45b9864510129021530, exclude, color 0x352170a48a554b39498578ba83b7978a7b8a464210132021530, color 0x76942a38a603294884a7b963816b2b5698ba25611043a021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a907493672a47896163a9a6385498a84a6265310152021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x259704683495a77a651a762a87345b6442ab864310132021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4326ab74a83079284835914a5626593a275816325610178021340, (packedPaletteRows 15 0x26082ea017300694004502e2417110b8825c40a58816c20b6014aa02d480aa02)) [(0x2396ab459380b248a875918a564a5a39678b163256101b2021340, (packedPaletteRows 17 0x58203a103d009a500f20208a05c411e2053090782144091e024ac2096011aa0114814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x4328a083a8b597a4935414b587ab9b6b7153a56210125021340, color 0x74926514a1736805648bb3897586a53875a4295120213032410, color 0x41278059a713964b39a77a964596a5856a37156210342021340, exclude, color 0xa97422584634708b6973a56685b49739a57285611021303a910, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26980399a7b746a48b4a8b27b987a3132b68756310162021340, exclude, exclude, exclude, color 0x13b4057a987563b43ab8284ba963898b7261956420215012340, color 0x279438b49103b74ab895a657a88927a52679b56110325021340, exclude, color 0x4b150589348745698a7498629ba325827369156310126021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2199b875a56034a69455621bb639534767482a196710231032450, (packedPaletteRows 16 0xac4016022e811130079010450222211108888254241e0254c08860142a0214808a02)) [(0x73b640a9b95852b4645176399267a25765a9731ba610123023540, (packedPaletteRows 17 0x7c007c404610228809420892034808228110c08828441222089104286044300915010a02)), (0x702a357896784150b451865935496247668b9324b910321623750, (packedPaletteRows 15 0x56801f0055300a94054902a40510c018484412220883012a6201302298048a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x962833a45690597815716a4a78965228457a314410321023560, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9268457a89437106b4596783a84978b65362a6712013203a140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19548046395287aa2658b149b639457646b218577430132021530, (packedPaletteRows 17 0x158201c044d08268049202a8905c42221205050b82454091a024ec2076045300a15014a02)) [(0x2b814049673438a8a733a289a356757649b2a8517910152052430, (packedPaletteRows 18 0xb1017500ba205d082e82174089a0134a02a21090c068482410a2048cc2056043300915008a02)), (0x142670848abb9873476ab2649857175682b639585630312012340, (packedPaletteRows 13 0x3c009c040e00aa8209408a88854142e0917044a8092b0215500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27391a4a8506a3579b827493946869b445b2646150132021530, color 0x16a98478920146a476729a8478a9a5329a85656230316012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x729a14875890238543649873a9b35674a6796ba26510152021430, (packedPaletteRows 12 0x7c405e020a841740808a00c4406211704888095b10298412c08)) [(0x429808b963aba463992577a1b2a1745357a13a8656b0142021340, (packedPaletteRows 12 0x4c401500a2500114078485c122e08870247809434015840ec08))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x4b83016a7b65378a6a29a438253a76259b54687120154024130, exclude, exclude, color 0x23a547267845879b8b931a9197826017945a8a3014523014520, exclude, color 0x5b99075a4624784316874533629b21677639b6b110325025140, color 0x42786b9394034b86789596782a1537549285b65120136021430, color 0x8b662877a447251313595736025469a7934b839014123058160, exclude, exclude, color 0x32679a4485024b87755963a948568756a739865110123023140, exclude, color 0x1270b376388a4b72458ba72a581646589687156340162021430, exclude, color 0x01ba595843298764897901689a75a107276a856312356021340, exclude, exclude, color 0x79305a4147286a396b78985925748175a26b756410326021340, exclude, color 0x89603b53a457285b6a9a65424579a4b1749a342110223013b50, color 0x2644b81a084753ab781b64a5a27b9a237a16565330521021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31b902576a5ba838146769b1a93b54a65259b4785640231012430, (packedPaletteRows 14 0xf20118208a103d0406804d280290104501e1217044881214049d840ec08)) [(0x32a80539695b7a39267791b8a1869485a185742a5640132021430, (packedPaletteRows 16 0x3c045d100a820d280190104501a180d090b8245c112e0849024b6805b082d8116c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x369701b9a753a982477839ba3745b91a28459562401a2021430, exclude, exclude, color 0x82b338a7ab0396a9759a632619b857b6256ab46150182021530, color 0x2799a5687a1604a5b94a2976b18986b13875656330217012340, color 0x092854937a4b89b987a70424a77a03281735956131552021340, color 0x372984aa95067387965826583949a521a758956140132021430, color 0x048876593662a4473a485ab58770b82ab7386561121b3023140, exclude, exclude, exclude, color 0x732356590a939a4b89672a16754ab729b547156140132021430, exclude, color 0x46602789b73ba4b891834197927564234b687a9110223037b10, exclude, exclude, exclude, color 0x2839681a0936a6587a1459a2585ba91369a2865440321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x149307a86ba6743938681975a8259732a253a1865640521021340, (packedPaletteRows 19 0x5e100b00574404a10250412811724008a05c30221217050b8245c112e084f02476805b08098112c02)) [(0x185a6379b02a34879484b517289b591ba3725a985640327021340, (packedPaletteRows 13 0x3c001c040e009aa00d30008a034481a220d10868823440a9880ac20))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x432a1b7907a5468b73156b96549278b6a65375623014a021340, exclude, exclude, color 0x247a739908b546516b382518a95346a9b2897651302a1012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147968b54023a4834b785b36296157ab6a82b9715630128021430, (packedPaletteRows 10 0x2f10158024a014ca026480114068815404a9840ec08)) [(0x217a0491534567bb986895a24869a6a8575281965630342021340, (packedPaletteRows 16 0x2c105d0806820340899403c80822817120888844240e085702478093b081d8114c02)), (0x325876945023497489a1b38a6985ba485b7498525610172021430, (packedPaletteRows 16 0x3c401e080f01178027a8015082e404114078843c412e205309068240c04a9810ec02))] [exclude, exclude, exclude, color 0x0a847b2a31a917852908768195780395b728a56431542012340, reject 0, exclude, exclude, color 0x34280aa4b76349983b6893b1b93a8479b468156210126021430, exclude, color 0x36270ba7993a649b87a16819a748b61a4698756240132021430, exclude, color 0x243a574650943791086577962898a468549238a101223136470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2085637b4a738540916457ba51a48275467b68a29710231a12630, (packedPaletteRows 9 0x5a006a801d102250070c048481c122e084f012)) [(0xb605735646b1743093ab92783a923b8546787259a410241912530, (packedPaletteRows 9 0x178409c0435081a820d40889013c42060a0b024)), (0x4609859678a174309365a2873a92a385467a8259ba10241712530, (packedPaletteRows 9 0x98803c1026020e840d4106a044448222083050))] [reject 0, exclude, exclude, color 0x76290583a3b276a9ba329a65334978465a9b74b110215015230, exclude, exclude, exclude, exclude, color 0x4697984a1b28530653ab3168786b39b5a86457b120421021430, exclude, exclude, color 0x389b7934a6153709a96b73a624a854677a64bb6210241012530, exclude, exclude, exclude, color 0x632780b8ba5937146547251a3564546727a8bb7010231412830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13670a1483a287b949ba3748ba4b5b637a9b37615620921021340, (packedPaletteRows 6 0x7100d28008a03c240a0885042)) [(0x3748045995217ab83691aa8275b36869b219a74b5620437012430, (packedPaletteRows 9 0xd420192004502e211309018280c12060891024)), (0x834795466b50258a4768b17386a89b71553612742a10223013580, (packedPaletteRows 10 0x1340139009a804cc002281312098884c41262057044))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3672051b46a397498a29675a26894797254b3561b0513032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b73425a347a460568974a6b15a998b1b392889160723013760, exclude, exclude, exclude, color 0x59b31648a7735a04a9472781b4a969828352ab6120351021370, color 0x04861a7759245398836586013aa074978146556329126021430, exclude, color 0x284036b59386749b4a7b4a948aa91317a92b665310712012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32758294b980479366b1572b983a5a68547b25195610431012430, (packedPaletteRows 10 0xf10115002a043ca002281112088884440aa0895024)) [(0x20a73648784153b0a659526843ab957648b72a41b410231612730, (packedPaletteRows 8 0xad00160226821140298883c30261213012)), (0x80a239806a5534978451729b253a694a6b7986157b10231612430, (packedPaletteRows 9 0xd8808c0405102e8055202b8813424160893024))] [reject 0, exclude, color 0x039764b8482584937a8907623657a70b94b2556112531012430, exclude, color 0x7486028939b09347b792b8a456a3892817ab665131642012340, color 0x436203899a5907a375a27a75485764287a64585110231412930, exclude, exclude, exclude, color 0x357573228b946a834518650ba79576ab2841789012431012430, color 0x743963a831b0954aa7075924569073281793665121642021340, exclude, exclude, exclude, exclude, color 0x1780243a5675986586a43348bab61a49a176556230275014230, exclude, color 0x45937a511a6403843854b62489b985963a15278210263062140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa384069a72667355b782658417a4bb78a458b2a79810412012360, (packedPaletteRows 8 0xac401d080a820740208a05c411a090b024)) [(0x60722439836980ab8651a8b7357a457644a5b612a7b0231412630, (packedPaletteRows 12 0x1a083ca01e405712028844c30260a0704858224c10ae0489012)), (0x364702388591573b984a157b2879a9b6771b26895640231012430, (packedPaletteRows 12 0xbc101e021a840d4106a0424a0124041140a8884424260895012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x067a4a843b236aa943837903219790487249a56181726021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19702b834ba88915a4759b583749b778a945b5623023a014230, exclude, color 0x7350b437a865b8638a7602984708b76172a3b56142146021340, exclude, exclude, exclude, exclude, color 0x48387a74093b9a457ba245b9481b58325a97865210312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x894b29b270a1634736aa2b8961a8717b839ba6875640312012340, (packedPaletteRows 8 0x8d003e081e8413408390104500a2055090)) [(0x4173b8a140279389a458a7545784a2a58385a1b96590321021340, (packedPaletteRows 10 0x6821730079403c80822817120b8885c422e2093024)), (0x894b19ba602783973aba167b69ba428a9312a7695640321021340, (packedPaletteRows 9 0x118807c10460223004d40849401c8082280f024))] [reject 0, exclude, exclude, color 0x24690b8a48a593a4b57265495147a7315726856170612012340, color 0x48370ba8536a9495b62546b9456a58719638a56120312012340, color 0x1087a1b6a9b5037265ab73879a5764958b6716a230132921530, exclude, color 0x0753247946b74ba983059392a5ab0596b253765112417032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21702594a98676a396a71a37954578815674265340251012430, exclude, exclude, color 0x254a88370b6934713b3725198b57478572459651902a1012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    shareMany (0x6b83972959470318a656b438572a539658b714295710224014630, (packedPaletteRows 12 0x6d0056021b00574404a085d022a8047280a90104501e2115090)) [(0x43a81a29397a09476387b26785658415873128a95610249012340, (packedPaletteRows 21 0x17c00bd0026202f0817808bc015d102e8217408ba015ca02e481720208a054442a21170c0b8485c142e0917042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0432a8256793769a538149a36856973a045475926511278012430,
    color 0x4198a308265973148a369275a69847aa872a56985601246012340,
    color 0x3219702348a6945a3789647896465a783568397265105a2012340,
    color 0xa3581038696a975437265a18149a8576468279a54720132021630,
    shareMany (0x64973576a56025814841b7963a249b8a528b537a9b10321023560, (packedPaletteRows 6 0x1b040d8088a102500aa6001140)) [(0x5386a0174739328ab46954677958629538219345a410621021370, (packedPaletteRows 17 0x17c005d005e402f0417808bc015d402e8417408ba015cc01a4041140b8905c422e2097102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x839270154453467a689572686518946a77268a599a10213032410,
    color 0x08421a7443557683a962835089a9352790489a466512176021430,
    color 0x142363798720a9856a458786a498a47165917a326520315012340,
    color 0x249860a37310734683a84a284946597a658179266511552021340,
    color 0x396a95a464802358727568a48a439576441769a27810132021530,
    color 0x39245a8767808469a452a691a16477536863a2575910132032840,
    color 0x1874824373665193961298439a3785674652a947a400152052130,
    shareMany (0x29853427ab481a60967b55368bb6184795135a294910623013a80, (packedPaletteRows 4 0x2c401602268413408)) [(0x2686342595481970a79a641785a74865a483592aba10723013960, (packedPaletteRows 4 0x2c4016020ea00d410))] [exclude, exclude, exclude, color 0x41628758a427069364a8915792a861475a69357310923031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1287049156a9a57724383a92a3786468a9a567416530152021430,
    shareMany (0x237b08171a45869934a1657b65b4783267a25b385640a21021340, (packedPaletteRows 4 0x9c101602268417408)) [(0x4315a768902834a937b759368a935217a68275915610426021430, (packedPaletteRows 10 0x2f80178404c105e02130055500ba205d042e8117402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x37264559a08a5369a4889a72a1379497627896416510132021430,
    share 0x2339a8b49760a97345b477523186a954569426b965102a1012430 (packedPaletteRows 2 0x2f0405808),
    share 0x5824024881737b915b6979364a9a4756463759824a10213032510 (packedPaletteRows 1 0xb820),
    share 0x47390897928a1854383a6a597a536157b65142b85620412012430 (packedPaletteRows 5 0x17a00bc805e20130417808),
    color 0xa67364583568039249a480765297103a728419759711224015360,
    color 0x12450a472938a67647956284a6981739a93a81578730112052340,
    color 0x478386a940169389a457842a561741a7832a79566520312012340,
    share 0x9627783a3b9654802b925482a982b9156b856437a310713017620 (packedPaletteRows 0 0x0),
    share 0x2a38938785b0659a7a23649b626546487574613874101520213a0 (packedPaletteRows 0 0x0),
    share 0x695226393a4457b09547a86194ba6a536b3167828b10231012590 (packedPaletteRows 0 0x0),
    color 0x3a1508747439765634a98163a723849a7816a5475620126021430,
    share 0x9b69275a5367204b24671465436b959a7a4371898510231031260 (packedPaletteRows 0 0x0),
    color 0x35a6247a50197a659a62658414875693842193879780412012350,
    share 0x38a56889b04ba356b24791a2935764b9a2a459865610132021430 (packedPaletteRows 0 0x0),
    color 0x7210a64a909843524976581aa8257892a917a4625637631021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2068] treecertify1156_2068 (by decide +kernel)

private def treecertify1156_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3788945032bab658459606429aa41b2170393ba86012516213540, (packedPaletteRows 18 0x1f80078803c043d101e840f4107a043d0092601128048904c40ae0a1704486044ac01d500c890)) [(0x584ab26034899b246758039b15396181906b26786012345153240, (packedPaletteRows 13 0x15a007a1054c02a5015240a90153401d8208c087540524429210e890)), (0x37889450b97326a8b59a064289ab1371703b35676012516213540, (packedPaletteRows 18 0x1320158087a1055022e804930089012450122409108286014122e0248c1086044ac011500c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x41a73097ab954827a8580398794a9b0a3b58760212341213540, exclude, exclude, color 0x45613840a57286796b10792859a3b406ba85380312145263140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1753564673821074aa8245b20b876ba1ba83789042304125301, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937254087a8602465759649378b4a859053681721612113023540, (packedPaletteRows 19 0x4e80271013802ba0454a0122417108a86054241a0296d00a6085300ad6016a80a5015a442d2048890)) [(0x045245826975b3a468a739604768b7a08a3781251612113035240, (packedPaletteRows 19 0x5600ae88094204a0414a02e480b10858824c302e0a17044b8215404a58216c0275405a80a52214890)), (0x4a7257934586029878b530869464ab0a793581621612113023540, (packedPaletteRows 23 0x5700131015420aa08350226804f30078903c422e208f10258601c242e089701496803b00ad6014a80a5015a442d2054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x516303a998b20a56456b7586248b9a7a928b3a4012315823910, exclude, color 0x3268b4b96a245893a52a693b934270195a86ba8015116052430, color 0x852630652b46472549a973180b78048b3879474115123093520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05a945784842799a647896029a605a537816216312113023540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b16094297521738a57578b753698a594298561ba01234014230, (packedPaletteRows 13 0x78804c0135081a82132800882240491a010c08b6014ac0195010a02)) [(0x834260b91b75187366754b7853289a65991a84257902134024130, (packedPaletteRows 16 0x5c043508168117280990104412e1809090a8225405298054b0055403280a92116902)), (0x4b82605317a512763597a498396859a8b61584928b02134024130, (packedPaletteRows 15 0x26200f0117500ba205d082a8217408ba0104411e120d01236803b021d804ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x43a7803248659a63957265a571a8ab782768b65101432012430, exclude, color 0x8397b0658976237bba9271a5646a5b52b13a6a1103152026370, exclude, exclude, color 0x084a175869527904b3456a89823a76805a26446132174025130, exclude, color 0x0562893494172903315a7857a847608a4365265112865024310, color 0x895a94784266431716535768a90657312798657203142032140, color 0x69b85379a9752164534b54865920767136489b7104123023150, color 0x285361096b82a35671389a4938056778a16929a403142721640, exclude, color 0x894603514a539876a574639a7668a91527648a7202134025130, exclude, color 0x7430862b880a355b7950a3a7920567a98b271b5142134241830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x257346a91460837459a7865a79182a0691548293b613225031470, (packedPaletteRows 18 0x3080b4208a0834481a210d102082844052da010c40b6045b00a96016a40b5015a50292114902)) [(0x015644875975938267a9840a37964ba07a28317b2613221031540, (packedPaletteRows 17 0x158029940348092241710458602c11160851014b6805b102d810ac02b5804a902d2810908)), (0x58a38091246203475b7674ab945866ba81267493a613251031250, (packedPaletteRows 15 0x2e402288114209a044500822201104680a4b40298114c02958042901d404e940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x7b123a0488b834574766ab028703a7395726856145216012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x578294156772a9947a6b44ab688a3013a685736012581021540, exclude, color 0x7283a045464635b98907236719861a12579a669015342127540, exclude, color 0x728346463042158bab078a675b5b6a65178a219012341527340, exclude, exclude, exclude, exclude, exclude, color 0x8a549746a130259b4341bb29871a48237859a7b005223138501, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3257904689b8439ba35081724b956ab0668127b91612341025340, (packedPaletteRows 19 0x3e800f00574202a043c901a40551045848441222088b01458093b02158054b00a501524429210e902)) [(0x06825a7414635788157b2650539b6b0a816783249a12334024150, (packedPaletteRows 18 0x2aa00d420a98054482a2215108a8813c242e088f01446805b04218112b0095014a441d2112902)), (0x93527049865a462ba65081734b6a985b67213b891613241035240, (packedPaletteRows 18 0x2740174203a043d00aa480114008823c40aa0a1504478212c04a1820ac0856013ac0294054908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64575021789397a3b1950196740864849b627ba212365045210, exclude, exclude, exclude, color 0x347947835609a68190582256a49086687513916a12341025340, exclude, color 0x8a5470b33864b29958240497a80897219753aab123512015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa235796ab8234892a49b89b3706b78107567486a1612114047230, (packedPaletteRows 15 0x57001740158082a012cc016500724059014c420220870c038244405158206c08)) [(0x3657640957b198023a9520389798b3a0756b78648b12114264530, (packedPaletteRows 12 0x3d0025401a840d408594054480a1203048b8211404a98214a80)), (0x759289a583605493aa681084723a768b07642a696412134021530, (packedPaletteRows 14 0x1f400b4203a042d00a6241310898825c112e0296c40b6084b02195016a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x764934a78b662807ab308ba2a3810657b729418312114024630, exclude, exclude, exclude, exclude, color 0x9a42b5663a1683297b3a3743578a57064257bb7012114045230, exclude, color 0x7982035a583096b461420983968a07565b62a86412134a21530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8213457a5b20a6b4783908567ba3087ab4a8756314125021430, exclude, color 0x4726864a3597086591085727823507695984695312431021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32487a7298540b6577ab198063b5806a556318276512143031240, (packedPaletteRows 12 0xa9804ca0122815110a8812430120916c4096083300a95014a02)) [(0x0829746a14638549a6b8794580276b021a5183765613925021340, (packedPaletteRows 20 0xac011d1022811540219401c9026404912078885c410e180f090b8223c052a0254c1026013aa02d4816a02)), (0x08217a63b4a2834577b4495b8064b90a7357b8915613125021340, (packedPaletteRows 16 0xbc40554022841140878905444262095102282414110a0852c10260152a0214816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x0421883b9465137ba7679016897968396258456213554024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02a7943346485207875965a7692a6065a973256113945021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6247a13849332094aa85596881597065798a1762b703142621340, (packedPaletteRows 13 0xd8082a103ca02a240b09038212c04ad8808c08b6012aa02d480aa02)) [(0xb3618a4b65789247a78145802475b0657519a8629a32163023140, (packedPaletteRows 16 0xbe005e202f00555003a010c90164055120a884044112121104888223302155012a40)), (0x43719827b26680a495612583a649706577a935169503142832140, (packedPaletteRows 16 0x1d0026200e811728088904442222091102b8605c240a0256c40b6045300ad4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x96731148b8740a735268646b950567729638b8b203142521340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x536212694b308a8b51a89a948607566b8a123b8402143931240, exclude, exclude, exclude, color 0x3260345868970b8b65092ab7830756794651897142134524130, exclude, exclude, color 0x8b7024897664750b46549138725936359168ba6012134231570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x143263918455b73756082b7aa5672b86569785149702134024130, (packedPaletteRows 13 0x158084a8055020a4047108886004051a0250c1036045300995012a02)) [(0x48a511592b79436a7b37628076b4a0675b2387196583142032140, (packedPaletteRows 18 0x1310134408a10450216500b24059010c480220930c098244c112e0857012a6084b02098056a80)), (0x98a6435ab6324b57b8ab94704567a067512759365813112026340, (packedPaletteRows 15 0x4e802710138083a8015102282114088a0104412a1205050a80a5404898048a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52b783a973681a36703a682847b3a847a427b46102146025130, exclude, exclude, color 0x29465373ab8237a8bb650b6a94065717ba89259413112026340, exclude, exclude, exclude, exclude, color 0xb4382a4b382595a7ab48017ab40765257a89389512113037240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa47730a9945583a17197258460832b9056765829b912134024130, (packedPaletteRows 10 0x2b1015810ac0425009a204b04866805b102d820cc08)) [(0x3467983b694a019232568b70a61784b0784b9a715a21236014230, (packedPaletteRows 15 0x27000f01154404a013ca02a481312098884c42262091090a8245411220256c10)), (0x86723956a659027435a804918a153a87065b87524a12134021730, (packedPaletteRows 17 0x79006a1035041a810d402a9404c902e20530c098244c11260857012b6805b10118206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x8147a37b3a42914bb89935847b8520769a18756051523023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97b844ab1439026a13025685769a0657a976bb6212143037140, exclude, exclude, exclude, exclude, exclude, color 0x79536467127450951a82453604ba3a96269b7b5014102326103, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8179234b4980356b566087b9349877085a5679145621236014230, (packedPaletteRows 15 0x4600ae84034101a04550092501520228901440aa0855012a6805304298116c02)) [(0x03519746a3576892958410ba687355a094687215b921234014230, (packedPaletteRows 14 0x2b1007440998054a0262113102786044241e0a0f044880a5b40298114c02)), (0x7b323056645a4931a80824965b9a88b0a46871259a1213402b130, (packedPaletteRows 14 0x1f800f9007c403e04170117410ba011c422a180b048a8212b400d810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a150629720874a465385796b59a183b01a328946432416013250, (packedPaletteRows 11 0x5e022a8415410ba042c902e21050c0b6805b041d810ec02)) [(0x0a2b3768925461778a4850698394b690719ba5835641325023140, (packedPaletteRows 14 0x2b80154407a1055042a810340239800c808a090504428213b40098104c02)), (0x0653873ab764b29ab11490582879156074b875369213224045310, (packedPaletteRows 12 0x6a100d041a8111300889044411e1817090a6204b04158114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x654820b4419a65b89735639a18a8b4152ba3878023115034260, exclude, exclude, color 0x126b7944834a697ab38ba71a90829170278b665004896120431, exclude, exclude, color 0x2458371150169a6988257796a39486a78962436041332024150, exclude, color 0x59169ab7859ab67248561a7283864a130826736020331412054, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6722751986034650894658146798a7b5139427a343215012360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37ab14479902a736538930ab21b9606575497812ab52114024530, (packedPaletteRows 15 0x46040f010d4208a083d022e5017202484844142608910148620330421810cc02)) [(0x546a833a4032897156287096b794597ab6987a147b12136024130, (packedPaletteRows 12 0x4e002e2003080b8105c015d0222241110888825c12020885012)), (0x12568a46a97b213536348590a87b607567a65482b932174024130, (packedPaletteRows 13 0x38029a2015022648131408890044126091304498215b1011820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x503b7446657298a48915069a8386a7327a986a7101234134250, exclude, exclude, exclude, color 0xa347727995281b8b59a341b583560748952abb1032114047230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x698248ba3b9a94b06165208351543980657b62397513241012640, (packedPaletteRows 12 0xac20551026840b40839404480aa1815050a82454112a0857012)) [(0x547ba952b6530298419b64809198b4a0657263b58312331016240, (packedPaletteRows 16 0x7d0056401701155004a1035041e600f28079203c80aa2415110a8825440ae1207048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x472a98387950a743a95016759826368a96a2865132145021340, exclude, exclude, color 0x483283529774b3b79102ab975a46a2879a75856013549012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5623049978268b73b6a04a8b1159860748b12a67b31234014230, (packedPaletteRows 9 0x15a009c402d1016840b4105a0134a02e2413090)) [(0xb59a203818b8493176b74285907ab065737459aba913214042310, (packedPaletteRows 8 0xbc802d080a600510828814412220891042)), (0x8572a7381560a431b4652470a6968b978368a25b6b13214042310, (packedPaletteRows 11 0x46200308155005a083ca01e4055120a8845441260901044))] [reject 0, reject 0, exclude, exclude, exclude, color 0x13b7906aa94495364b7845274b2817658327956023519012340, exclude, color 0x842774835662503659056436970a875378192b9112314024860, exclude, exclude, exclude, color 0x2736945157a092166ab468397456b74a3b275b701321a035210, exclude, color 0x284a842a79915476550a78669a16799176a8236054218012450, exclude, color 0x59a30498467a8365a461790156069aa967215b8231234014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a1638b2935245706b6954896517386a072485164971234018230, (packedPaletteRows 6 0xea015420aa045500a6500b014)) [(0x0ba3387427b19870464549a5749ba9ab085a923b5621382012340, (packedPaletteRows 8 0xad000d101a840324038900c14060903042)), (0x04a92638b743a97461658790537ab608b728b91a9b14231012430, (packedPaletteRows 11 0x2e02168109402298054a00a22051083860442416090d014))] [reject 0, reject 0, exclude, color 0x362790437584ab82a978697498a6ba187629356012341013240, exclude, exclude, exclude, exclude, color 0x0737694985435807a67586229a3685b04269765112491021430, color 0x2673724498801b56a86902ab5a8498185693756341752012340, exclude, exclude, exclude, color 0x6538762457a1437892865817499a601236587a9043215012340, color 0x0975a4636423a517b898b1064139408a5b846ab121532026530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74240925958167467a8a54b0b86195b8731a7829ab32113035240, (packedPaletteRows 11 0x6401f100f8084a104504128105280689004412e0907012)) [(0x023478651684623ba459702aa7b156b08954738682135120a7310, (packedPaletteRows 11 0x56020a840540299013c412620490c048282412120893042)), (0x03578493b89486768a7a4059a56b1970621765381623112025340, (packedPaletteRows 10 0x2f1015408b940249022211110448605c24120905012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89a537814934172b4a4b94759a5607b9175827b021332025140, exclude, color 0xab487262b9a66497054a99471b5b76316752816032113035240, exclude, exclude, exclude, color 0x942b3a3b3691b7a28607487b2a0675641a7b976101234942130, exclude, exclude, exclude, exclude, color 0x0aba975364189a45497a047569b076217653816323112025340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b6839a2b5410684658a5b637698b27909b8a4720503415312460, (packedPaletteRows 11 0xe020700574207a041c420a208710258602c10a20293012)) [(0x804028347a21695b46538490719b4107669325879b75213513240, (packedPaletteRows 15 0x46202b08118086c0155102e840d402a92054500a24150c0a82854122a0895042)), (0x0a982357b36145a68a42789081b791076732a685ba45312512340, (packedPaletteRows 7 0x6801a8415410aa044cc01e4049090))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5369aa632a873b456871997a267905129b75a8b013221051360, exclude, exclude, exclude, exclude, color 0x07657498452769aa964304728b2065328461bb5131b23093170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x78259349a967a5803467201856a3759067a8a4276511432012430,
    color 0x32457805996a1a245a871a638749768a578132696502341013240,
    color 0x8492302a574663a483769018a5729a7025a813966511548012340,
    color 0x59312a0767458a73625861483a859695747682158901234014230,
    color 0x2a854301756062154476a687895a3749063489a29711332028450,
    color 0x9473a06184682936a5208457719a6890653627a9a512314024310,
    color 0x0a48975458323856a63a3129409a734709a29a784615172021530,
    color 0x1769a837a983016a4456258967679258a82a35945403214012360,
    color 0x023897934a1564208a68718a6945735a098176326512746021340,
    color 0x74021470a956329873955a8086594065798372a65a12143831240,
    color 0x9238758aa6501796254017857864330a6549628a6a12431034270,
    color 0x735602181a990178a6239058a4856075658629379641243732140,
    color 0x5836429797430651a67a04536779a82a0498469a2a11223058170,
    color 0x839071492a84029a7653807a476a8057616258399562143a31240,
    color 0x091986574276a955713584606a32840177248a39a813225034160,
    color 0xa35932268409a676a5714098586930756947582a8712134041230,
    color 0x435280963787a81399570542a6297a5650787429a611234014830,
    color 0x342647a5a9780912478998306aa87065752783616511243013240,
    color 0x096a487276534875a8592630974a150672561398a311243012540,
    color 0x4a83a09597a12396573978406853a0275751248a5621664014230,
    color 0x0447158976aa124a94835096286a95607921578a6931223035140,
    color 0x0954763688341256599a3570758a64076a267394281122304a150,
    color 0x8956037828a642915a3640a973376a87506472a89512114047230,
    color 0x39476521786a4820584a907843647079623589615612153031240,
    color 0x4816053284520579397a149839a8656a0a2987156a71234014230,
    color 0x72a83704569856a46513a274845a169382a168759501402312603,
    color 0x48a22a9763915045a870365895716047a83645a26716213032410,
    color 0x14967158aa235893a983257067534427a2587a167901648046130,
    color 0x460234549351a972561078a6a39787a0997815246981236014230,
    color 0x3779a4482806927a850a93549548a605823586175612361013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2084] treecertify1156_2084 (by decide +kernel)

private def treecertify1156_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x076574532b365497941b1ba0a396b28035732a748921461012560, (packedPaletteRows 13 0x158087a103d0216500b202488434302a0913024380953082d2410904)) [(0x08667a52b937453bb459574013b8a4806732346b3921112072650, (packedPaletteRows 21 0x15900bc1055402288114208a084500aa600d280a8905444062115104a8814c301e091702466105b022d600a908)), (0x086b7152aa44730b934673b664a38389ab02b67a5921182082140, (packedPaletteRows 14 0x2f40134208a010cc012280312048283c0515a014c0855802a4811210a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x5263760488a76a473954839a4193816a9a42719021312072650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x526810396b827a497b48093a4507698a756a989421152056140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a842b668a08b73b93472635aab78596ab427a85601412012430, (packedPaletteRows 10 0xf400f8103c040d021e120105098223c0515840ec08)) [(0x3748228568403a75b914159a78a7b36945b4a7625601231012430, (packedPaletteRows 14 0xf1017820ac043d081a5011202b89014421a120105098222b042d8116a80)), (0x413827a197b6b738ba690972a43b96aa91b249b85601234042130, (packedPaletteRows 14 0x234009820898034901e240f10878813430020a0d04456102b0415810aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x019839a25865704ba28324596463a890689ba45261315013820, exclude, exclude, exclude, exclude, exclude, color 0x01372b665436507a94775899b7388b6a48b5656241231012430, exclude, color 0x423b59167a87318ba9075243958b795aa427b56021134042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x045586a983496a75b4982680a4718174053a72593921216012580, (packedPaletteRows 12 0xbc105d0812810940268903440a6181304898225c092d8206a80)) [(0x793b60684b565397358429b53851b187a60a42378a21219012650, (packedPaletteRows 16 0x7e003e8013100f8209a104d00ae6009280a90104502a20490c048481c092a024ca80)), (0x0459878353629468641b163470863a7058937b98b921221017540, (packedPaletteRows 11 0x560112810f300594054412a088d024a80a2b08298214a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x07596345a4783a51367710883748605959b8429621221014570, exclude, exclude, exclude, exclude, color 0x04528b6a455ab07638469b4918179650b695779821214012580, exclude, exclude, exclude, color 0x37490ab6b3687982320378bab38a40791876a56412162021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08375644398959427254063694a68057856b919712112026840, color 0x0796523a427355416153a8064aa809347a39639821621018720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0128b2796733a649b45a7950a93b79a0b764b76a5631412012430, (packedPaletteRows 11 0x46800681113008940449012404510298122b08218116a80)) [(0x2137b3a267407843a845958bb587a84b57a4b5825601231012430, (packedPaletteRows 16 0xac10160206840341069403c808e210d0c068484c1402089301498094b080d8112a80)), (0x2138737b645084a3ab487b86ba267984b624625a5601a31012430, (packedPaletteRows 16 0x2c404e01068403410694044808e21131047848041126048f01478092b080d810aa80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x6a7042473b508547159481686a9517605368780132223163540, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01287a448aa928647b620398656504a87435a56231351013420, color 0x8435196ab40752765928464718058647159767a302132821530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0732414637882b0945986327a58965974606978bb621113053420, (packedPaletteRows 10 0x2b010f4207a040c422a090b044580a53042d8108a80)) [(0x0b3a41459786a902452863a786795597460397857521113063420, (packedPaletteRows 16 0xbe0056802ea017440ba101504228117402a98034902a404310898484412218208a80)), (0x06394785372826044528935ba6715594760b47961521113063420, (packedPaletteRows 15 0x56022a8117402994044902e404f110a8845c40a21811048882253042d8114a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x38654276691470a4503a4a71850548677983598112223053610, exclude, exclude, exclude, color 0x563a88739589247452673a01429a75647a65890021113463520, exclude, exclude, color 0x523969537a6284574832989167187560a74866a021413013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0274153b87ba049362564ab334a866872a0a5642b921115065730, (packedPaletteRows 10 0x26840540879204c4806210f0c058484c091d8414c08)) [(0x0573250aa74038948686975b63b19489620b24831921115645270, (packedPaletteRows 12 0x5a013c902e4045140b8813c302a120f048480a3b08298206c08)), (0x0674158b3a234b5392963085b45a928907b8a9377921116068250, (packedPaletteRows 15 0x5e021a880d420ba043500aa480920218845430261215050a8223b402d8408c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x056a7894b25093475953ab783a1683907936819221117038250, exclude, color 0x0198839636749a4867a809327a7a0896476a956221431012430, exclude, exclude, exclude, exclude, color 0x0357a2ab609146b927384b925378259048b9a56831154042130, exclude, exclude, color 0x03824a963748997655680a85367905824857956121431012430, exclude, exclude, color 0x847584169259b71215467369b4a2906858b7969003135238042, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31892569703a78b74a70a856a29358b0469478925641231012430, (packedPaletteRows 12 0x3c40560206840341069404c902e2411024780a4308298210c08)) [(0x21793268506ab7a59779b6a5ba5988ba9604ab525641412012430, (packedPaletteRows 16 0x2c401d4006810d280990104500e24071103884444122048f01478091b080d8206c08)), (0x0436168ab3a875785995203ba7b34248067b7a585621145042130, (packedPaletteRows 15 0x4e0426820940269401c901a4043120a8845c40a61213050980a4c048d8412c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x482b1527549b6a5397092a339ba5874b9746556031182042130, color 0xa2740181b6854b5a73489a065460a78579a8b9b132312023710, exclude, exclude, color 0x095b2a8a685a624398b208b1645407966b98a4a132312093510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0383568b973a9141b709697b657490b5296b856421231012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a58658073640239946a3679a8b16274a808937b1921119427560, (packedPaletteRows 11 0x1d042a804b28059202c80ae21090c0482824120a0485014)) [(0x04a8358784595467739426b09a51b67b024b72981921119028750, (packedPaletteRows 13 0x15a003a8025008e6015280a9011c500e220710838821c408a0a0d024)), (0x0ab71586645534a79357364b8073b2806458b34a492112a028170, (packedPaletteRows 11 0x5e80268403300b940448086240709058241411260487014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02815744357a6746856409263437602aa569389921119025740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x018742767836943594abba2039857250b69ab9875631451012430, (packedPaletteRows 10 0x1a880342089205480a6240910268605c241a0a0d048)) [(0x46372358a859340789b4076515968b09658786a95621412012430, (packedPaletteRows 13 0x15880bc02350806810f40239404c902e2085102986054242e0897014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x319747a495046376895a06553a8069477549b56221a31012430, color 0x39874826844a59319b57ba536820b789749a556021531012430, exclude, color 0x01738564724b594673ab6a57b88947506b43756221381013420, exclude, exclude, exclude, color 0x03746683458a7a983709313a8685701a27a5856921452012430, exclude, exclude, exclude, exclude, color 0x082866793475a146a9028a523649208728a4656731551012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0826346863a5742945983a70b597617086575b96a921413013420, (packedPaletteRows 11 0x5e0222811140229402c901e405710838812c302e0913014)) [(0x075429389a7a694545b38a208517217086535ab96821413013420, (packedPaletteRows 10 0x2f020f4407a083d008a6017090b82854122a0897014)), (0x0794a3623756584a45268790851b2180765b96835921413013420, (packedPaletteRows 16 0xac8055401e810f40299804c902e4055120a88854422a2095102686014241a0917012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x372043897564845895267a51691875606879356021413913420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08922863737409a81b19678bb73567a984049b625641231012430, (packedPaletteRows 9 0x17808aa10450222804d28038a054480a210f024)) [(0x08752a68b3467aab1519607bb256997b08a4b2955631231012430, (packedPaletteRows 12 0xac1045102a84114108a04450092404511048811c300e0913024)), (0x082716a9149503b4a892456b3852a75a69062ab75631b34042130, (packedPaletteRows 13 0x15880bc10451022820d40229400c48262203104a8483c111e0493012))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x41853728984b3935a7b95b9387a049b879b5256021712012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x933822ab265185a021587758baa708436a53b56441661013420, exclude, color 0x082b5694a03a4674875a6375a82965806a58256131134042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x412658097379a36873549a3265a98378567274a85601412012430,
    color 0x6a73a528678567041549031495457403867934a88921221013650,
    color 0x493653067a82a427825a7293291861a5968789465601413013420,
    color 0x21478478395054a86a350629a3967950648826975631712012430,
    color 0x04884a653756709a1813749552a74652870326987921321013640,
    color 0x462790589858349753870793263a715a640984651521112062430,
    color 0x0182592a3a7643097438a793859376827508a9725641661012430,
    color 0x014278a479649a539a67837950256a507466852a5631219012430,
    color 0x073a754839298534149a81708a267420a796a4755621531012430,
    color 0x0a7983576934826741123a807a685350a86896475621451013420,
    color 0x26874723a38957953430785a891a31a587945a925601412012430,
    color 0x792416395370485a458a8a709239687607924546a821135026130,
    color 0x07a52739697258a4181890a6925a7836075386475641421013420,
    color 0x0858439aa93586a41717a2503965a620789729685621431012430,
    color 0x237902736a6735654a0457288a9649850764859a5611132042130,
    color 0x57891053a477a4636349023798368a94a80766459821112025430,
    color 0x08a74372295864a36419159870a577209869a8625631431012430,
    color 0x097a23696823784a94a82075a587687506a456a95611431012430,
    color 0x394724737a562a0858805a6992a570895a7a49635611321013420,
    color 0x02832a97654a029715195678a87367489603694a5641321013420,
    color 0x05749883a49376a73418a3703286a6a0852962a55621461012430,
    color 0x68722398349435081745a51679897a64792924785601531012430,
    color 0x4783601296579651a8572438a089305a867367455a12214034610,
    color 0x2569943a7a53470817a615968372548795aa94875601631012430,
    color 0x365367987a20a62854a0234985417980567487a5142111a053620,
    color 0x57a425195938a648930387a4794618605a9367456a12213087210,
    color 0x73145aa252463885143a6245472899617a85a2906901073870146,
    color 0x6903783877894a971a10a293a23968a504724a685641261012430,
    color 0x89035232567498a716158a70982737085422a7495641936012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2114] treecertify1156_2114 (by decide +kernel)

private def treecertify1156_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x18a6023474350419783a0657b71983058952a834a926712562310, (packedPaletteRows 16 0xbc045d0226804d202b8842c3016091301246805b08298116c02b5805a80ad2416902)) [(0x180432a37b89b01464ab0657a51485038372a8547b26712562310, (packedPaletteRows 20 0x8e004d1022841728099204c5026181305098241c10960492d0046104b02258052b0095014a48252110902)), (0x34b1a68199452b3aa587075684ab124687253a84b610325024310, (packedPaletteRows 16 0x3c103e009aa00d300790104441a210d10258603c10aa0492c2096044b00a1600e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1463b308a4715486a850576b821a488792634542203167b2310, exclude, exclude, color 0x32879a6346694284504855279b9467b61857385110321073620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb849a3279b7b04a36495624ab96087579a1348a015321561320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237a89b583414739ba240567b27b5a856744ab696410132025130, (packedPaletteRows 15 0x4d400e8113300a9400c9026240111098844c412212170249610330425810ca80)) [(0x5281303536776a94894ab2985347ab896baa59276410162025130, (packedPaletteRows 15 0x5e0417010f4402a105d0406480f140088824422e121705088125c049d8116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x852a70797ab3684394b13648968396874987a64210124021530, exclude, exclude, color 0x2b883964564ba592307354216ab568a945a86a4310112026830, exclude, exclude, exclude, exclude, exclude, color 0x4387a765691982a926305497369a8775a85468a210114045230, exclude, exclude, exclude, color 0x34274355946a8738576019862786959a47645a6120231019430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37498063a9728a4367381a2759456b9a88291a765610142021340, (packedPaletteRows 11 0x1e009e8101110b88234092e0296c20a6085b00a1500aa02)) [(0x31228a8669406975457370428b9b8b0898795b365641317012340, (packedPaletteRows 19 0x1e802aa0034081a0154c00a5005202a8a054482a2215104a8813c242e048ac20a6081300a95014a02)), (0x2789a065a4734879679815b982456ba568921b575610142021340, (packedPaletteRows 15 0x16080e880f40839201c500222070c0a8481c10ae0486c20b6081b008d5006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x431b60976a369b79b86274a90578a6897234ba8123214042310, color 0x063a75899a69ba83276640b4568b491b2873a79215152021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2798047a4b32a8963abba8446573868ab156256110552021340, color 0xb9430896a19a56445350798752a461824a31658110328623490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32bb847994571356a7480684695a8165781a73b55620312012340, (packedPaletteRows 13 0x78202a0124c02e500910878604c241e0915024b6102b02298048a80)) [(0x72b83459a543ab89ba870684614a51657987a3155620312012340, (packedPaletteRows 14 0x1f400f8807c044e008a8049120a84834122e049301296100b022d8048a80)), (0x321b9a46457795369a5b068484a7b15676b739155620312012340, (packedPaletteRows 17 0x78208c0445020a805530049405450222115104a8814412260490c2016043b009d5010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x792480498676319a935a431784564714867a96a230112027530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x897534673408726ab39418352b846b794579b29101223015780, color 0x124705965476a8931a6b9729459a5448a172556330126024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x823143b76297486a45076985597a2a5649ba6213ba10123043170, (packedPaletteRows 14 0x23800d8805c044600a6804111078604c10aa049501466084b02155008a02)) [(0x83615046a396b458459483bab2a8927655b2a9167a10123023140, (packedPaletteRows 15 0x46802702118029a081d008222171086860341226028ec1066043b0095500ea02)), (0x524683b48a919a824503a94b9b8a47265b231658a910123053140, (packedPaletteRows 15 0x2e80170105408694034902e404111078823c091e028cc1066043b009d500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x374a7265654a94845698b892a550671a3897598012123073140, color 0x276870838661427453975a52493968593b6849b110421053670, exclude, color 0x451956778b2a805ab6045913a84b0867b327886123231034250, exclude, exclude, exclude, color 0x36a744889679445283956951625760178235aa6021213013740, exclude, exclude, exclude, color 0x435876a4187929a09268372645856aa39186456210159034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26954a36374847b59457037961b618215a87b2a4ab10223013560, (packedPaletteRows 12 0x6a2035082248011104884244122181104218125340158412c08)) [(0x6345ba9679415738958103a8698274a256446725a710123024180, (packedPaletteRows 18 0x2f200d808ba801d080e805730059405c502e2401110b8845c412e204f090981243082d8204c08)), (0x465519467648973b37ba0a7532ab271285b9ab46b120113026470, (packedPaletteRows 17 0x78208a201d081a810b280592004440620510c0882844122208450249809430821820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x086435a3687350a8149275695a2858a029618a9174231012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a950746391738b529738ab24178b12842b345a96a20513014570, (packedPaletteRows 16 0x4c044600aa841540859205c480222130c078484c122e0488d006610330419810cc02)) [(0x21a56328940375396b08547ab58a67056a7b95828b41312712340, (packedPaletteRows 13 0xd9000c082510068103402698054809a20530c0984824121e048cc20)), (0x512623ab948a6b36790854a9ba4857056a9685328041312912340, (packedPaletteRows 10 0x2f01014101a040d009e2081050780a3b082d8216c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2437796a82943698301a8954569a56386a5b256150b42021340, exclude, exclude, color 0x2189a587471b9724063588197a3069a43692756635214043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47516a1b7487a380b9a638617a69283984b2798220413036210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0133892b5689a447537240abb9a65ab9895ba2365641612012340, (packedPaletteRows 17 0xf4101a040d008e500d24088903c4422211110278483c142a048f01478093b08098214c08)) [(0x2034366a7b59a4a48517285675b13547081467299608132a21430, (packedPaletteRows 14 0xb04014407a045c90224057140b8605c141e0917042a8124b081d8212c08))] [color 0xb0a3869823b7416928450a1736985476426ab98150231715230, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3924bb4aa73456ba32947801759b567a1b29556051312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7353889760452540896a72ab98b2644621b939b101523613580, exclude, color 0x53a38b4705a2b9487435994178765019b582ab0021213813240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60a2385b9b5b389614624580a189a64547626a797a10231415230, (packedPaletteRows 10 0xf2017440994054900e2109090b8285c120a0849012)) [(0x2b67948b459795a68b723950841865b0657a27865631213013240, (packedPaletteRows 14 0x2e820340849405480a6240711098844c4126204f0c038483c12220495012)), (0x2a75038bb483b49a1645470291893a75476927586b10231912530, (packedPaletteRows 9 0x5808aa10550402600f28038605c24220909012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x948475928795aa374608294751a806571a87556321312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5929b83a0452b2467409857165487056b8593a8371213013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x826b098a7341473b349792b48a4b9b687a7392865610a12012340, (packedPaletteRows 9 0x11a00ac0134a01a480111098480c108e0493014)) [(0x215a89249b64635a37b605ab49ba77056a6593b26841312012340, (packedPaletteRows 15 0x16200f04018108a800d00a2600b28088a0444822221110878824440820a0f014)), (0x2090692bba84b6353764ab8740859705616538725841312712340, (packedPaletteRows 13 0x58803c10550406805328049204c80aa220d108a82844122a0295012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x176203a5786982589389457a75967a89572a656440213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47991b8b8359b7a54a380568a123673a7452967120425023410, color 0x295ab28b94b6737644087a989a7056169a5825a041312712340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96362795b3aab9368a4b0657415a81438753b8145b20712012360, (packedPaletteRows 14 0x2710118204c044e00aa880d4206a043c80822205102b8485414120915042)) [(0x514723a994b6b0573a4b8459b65747056ab756320901312612340, (packedPaletteRows 13 0x59002a800d0206805520288883430221211050a8213c091e0291012)), (0x2a839b24b7669a343a8708ab481577056156ba825641312012340, (packedPaletteRows 14 0x272005880aa044cc022500d14098904c44262113104988104141a090f014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9575380bb7681a4245036945a176b126724b37686b20314813250, (packedPaletteRows 11 0x4e802710138089c012d021e4805202388444302e1211048)) [(0x8975063aba66ab254553b971a25491b643b6174a2410223013650, (packedPaletteRows 9 0xfa008c8046202302118088c014d009e4801110)), (0x5b6a237974b945b845085a923b68a14678194673a720312013450, (packedPaletteRows 11 0x368017100b808ba0845009a500d240890104440a2053048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x46852a5376b974a3b3408a7b9256479ba4756b2110221016530, exclude, exclude, exclude, color 0x358964717698415456a938078296652463871a5012321023490, exclude, exclude, color 0x93673a88b4b819a06b492a86b34657214976a7a120132024130, exclude, exclude, exclude, exclude, color 0x753083a406237952574b16b479a930463b25ab911426506a310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4727386a9a9425b86a03498691a48165782367155650213013240, (packedPaletteRows 13 0x98804c104e021e880f4207a044500aa4817120088854142a0857024)) [(0x2a4693b586b95a3a86085b94571a87056196b8328b41312012340, (packedPaletteRows 14 0xb10078200c0855042a804928098904c421e208d0c0082834121e048f014)), (0x8a6523b28089b63b9790265449b8a706b176b9585641312012340, (packedPaletteRows 7 0x1e082a84154101a011440a6120f014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x936291641875ab4736054b4719a79b4ba563987250213036210, exclude, exclude, exclude, color 0x8932584753936476405785784116597159862a9020312612340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x531a40278786a94529856359a87469a478a973244610213013250,
    shareMany (0x843b7345979a947ba2b11805157a356479a2581b6b20132025430, (packedPaletteRows 7 0x46802310118208c045508128057300)) [(0x495a20739365a8248915a8b9734a6564721768956810231017230, (packedPaletteRows 12 0xbe002680132017880bc105e021300574209a045d00aa5015202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x7688521a397029483a190756a24754068963a8145413521067320 (packedPaletteRows 19 0x5f002f4017900bc105e021f0057500ba205d081a8113402b9805c902e4057140b8905c422e2097102),
    color 0x35842a5704647267197108569a345864a29681340610231a38250,
    color 0x5379136564a826932a87024a577854aa8469a7484610132025130,
    color 0x7a44692a5a73687493582074891895a6582193566501312012340,
    color 0x273576548a942a83a94301a9474659a8538917626510162021340,
    color 0x4a96315736872985257323948749a56479a854161800112026530,
    color 0x8a29a53446874189450379a65786a27653167a286910123023140,
    color 0x425631781641577894028954596a8965a8a49526a730312026310,
    color 0x3a6502769a4537468143679a317918245a8859a42410223019570,
    color 0x7129034665298a245930a745a86579a768a372695641813013240,
    color 0x93450276a1a7385728489a627184689a7a6145936320513014520,
    color 0x374a52a7505389698320974a18a9490788219a655641312012340,
    color 0x245a09849833796583a2a763487135a476567a296510218014230,
    color 0x20439526a47640a8879308a457a797056367a8525911312812340,
    color 0x85204a093940453a51a82756a3869659074962189617231712430,
    color 0x7931038958a4a65754845a696a27821679248613a610324023150,
    color 0x0a678249735a6428759483a041675a0673592a765619213013240,
    color 0x02949727536a5868a38a924075184a0571378a955641312012340,
    color 0x8903582975624579a614376081627a84659573649410321a13520,
    color 0x288702a37a434918957864972554659a8493567aa610612052310,
    color 0x9a67823a35245308a98574a918276793823186755601615012340,
    color 0x345a0769a876842954431a577298a856926713589510223013640,
    color 0xa54a03956273455487976841724696a95362718a8910321026340,
    color 0x71424865a2a954a867043986975a816578a962155630213013240,
    color 0x913704437538a6695816825782a59a97028456197504231612430,
    color 0xa632596380756928949087545918a70561562a838741213013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2116] treecertify1156_2116 (by decide +kernel)

private def treecertify1156_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a9684329542850aba56065794830a648867a1b41521117079320, (packedPaletteRows 17 0x99007c105d082a82154086940149012281712038221c090da012c0235801a482d2086902)) [(0x749963082a5b3a492a5b0657829546098687b1541521117076320, (packedPaletteRows 17 0x79007c105d1012840940839804c808e240710438815c302e0a17044a6104b008d4054920)), (0x6452ba7397a324095ab20658b96804a671978b549421115087320, (packedPaletteRows 19 0x368023008d802aa80250812810f280392054442a210310238601c110e0851024368043081d6006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0462879563a15609942a35a428a73876450587a9b912119087620, (packedPaletteRows 12 0x3a08250212804530078881c1422048701438093308298206a80)) [(0x0b6782a46413590b8349a51b9859317645093ba4491222a051680, (packedPaletteRows 15 0x5f002b0211420ba043cc01a5007240790144480e181509038281c11198410a80)), (0x9b88a3262b30679463481430955a440b85aa9b3775121290a1820, (packedPaletteRows 12 0x6c105d102e84174105a0444a0224047108388254109a048ec20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32a5b03b7990a796540392bab705874664a5791126112762530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0798113424306843b7513985a9364590ab69449621227087610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x54628074b7a78b353956a025949b810478319a6b6421316012350, (packedPaletteRows 18 0x174017880ac08550412810940229403c900a4053108a8283c10aa0291012961033041d5006a02)) [(0x07695248b8738405593b47569b8971740a21b9686431216012350, (packedPaletteRows 19 0x5e202b004f4207a0114c00e4815202589014440a2115102386024240e084901266105304295004a02)), (0x7124929598b07835358b8a547b5b7ba79ab378926401412012350, (packedPaletteRows 13 0x78201a01249012405510208281c0922028cc2066081b008d500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5322817193a6796ba708b29a768b7ab75a23664031615052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1649843b357524962675784bb580968458295176ab03132021930, (packedPaletteRows 11 0xe801a81132804884244082088f014761023009d5014a02)) [(0x0a32754b793965083ab68564b7a183740461873b6421216012350, (packedPaletteRows 14 0x268811410aa014c900a405314058902c421e121305098224c10ad8412a80)), (0x4a5378b66949780373490985b8720468718295465612125021430, (packedPaletteRows 13 0x15c00aa8055102a8415410aa0455008e600320298221b081d500ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x943352a4b6580a719689789b043685b6798435a112227073410, exclude, color 0x31a459a9688593478b554aba287048b2836a964201316012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x718952766a10685945a039713a85307688697a45b912224043610, (packedPaletteRows 10 0x12840340838841440aa0a1501446085b00955016a02)) [(0x81497538b35081764569701a7963a9568a56b2432612224043510, (packedPaletteRows 14 0x2310118021a045500a6501324099015440ae1817090082223040d500ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x328659a5a70796845904762763956aa61354887121314043520, exclude, color 0xa63400557224a79b962409a405864774b615a1b321113763520, color 0x56470353ba019ba9a2086a5406874512b69a448213132965130, exclude, exclude, exclude, color 0x369882465046945a53482847903a6776a31891a021115253640, exclude, exclude, color 0x038449639bb8106957385ab865b9a028a954656112423023410, exclude, color 0xa25b2a9978a51453467a97831507688376b4160016324143520, color 0x608535479a60b462397a575b0784563829574b9121312463810, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2b957839668a07846327318915b4865907ba265613152021430, (packedPaletteRows 13 0x15c009a8055082a821540899801ca02e481310848824c40920884c20)) [(0x0728356bb9394705a498273168157489670684295613152021430, (packedPaletteRows 13 0x17880ac1055081e805128099201c482e1817090a8125340098414c10)), (0x478530b69640a728b9582b945664a175960a175885212130147b0, (packedPaletteRows 13 0x79004c021d401e840d40899401c500e2407110388154048d8406c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b537a6154783735b8630746749850a2a8159ba221613026570, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b7520a66827599584a4397046b09847616547387a21113036520, (packedPaletteRows 19 0x5f000f04174409a105d04128117402892014480a2205108188144302a1215050a80a5404a18408c10)) [(0x81b42a68909b34394572a0b5589b04a69a329b646451312012350, (packedPaletteRows 17 0x118207c08460123004f4105a040d00aa404f11078483c142e048f014780933401d840ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4733a687b059846a93b980539a720478618245b75612125021430, (packedPaletteRows 14 0x138009820bc083d082e8207280a8a05444262115104a8815c05060256c20)) [(0x71962b92b0735438698b40764a8a06b79b3897a25641312012340, (packedPaletteRows 15 0x56010aa003402694034808e241510498604424220a15024880a2b0815820ac02)), (0x8126299570483b378b79b045476a07968b3695725641312012340, (packedPaletteRows 14 0x2310158048c010d009a500d240b90154412a0895024a80a5308298214c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4358138686b09754b7649a701664970a834a42382912221071360, (packedPaletteRows 11 0x2e802f041742059402c80ae2413090a8215c09260293012)) [(0x9650b48335b09754865a237986ab647089b791341b21112472560, (packedPaletteRows 12 0x9c40460802881540859015c502e2405110b8811424020a09024)), (0x215963988b43ab09a6840a425646570a85993b48b451312012360, (packedPaletteRows 8 0x2c403e011a600b24078823c111e048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06a77142847802ab546839585a5b867096b42b4132213063710, exclude, exclude, color 0x96385b98470a67947831230685508b677b659b6213251012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03745ab9466397b13698150ab3260483516a4b9721125025670, exclude, exclude, color 0x0486a9437954aa3471560833a82730846718a89521126026750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x029338524786840bb57487a979619b780a21593b564131a012340, (packedPaletteRows 15 0x5e082b004d440ba1015022a805328069201c482a204d0c0682834111a0851012)) [(0x0a4238599768674a659a2750b8619037873182565641215012340, (packedPaletteRows 10 0xea0154087a011cc0125007120b884443026120d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x067385447a37b96a596809a92a90871289b5656241315012340, exclude, color 0x064381917679803a5b796985396540827534b56241217042310, exclude, color 0x25674a3198497b38772584658615ab3825b6aa5001342162340, color 0x724928685b048396374b07546710578681a6256391312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b773693988a546452478b068a580763a5361291621112023540, (packedPaletteRows 13 0x17a00ac014d1026811730039405c902a404f12078843c40a20855012)) [(0x0529978365ba460245736295b7a18476034176988b21315013420, (packedPaletteRows 14 0x1b1013500aa205d0216805524098904c422620950c0784854142a0895042)), (0x09a56ba4b7684b7a4523b8407693805675a871261621112023540, (packedPaletteRows 8 0x9a204d041e810b402892034500e20910c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68383729742b96a45a92756a1095647916843a4021317013820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba97046ab28675789286597b46519836034b86925231412014370, (packedPaletteRows 12 0xbc105e010a880f420aa0855022a8053280390104500a1811090)) [(0x93a563529078a38b51b729a54651a8b90238749174014421b2350, (packedPaletteRows 12 0x8c101d082e820d300092054809a280d120688834410a2057012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x73599362786758651526946518a3972378491b4001442182350, exclude, exclude, exclude, exclude, color 0x0197564a84397a8674276505560a3835824697a231214082310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x420378950a8548696387291756415a798967a3257a01342125340,
    color 0x394491286570a3768a6505a8579a8047676283946721312042310,
    color 0x05a2631479468098724739a571a846750638a542a512213083610,
    color 0x5273a3a9a980457378649180468966059a74568a4612124021530,
    color 0x2184972395a73856367980547a56aa986a3978426401412012350,
    color 0x0637a5485799760a3496a61985589745041852372812223031460,
    color 0x217345879a659a38836962744566047a97941268a801352012350,
    color 0x263a6528587784024530794694709456887953a14a11123063520,
    color 0x258767316592a8839a10a9744653489769a78632a901152026350,
    color 0x87272439a38346096598091a75456907a38a85765611642012340,
    color 0x748990635a438986a1039a65357a45097217a4686512126024130,
    color 0x08342a4884790639a592674579617386065129a856a1215012340,
    color 0x012539a8778a03976449a8255763a79568659a476421418052310,
    color 0x48877506693a20352a7802498756493a8566419a1031112524370,
    color 0x4557108298a369456a3703a967579a05882746a5a621413038410,
    color 0x4295163aa838470963789512564307a18278693a7a01542125340,
    color 0x52871309a96095478a6a5742465968a70247a6397031112426350,
    color 0x83751076943495a25309487656436a045678a5324a21112028390,
    color 0x84230a15776953a7980952646a74a903792746a85631215042310,
    color 0x05964013a9858a96749687321036528a739748366312451271450,
    color 0x1274387a8394360795462a89456545987a7932865601612012340,
    color 0x931831644972458382752a59659560748a489761750a132021430,
    color 0x43a589679866a1055470853457a073861361827a2412224013650,
    color 0x457850a390617364183691a4a398749a093762a52912225065710,
    color 0x94212a658a875943a6187923768894670375914a5602153031420,
    color 0x82304aa9447965973505a7326517480a928659a15613162021430,
    color 0x2a6079a54063a73784792864852185960921638a5641317012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2120] treecertify1156_2120 (by decide +kernel)

private def treecertify1156_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8721358995b39564a7b4b437463a7097856254b96410182021530, (packedPaletteRows 15 0x46202b0411808aa103d00ae220110438601410aa049701428091308198106a80)) [(0x93a1868445a0453b26757b06a3698507648826a4b712132021530, (packedPaletteRows 10 0x278013a004c404e0827009510878483c04a98410a80)), (0x50847346739b3098267596041498660754882b75a912132521730, (packedPaletteRows 15 0x2e2017011744049202480ae2807108b8605c122e089301498094308298114a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x7b34907a4884157a527893584908634559ba49b120132a32170, exclude, exclude, exclude, color 0x954043650285487a91076a29872a0658785a468313124721530, color 0x1353098424713a92379465769a0675484869a64820152a58130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9187462bb284368a3564a4578a795017621a57b85630512012340, (packedPaletteRows 18 0x27800fa009c404e08270043408792054441a210d10248605c24120915014280943081d8108a80)) [(0x3187495b652873ab4a632478b19640176a7268955620315012340, (packedPaletteRows 18 0x2f0107802ba040d00a6600f2808920548092241311068604412220895012861043022d8048a80))] [color 0x28516433460a4577869b71591378a6484289656703125021430, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x278959a697048a65b0482b4a765746412865787103112642530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6029736a8b6713595a84b925456190ab72375984a510312472360, (packedPaletteRows 12 0x8c4036082e821128038905c4422120904858125c04a18416a80)) [(0x2173409a9568a734a9b462b7465ba5671735162a5610352021340, (packedPaletteRows 18 0xb04178048a20250226501124088a004411e20510c09848441222089104286104300a15010a02)), (0xa548b30729512398b28a795a465084b51637924b95103421b73a0, (packedPaletteRows 16 0xae0056801b00574205a0144c01a404712068810c300a1203042780a34049d804ca80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8b79164b2343a89593426647a106574825a89679830112072530, (packedPaletteRows 15 0x3e802b10158045a1045020a805728008820c4092181709048213b0215804aa02)) [(0x23a68b47a7519a844791368926504a79573549285610823023410, (packedPaletteRows 18 0xb0097500b9800c901a4057140b8885c4202209710218604c2406090f012a6042b00955016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x287504997a168544961891a7a48269632479556310523023410, exclude, color 0x329a87057874a4671936983228a650143658aa0015421523490, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x380a4b37948045632675591a1758965074872986b812132621430, (packedPaletteRows 12 0x9c401e022284093009940049012204b09058095340298414c08)) [(0x7284053bb6935a4884a916759371bab895059a786912132021430, (packedPaletteRows 13 0x19007c403e081f00854202a0124a00228070c0b8485405118410c08)), (0x0248593aa843890b4a9b16756371a9b84607a458b612132021430, (packedPaletteRows 15 0x2e4016a0054202a012cc016240b10858821c302a120d04878214c0515840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x327946a49b0453a789585a53b980976b6578956112132021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36840725b24617847a5b8a16a957a6954a9573869520113043720, (packedPaletteRows 12 0x3e000e021a840920208825c30161205048a8214409218112c02)) [(0x9a787405428415b29634a66a3970836a9165a8925130112623840, (packedPaletteRows 14 0x2f0405440ba103cc01e240f11078823c40ae0487012b68013082d810ac02)), (0x94b01a378a2497257635266198557064873a5419b420113653720, (packedPaletteRows 14 0x27040d8089c02250412811524088601c242a0915044b68043082d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x258994ba43678879672a6465068a35317a52865130142021340, exclude, exclude, color 0x3a9514672742489832b16578408679987431ab7025113053420, exclude, exclude, exclude, color 0x29840ba30a9366a587025b6398985b46b2648a5141231612430, exclude, exclude, exclude, exclude, color 0x20918b1a09738267b05a71b80576488965ab26a563312725910, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93440282727a5656a91675a781965b8707195a48ba83123031420, (packedPaletteRows 11 0x4e202700874203a0124a002280d104282423082d8116c02)) [(0x824a49b2793b8a795b37156182707a48613647585650123031420, (packedPaletteRows 15 0x46200a8813240190124481a210110498605c241a091304498212308298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0846252725a09a8367986916a73796509738446153128031520, exclude, exclude, color 0x368907a84a736a2b6541534806754854268b18b210132451630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x340435196821782679a2359a7605482a97546a9180213563410, color 0x041a2986784028536152a78546597031584675b673123031420, exclude, exclude, color 0x87542ba68473ba7135664592068547738a6b4ba210123431820, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb642840a387a793b15b774252a5640756485b9869610231812b30, (packedPaletteRows 13 0x179003c405e012a880d42049402480a22411108a860541116084f012)) [(0x2b76840a9384793a6a871a2439568075648a29565810231412730, (packedPaletteRows 12 0x2c045d402e880d420ba081d021e500f20288814c24120909042)), (0x734264a096517934a56859282347808564786954b910231812630, (packedPaletteRows 5 0xfa007c403e08168215024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6a582349a647a8315862594b34a645768259a79010231012830, exclude, color 0x637249093686a3419574b48759076548a4879b5210231812630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a38830662913547ba597b2545607a9382b9478a9610412712350, (packedPaletteRows 11 0x45402a880540239401c80a2241110868480c11060857024)) [(0x278664a915493a183968b52a5b7085647a3927b64a10213032910, (packedPaletteRows 10 0x1e8417410890134420220930c0b8482c12260897014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4351b949a6729a362752465a3606754876a49b9150132021730, exclude, exclude, color 0x658148928493b273b677a7a8075648439765bba120123031420, exclude, color 0x3692496465b7a7538a429ba408564729a473557110213032610, exclude, color 0x4082a7973484a69a53415962560748879a356a2110223683710, exclude, color 0x2974015983b143a784b2aa97086547b34279879510213832510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a984a05b618b39659b2a2a396056748b2987a64610231512730, (packedPaletteRows 9 0x119003c40444822211710258602c24060853014)) [(0x5982380ab791a64867ab252a79306574849876517b10231512630, (packedPaletteRows 13 0x79005c0426008ea0134409a082500ae5009202b86054242a0289012)), (0xb39673b05a82879b65a517489a3076548197b8a28420132a21b30, (packedPaletteRows 10 0x1710178041c01250216500320278902442120915014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x45a75738b496843b938272348a973b12396547a010251012980, exclude, color 0x685940a43614235a85792a580896533b986a1ba210241319640, exclude, color 0x786520458953498a93234697065847214879649130112762530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a3a479b62749a5943b61767ba5058674741b63a8620321051320, (packedPaletteRows 11 0x1e8007100b42099405c4412210110428604c240a0917014)) [(0x72583616404317b4989745816b960785ba3879564952312026310, (packedPaletteRows 13 0xf8207c0456008a8405402a90104500e241510298485410a60295012)), (0x32a753164086176b59b905751a99065a44965b3a8a42312024310, (packedPaletteRows 11 0xe200f0405420ba083d020a8055280a9203c422e1217014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb812a89ab13135753aba965706854767ba98278320162062130, exclude, exclude, exclude, exclude, color 0x3970482a8b6691314894b62aa4798b718b93a562a0321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x14653a926480843575a870873196057489a574162832112076530,
    color 0x648250a67463943712891593785a9578372539865110241036240,
    color 0x0273193754886507739a9a836a843a56980859a74612162021530,
    color 0x2978a3a5a8441379354672466459a1675196725a5600312012340,
    color 0x2477838aa15823499a67596745606958a39a65726510342021340,
    color 0x376412989a58a632275a27a4375056748684759a5910132041630,
    color 0x028a36a48194610545578a37192723a609a375866519425023410,
    color 0xa386747956853423a54239896a705684772458a69110112026530,
    color 0x574163803a6097a428a916759735889465062158a042132521430,
    color 0x03841a968377342765a48991a4665084749587a17652132021530,
    color 0x76a10945432475587a18268291aa36845453a8979620137031420,
    color 0x8624137a834569267518a443578098a45a5914725790132021630,
    color 0x340a21399748a243725859714986565074865a94a810231751230,
    color 0x480221978a6375a15968936474875064863a8542a610213432510,
    color 0x845a43a09763649861752425387067548a2976157910231812630,
    color 0x755089033470762536a976426596843502639a849a11221814370,
    color 0x124704a989a5169683265758169a378597a538246530412024310,
    color 0x752817a364a908698204918a74350674816948579432231051630,
    color 0x856a0261a742784659383a784629378a96447356941012505a120,
    color 0x7a89028497569a34a43524a845167958738267195610612012340,
    color 0x047395686a5329a8879158245464907512874359a210362174360,
    color 0x46a40935738217655438748592457a86162718a59810223013640,
    color 0x73470286586214941a2946a6493395a8765a87915a10231037840,
    color 0x24680472595316879653944987a0657481569247a130112782630,
    color 0x24803aa39087467956167531759689a4047961589652132021430,
    color 0x3a03861274157684792658a741878a36456382a76590512042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2128] treecertify1156_2128 (by decide +kernel)

private def treecertify1156_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3051727546692045a4895a08986a37b8a69b38748a12132431750, (packedPaletteRows 16 0xe0036100f0093408ba015c809a2805120682834109e049701296202b08158100a40)) [(0x0251796246637405a43834b886b52597a60798b6b812153039120, (packedPaletteRows 10 0x2b04054208a044cc006481512098884c420e0254c08)), (0xb2015087463a60456952596884359a39b407a8249612132431750, (packedPaletteRows 12 0xbe005e802f04118087a0154410e084d024a80a3b101d8414a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0632492856a708b9a71b84a852386950b763aa9112431034620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025746994328563923a0ba8156567081b84a689112453031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34ba42839516094a87590675691b857687896534b502312762310, (packedPaletteRows 16 0xad000e100f04055004a1025022a601520218a01440861816c40a6100b02298050a02)) [(0x4199ba23b738069a8a45067561ab75468257a6b47602312542310, (packedPaletteRows 16 0x4d001e101301035001a204508265013202889054440e0850c4096104b021d8050a40)), (0xa967b8234961384bb389046719b7a35482714b955802712012360, (packedPaletteRows 15 0x57002b4015820ac014d041a481110888813430020a0d048b8122b08158108a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4277958495360a7bab5916056a803617bba362478012432132450, (packedPaletteRows 13 0x9820ba013ca02e4055120b8814c300e091502418092b08254810a02)) [(0x509b6987a14b3857837b310675218209727ba6986012653231450, (packedPaletteRows 15 0x2610128813300b940249012281311048602411120847012a6202308118048a02)), (0x386085a7b4450b2879461703ab7948a2627314686012153231450, (packedPaletteRows 12 0x3c102d4022841140898824c111e049301456204b082d4814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x724327916863059a95467564380a71948731260015482182350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8269a07bb51036494554876493b35a860738125bab12132062140, (packedPaletteRows 10 0x2340118087c014cc01e404b11096043300a94814a02)) [(0x384a6268b5507138451b06781b90754686529ab49b12332042510, (packedPaletteRows 11 0x56800f01078028a104500aa501524078845310118112a02)), (0x82417b747b0316a945560b6b935a05768368a2479a12332062410, (packedPaletteRows 12 0x8d00461023011750019405c412e2049024a80a2c04a5810aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87560ba853472ab40583687957602a24613570a112334246180, exclude, exclude, exclude, exclude, color 0x7642558a4a315b9504649a7b30274813b96479b012136732150, exclude, exclude, exclude, exclude, exclude, color 0x308b5904aa76435680741a8b756048b4a728598112332572610, color 0xa7705299435460745486483b18a96729657ab83012332162540, exclude, color 0x5718725460495b5ab07938b10b487924978a189312132032450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x497a818526729ab549057682b655604783917b846b31321041320, (packedPaletteRows 13 0x9a004c044d0426811530039013c30020a0f048b81253081d8114c02)) [(0x18579213ba3786569740596b394076548a8654219a03221481730, (packedPaletteRows 12 0x8a1045022a804f280790114422a20570c0a8215404958112a02)), (0x2619687ba83b45b53645197493807564818459275903221041630, (packedPaletteRows 15 0x5e080b01115006a014ca00e4811120a8603c122e0481014a610530221804ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x284692b781b39531406754b79264b89537164a7301521068320, exclude, color 0x430b960a779ab6753a016b930576485276a499a213112452730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4ba92931b546a8b0658b81698046375328ab496312512082310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b6510474689a425647828909a56308a6b5795b6a721231031b40, (packedPaletteRows 10 0xf80078041a8044900620510c088243c109e024ac08)) [(0x01762689b7753804a49545a693641381970547a88921235032760, (packedPaletteRows 13 0x158201a100d009a500511028845c302a0489014b6805b102d8414c08)), (0x217b3194a7408a6b954a760569a87085279857915634321021340, (packedPaletteRows 10 0xb8005808b9801c500e240904888095b402d8414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a756546775920a942714b64361b83508394ab9212139031570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x437587aab3091242b810a9b94867054885ba795121253037210, color 0x78a31586140236592a40a2a37805b98289ab656143456021430, exclude, color 0x3442538a68764876a1509697b37092469845756012135271830, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3559804461725739608532461a6978248147a96b602113234750, (packedPaletteRows 14 0x2b800f820ac021d00a6601120298884c421a0881014b6802b08158116c02)) [(0x268b5409469375a39b3728194ab851a79765281a0701243132540, (packedPaletteRows 18 0x2b04058086a8035101a840d4106a042cc02e500f2025890243026085102438094308218116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8649297742508368407564728904785918374a5131326061320, exclude, exclude, exclude, color 0x789252746351859b417347a2a04b7953b489a9b012135034820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75428b460364153ba4976a62857a879601637a82ba01253132450, (packedPaletteRows 10 0x17800f8200a204d0422241111098094b08258108c02)) [(0x07391a37b84a3287652b07a52864970386413b5a5621541041320, (packedPaletteRows 14 0x2f08158088a103d021e8053280992034809a20570c0b8245c111a0250c40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x73b1856205794a54b897bb97583a95981543a4a021234031270, color 0x7283b9653987ab95860515644160788b4726906102342142350, exclude, exclude, color 0x6b518463145587489672731974986039475629a021235032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b54617604586512859653b8786b409417836a0021231432750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6298735a46147025a58689063964a07894557983b012312413760, (packedPaletteRows 8 0xac10150826500b20278900c12060895024)) [(0x32ba8047461460257895a0976573a06a948946855912312813470, (packedPaletteRows 12 0x3d003e080a8415410b9805ca02e481320288840c12060895012)), (0x05a38479463841656a9316077b82926a0b992ba4b912384012380, (packedPaletteRows 8 0x7c042d4016840b4105a0454a00e0843014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x487308725098626593615a5432ba578056a4767112341043820, color 0x538406776a670352759408263a410859a75469a121432128530, color 0x62483575610b9848962396a758b645b893425ab012312013460, exclude, color 0x362759a4610a9658a72b8798b256849aa87b998012351013620, exclude, color 0x9718a468b58765463609aa69722053783a84747023124321560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96a2497b98b1337b87605458a2503468156748b031721459320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5827b85346901475149a3a0879a064287a3481b26921351023450, (packedPaletteRows 14 0x2f2015802ba805cc0264815202b8905c442e211710498604c14260893042)) [(0x32ba598315089416654ba50776a40a59896a82348b12312042310, (packedPaletteRows 10 0xf04098046a105ca02e481320258842c409a0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa974941853589456313a467a205678517a62937026123021540, exclude, exclude, exclude, exclude, color 0x465796894075936264587023b4504b7932a84b8121331021560, color 0x078178b89325a4b49a209a5694a05bb51498756231731031420, exclude, color 0x91087435bb719641a085646523045778b6924b6321628928310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37b62068a964a27b4508a918b938910679a173845b21334041620, (packedPaletteRows 10 0x1e8113402b98054a02e4045110288434301a0851024)) [(0x0684a54bba93b6287815902986a4801a657913483612335015420, (packedPaletteRows 11 0x56402aa0054086a014c901e2415110a8814c30260889024)), (0x7b14209546368ab55464a08b634058961a32861b9812332012540, (packedPaletteRows 7 0x3e801f200f8407c043e011f0055402))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06586892434960845b47279b3a7560851b276931213320b1540, exclude, exclude, exclude, color 0x49a7326b21a57176149297a6589467726953a36050331412504, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91b62394357a18a738075651a694a03586823a548542612072310, (packedPaletteRows 14 0x2740138209c024e00968117300b9403c902e404105078243c111e0849024)) [(0x0148a123b59706375987ba798515a6b4923967546542312042310, (packedPaletteRows 13 0x1804aa8054c02e5013240a89044442a211510298604414160291012)), (0x27481a63953702a7155896652b906854a8396714b941321048320, (packedPaletteRows 8 0x2c8006012a840b4107a044ca002028b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x567484316390883b70765972160468ab8257446212315092310, exclude, exclude, exclude, color 0x53a706429b3439808578b7247490a6b9153a49a121521075320, exclude, exclude, exclude, exclude, color 0x308275ab583927683a46b527ba650748b74659a101321681320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324803155047686587a98b84691b6594097b62347912312042310, (packedPaletteRows 13 0x7820bc022d102a8213202a8885c41160a0b04858215c092a0295012)) [(0x218359b6364a2775b40865a827969108797613844b01324581320, (packedPaletteRows 11 0x56021e84034089a015ca016210b10458815c301a0493012)), (0x5123359470691a4879086561278890467ab57234b64231a082310, (packedPaletteRows 10 0x1f080b8205c042e012b0055402389054409e1815012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6483726094795a40685785925406871a75684a9321321051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x425730a7257685a681619098432506a7831968478912341043520,
    color 0x0342185756857a247a899a40632a9a60357798654912134031820,
    color 0x5944365a2637280a8973067562a4904687a19864a811325091320,
    color 0x24a93805a8708a35869a5729564647150392746a0711342192380,
    color 0x38559460a810a436671a077a389067548429a1859821231752430,
    color 0x043879629538140a4557a6628357a8960269a478a511231072430,
    color 0x3a9184574623459a6854972671a70a85687152936501223031840,
    color 0x428532977401a6528946a7086a5899047a163a495713623013420,
    color 0x5349170546a84593a62683a279686a159685a2977001243132540,
    color 0x084713a55236049a5847696827aa5487026149787931621021530,
    color 0x48a289563075146357902aa74691956a72567a837601243132540,
    color 0x08a324385686a914326a45039a457756048749266911271075230,
    color 0xa495308248236a19823605947a876504858964736911273075210,
    color 0x926a1370a834a729473856289a586409775139845001521461320,
    color 0x7a35a971560268548484079623120895643876a96411324023510,
    color 0x06748219439842a7435706289576370989586a141a31521065320,
    color 0x07493793a298143a64586075496680397863a5741421521085320,
    color 0xa697201584057289342a79345347a684370389654912561061820,
    color 0x9a18502769894632357a05672718a1098736a954a641325041320,
    color 0x8563042a3429481a57937650a95a0634896358744812117076320,
    color 0x7689a3263490351754048a589744a0869248a9656712132052130,
    color 0x309823944740738671a659748655706486521a870912132582130,
    color 0x4039209768513473980347a687957604825749a68412152652130,
    color 0x97750256185394436a6a402638a3a67198247163a901254132750,
    color 0x8330a175496a72645809589a72517609aa8169345621324041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2192] treecertify1156_2192 (by decide +kernel)

private def treecertify1156_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb5a2402746135867b9368450a8457806a27978ba7912113034250, (packedPaletteRows 15 0x2f002f4007810bc045e011684134022901544206091304288121c04a9840cc10)) [(0x6248a5b24606579ba8783659b37a1379850a5b341512114034260, (packedPaletteRows 15 0x36081b01054202a0144a022404114058843c242e091504238123c04a18212c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32148467a8973697aa0592494a767156163a856025312012340, exclude, color 0x560a792453b68b43638699654128b0a472b4519012113435b60, color 0x5931007ab01a8688b759668b473769b07253ab4212532635180, exclude, exclude, color 0x06378244650a489289654764583976509a537b5112132037140, exclude, color 0x38a5946501a1b47207458a952797b32ab374974012134239150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34279865b8016497536482a9a17981765289ba375605312012340, (packedPaletteRows 16 0x3d00560212840940879803ca022240d0900828541226048d012a6105b042d8116a02)) [(0x724b339a8406849a5b42a6b96b7511765a1b52385605312012340, (packedPaletteRows 13 0xfa007c103e041f0057240389004142a085302446102302058052a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x72a49ba8703255692ab7926b457937153658465101436034120, color 0x7329568a3874b439a08a2564b56a59295673456101812042310, color 0x5148a87467635a8929352935183057627549827061214034610, exclude, color 0x8134978a5a792863564907651856476a42538b4201213035210, color 0x82477a5a4036151683584699a72568a73564a46102123037120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa723895a16019486b7248697465b736a0653428a5913412082310, (packedPaletteRows 15 0x57002f00935007a043d0082281312098824c408a121704488125c052d840aa02)) [(0x2b9845731b0194965b60289746535067a7b36284a713412062310, (packedPaletteRows 14 0x234017440ba085d0216601128079014c4816220b10238124308258054a02)), (0x036286b446973a7a58a74058ba489702353279161512115036240, (packedPaletteRows 15 0x4d100e840740829804c901a208b102a8484c1426090b042a80a5404918210a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26836514450ba97a36146793726b573488497b23a701221035b60, (packedPaletteRows 13 0x13808bc022d4022404b1085881041122085702418094308218112c02)) [(0xa369b278458479725b5163b384a08653767b31281501241036240, (packedPaletteRows 14 0x2b8013a00ac1056012b004530099403480ae090104458094b08198112c02)), (0x5983b8b9450482a9511765b236764798327164387a01221036450, (packedPaletteRows 15 0x1e8017010d804aa104d0426811340249405448222117048082254090d810ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x893757a466592a26834585986740762618437b7101213034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53ab9728156830a5840971476b9085793239745b9012462134560, (packedPaletteRows 13 0x17a007a801d080e8117280b920345022121502428095304198114c02)) [(0x7a385b199b35705b084672168ab2458a94b7a8636021613234510, (packedPaletteRows 14 0x2b800f8087c02551002821128049015c442e2089102080a4b0225804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x37a5918468604a917095358768a974943752802261223435610, exclude, exclude, exclude, exclude, exclude, color 0x7a9b6966490513a0b574578204ab68b6379a220121243543610, color 0x588b3b7a50748652640914732b7056482645794113231062530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a6b7538572540647237ba468341718495091ba84921216068270, (packedPaletteRows 12 0xae00550822811340259405c9026204709038281c050e0256c10)) [(0x659ab3188406951a3424809795a24409863746313b212510a2650, (packedPaletteRows 14 0x2ea00f402b98054902e2817120b8885c422e208f10276803b0821820ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56620477a0986835a7345a4853389460931a849121291082650, exclude, color 0x079453bba40348286a793a3518689a5076a5459221417087210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x769525463047958418395bb6715846970a3478260201223136450, (packedPaletteRows 16 0x7c085e022b0057408aa0154808a211510288225410860283012a6105304258112c02)) [(0xa547b64628b9837269315098a471673983b928570501245136240, (packedPaletteRows 16 0xac1056042b00958025a802d081e5007202b8905c442e2117104181234049d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x518374667639a26a9588a319796a809754823a4021215035710, exclude, color 0x58617465924b6670854739b6304b89a9345219b021235137260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52376054460b539387b4a8578a6b119a860782a6a612312014350, (packedPaletteRows 11 0x2e082f020b8082a1015040e404d14098905c242e0297012)) [(0x87a55b9846653093a2094a57ba871104978376822712312014350, (packedPaletteRows 12 0x8c1035102e8109280a920548096240b108388134141a090d044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x356756a49a1488943289450948751756159377a026312012340, exclude, color 0x87465296b18735934358437689207a86b865794012415016230, exclude, exclude, exclude, exclude, exclude, color 0x365012aa96396a774b2501749b08574653a49b9421312062310, exclude, exclude, exclude, exclude, color 0x0395b879a53638a4298b0a8571170856b89655a214312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61580b644625a3359a94b850758b0948aa38b196892132102b350, (packedPaletteRows 11 0x36081b00958021a100d042a804f10898483c120a0885042)) [(0x0164235a85b47059819568ba7954ab960a6794313821331062450, (packedPaletteRows 14 0x2e8813410aa0114c022500d24028883c420a208510298485c122e0849024)), (0x71534059a724a6b9873861406a905b8a78a743599421321083520, (packedPaletteRows 10 0x2f04034201a012ca022404514048902442122095090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x896077559843579025687456173069a96381464213412012350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28936470453479b92a716857b8aa6b019189632b0501342126340, (packedPaletteRows 11 0x5e082b008d5008a102d0226500b10878482c121e028f012)) [(0x8219b31445ab08549637649ba520296a56753a987a01327823140, (packedPaletteRows 13 0xb8208c0446011b0045402b9805490064057120b88804412e2055050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2803a2846a7375669249165b760548594a367a5108312972310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x067286a93971593a46b7429a490685b3a451756312721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x761b30a5462b7457a648508a5b30518a7b3786a29821332026140, (packedPaletteRows 6 0x1f010d40849400c80aa1217012)) [(0x0518a51446267379698054834799680173795682ba21332025140, (packedPaletteRows 10 0x2aa00b408a9800c80aa2815120a88854422a2095102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3980675466a2960845779a388720a9a4278315a112334014260, exclude, exclude, color 0x497695184075358256078b347670a9148642936121332024150, exclude, color 0x2786490458563a7ba649341b1ab08759b482137061332129860, color 0x7642059453886018a9ba52b6b8305439ab45656132621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03122746875b6519738059b95849b50765798132a841243032140, (packedPaletteRows 7 0x36080e8417408689014421e1211044)) [(0x80743659a907437b29a4b56a45b170856b168a379026312512340, (packedPaletteRows 13 0x118208c0846022f0041410ba011cc01e5015240b9011424060885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x382755646807632092b436159b9087b58b456ab142113039820, color 0x312757b94a74869b0a3656471b96b4a5b462756021513043210, exclude, color 0x018299b3a7ba5378b60b79a849068a732a84956241713032410, exclude, color 0x0a8395a4536576485204198695074a28673a97a129312062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x236176450a3290ba65459b8a90ab58ba6832948851312026310, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x039246a856967067548a724378251a5749034a56411211303a920,
    color 0x8157278145643939a6203a68a4957a58993682a55601246032140,
    color 0xa862405746035868a932745a74695647053982767911213032810,
    color 0x3a98747a452498783651635a896605a9792531781601241035240,
    color 0x630059a8462874a9876053a875954607993512647211223435180,
    color 0x021934a5487a3657a862707a98667084552873498915312062310,
    color 0x37945017468352a259176a509a467064a895a8646821231034270,
    color 0x384556a746526894706953127899a0418273418aa901223137450,
    color 0x07a9129734a5a836832056951a7248057678249a5641613032410,
    color 0x384567469572596810945362a5878a016a7349682a01223134750,
    color 0x273541379a8690a856069a1373892605748982575a14221081430,
    color 0x392550644604879a78783256295a619406487a398711213032450,
    color 0x037812846aa53084a556799a1763798604965a735621412032410,
    color 0x375280544698725a68915074a650a9687264873aa911231034250,
    color 0x73941085838a3a69527640a6975084359495a3686521a12024310,
    color 0x29a80665057494388362a9758a3375a604a239855611412032410,
    color 0x9568203789583634684629707314907519875a43a912412017560,
    color 0x591234a5466098786926805a9a2637429837a124a701338425160,
    color 0x968720347a5138a48505763a2943870146345a714912526016820,
    color 0x875a16574624909512a458736a534978662348a7a801231036250,
    color 0x386a802954967154734580269340475694971a86a712128063120,
    color 0x1435a84686a36827793652568199345a82a54970a701012920413,
    color 0x958247462350a9851406575879636a91873621896701234134250,
    color 0x72547146045867a9268059895a690675a1598237a831243032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2240] treecertify1156_2240 (by decide +kernel)

private def treecertify1156_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0639348b84497a24a51270587a59357a086a87298651132021430, (packedPaletteRows 16 0xbc4035401a88054206a043500a65015202b8605c24120889042a8095b08098216c08)) [(0x73aab4549b05931526649078936a7208675876a25621134024130, (packedPaletteRows 13 0x75008a0154a0224057140b8905c442e211710468484308298210c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x072897a1a76a836396b488a93224a975648ba56431126024130, exclude, exclude, color 0x5b1485837349a927b8057b9a3804758675829a7201132921430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02765484349a65a9b7835b60b58a198074273b8a1621113032450, (packedPaletteRows 18 0x2b04178082a8055080a81054025980348096241310488485c122a049301478095b081d820ec08)) [(0x5398026476b9456485175860ab6932078b4b74299821135031260, (packedPaletteRows 14 0xf8015808aa041d009e4811202a8843c301e0905024b8095310118414c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a79954103725548754682654968a429864a379021113036a50, exclude, color 0x824b363368a4ba750847276b81675439a53761a051112025380, exclude, exclude, exclude, exclude, exclude, color 0x39742651750842a87596394652680a5787594a0021113436820, exclude, color 0x6b15604a4269478308759b8295854ba22473aa9021163531460, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09683b773b15639ab48a2604984678720355324aa921119482360, (packedPaletteRows 9 0x1a00bc104d0816804d28059011424060917024)) [(0x016748ab3995b86a849b567310a9328073a7a3293921521021860, (packedPaletteRows 11 0x5e2012a0093006940245012220910848825c2426088b012)), (0x07a83428464569a3635b5630b8b7127804a984b21921115052460, (packedPaletteRows 12 0xad003d101e840f4107a011cc02a501520268901c420e208b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0687b694a53068395367984b81573820a8b9219221119027560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a5954b833486074968876572a39276a506782b5631421021430, (packedPaletteRows 10 0x2b40178809a804cc02a501520298884c412e1811014)) [(0x0b4794514aa2830769537a6938a652584a0829655631921021430, (packedPaletteRows 14 0x2b0817500ba2035082e811740249013c44262103090a82134091e028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02345656781750479b79278643658930481a69b132182036170, color 0x801449a957904267540b593ba850764865b29b5321132821630, exclude, color 0x58434978593842675a096135676075484982597021132621430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046896a539159346a73670a284a37b78059237a87921142028160, (packedPaletteRows 12 0xbc02450212804b28019204c4826211710458485c112a0487014)) [(0x06972b674a4531021986439a539a6384ba0ba492a921152058160, (packedPaletteRows 9 0x114105a045c80a2220f0c0784824120e0491012)), (0x0517943a3925648b8b36702a74a5968a09443679b921152063150, (packedPaletteRows 9 0x158809a8054a0064805140788414109a0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b88549154b369546a0b2836b93790b8234a9a9621132028160, exclude, exclude, exclude, color 0x05863a1376305947548a23417aa791302764349821612027680, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a586ba3b9130483490938a7b76399078ab274567a21112026430, (packedPaletteRows 10 0x1740098048a1055022a804b30059403441060905012)) [(0x94786898360b3926751b607a37b48507648a9572b521132021930, (packedPaletteRows 9 0x138209c0225040e8109402a901344216088b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0573458b61893968a59a06937aa806542a456ba321112027830, color 0x0741686b5a60474248597b8a453579b0857165a132132032140, color 0x963549786834b96208794847b5138976a376556012512012340, exclude, color 0x042385947a615b77864a0675b2290785a765256831134024130, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb04aa58397478494258908a94b170856985a750213312712340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43265a713990586aa7837a198389752849529a765601621021430,
    color 0x64817685a4721908a95480957343a03751437a469521226036180,
    color 0x347155a9282037858a626a79a8274594a78789636401143031520,
    color 0x9436a5775482690147501697a68450783543a248182123103a260,
    color 0x043726995495a8a785182473869745a86903a8796421163031520,
    color 0xa14353a65902576389723780a94697a7098616459821245041230,
    color 0x082574a4379785a75334908a983626a90822a8655611164024130,
    color 0x09484a763a26046958127958a732583597056a747521134031620,
    color 0x093952a8682a973647178053a268554a0967a5498541123031420,
    color 0x659a07287353876a39a8784390421a9a091726451421615052630,
    color 0x2a0469849a530946a6251780525a8907a46846797831132521430,
    color 0x721a349987893406267546a24398a6075485a879a501132621730,
    color 0x0a833454761257034a7528965836aa674502649a6991112028430,
    color 0x73143468a52987267559a06448693607548a97629501132821730,
    color 0x036a789434956a25781280577653897504656829a841132021430,
    color 0x328448993a690578a64518705275963a496257a95701132621430,
    color 0x6729748945031697863545803a9a550387935746a812214062710,
    color 0x3845853a37726a9429742a83169785760899a8576401162021530,
    color 0x53456a3a6810925387097826742988a075436745982111604a320,
    color 0x481653a937698aa97635a784872432a0749754266401125025130,
    color 0x36a50796589764695a43825097a81704389823a71421112032650,
    color 0x32a6769880963a475818705273a950a579628a499651132021430,
    color 0x6575aa740a683932a8193052937658047562894a5641172021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2306] treecertify1156_2306 (by decide +kernel)

private def treecertify1156_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4786294ab9831a6597b5054789b92843b8215b765620615012340, (packedPaletteRows 12 0x4c4026081e8111240a848041422084702416205308298214c08)) [(0xab6532789404165368a9439b7a218a91842934767b205130125a0, (packedPaletteRows 14 0x2b1017440ba1025042e811740289401c48221201050681223101d840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42a63a39807436b7389a198728ba98a68679b56120147021340, color 0x359447a43082b5792a3a3b92b8937a428ba4565110185021430, exclude, color 0x9835671645167a475204953475a9649a394877a021213032650, exclude, exclude, color 0x9a251363478657ab3054789671a22b81b39a656410925021340, exclude, exclude, exclude, exclude, exclude, color 0x4a6597a328465854bab94807958a276552a97b8130321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b947292b78a4934650246875a186ab79687b31a9730312012340, (packedPaletteRows 18 0x17010d802ba8045102e84174105a0424a01a404f10808282c1222089502466102b0425810ac02)) [(0xa27984b4570538b3851837a931b6764727b981655620165021430, (packedPaletteRows 14 0x2b8009880ac1056022b00454202a041500a66009280888404142e0492c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x35179347a874654b6078aab86201646a2485324102325653170, color 0x579a836174b24560367483814ab57a8634a7547120216053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2653196a432a58b9780487569712b876978453915610324041320, (packedPaletteRows 13 0x17820ba1035021a804f202b8905424020a1702456105304158114c02)) [(0x234a8951918b7665b307ab2479125ba954852a395630714042310, (packedPaletteRows 12 0x2e003508226013240689044442221130c008283409118414c10))] [exclude, exclude, exclude, exclude, color 0x38712bb486a9547047a65a8537628b276a5b356120314043210, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x13849656459746a2054878917aa13992a73866a035712012340, exclude, exclude, exclude, exclude, exclude, color 0xa29b548396b275b43675024b9a6498739615447110327061320, exclude, color 0x428165a1a89758907928669b759b35285637a56330712042310, color 0x968ab6134593456a874605741b487915893a27a230112082360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a425356931856447a88a49707814a175668a95b520312612340, (packedPaletteRows 10 0xf08138209c043d022a5005110788444240e0851014)) [(0x2847763a9b149a8538ba03a97b65723b76898b625610219012430, (packedPaletteRows 12 0x2d0056200e8411408498024a012404f12078810414060903044)), (0x271934863508a469948ab762a18a973a719479585610236012430, (packedPaletteRows 11 0x16802f02058083a803d082e8217110b84804142e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b0979487b3158644378a82b9065a175656132979540312612340, (packedPaletteRows 14 0xb1015810ba205d082a821740279802c808e2815110788454242a028b012)) [(0x2073b2485b591834687a475890a5b175631b57a29b40312a12340, (packedPaletteRows 6 0xb100d8206a103ca01a2417110))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x20a924a86958476434587908561756537861267310312912340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x128bb9637198a436504768571b6472854726956920315042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37b49b52b7156834a8570657571894b6861932a48920312012370, (packedPaletteRows 10 0xf040d802aa104cc01a405312098880414060889024)) [(0xa4378ab23474983b9b750756b914a1538583a2146520612012370, (packedPaletteRows 13 0x15880ac1045401284174085a012c80a22411108786004141e0913024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7368932b91856856706579645a13985317294b9420712012360, exclude, color 0x27809a6a50a6445681597a12399570894712656334126021430, color 0x8a6247a49256b67b503685b61a97847294835b5110523091760, exclude, exclude, exclude, exclude, color 0x30486995a1836a8b45a406a8b517562613598b9420312512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x875ab39351024b1a45a397859752817642487a9b6910223043150, (packedPaletteRows 7 0x46802ea015410b8905c42020a15014)) [(0x75933786ba05461845b684592a967126782619b3a910325023140, (packedPaletteRows 11 0x3e801f100f802ba081502168053280b8881c42020a17014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb2959358a481645a64895835691760396812b6a012324043150, color 0x9b68a73840245166443897aa46b82986a937b7b170123023140, color 0x79a6011692a74453478a5a9246b96025b891650013527623140, exclude, color 0x357878b8561a3479274101643bb4536b34578a4210268062510, exclude, exclude, exclude, color 0x06948b8178295263795a09b5177b84a42873b56132613034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4793324825b869a54907a8646a87517652856a395610312012340, (packedPaletteRows 16 0x9d00262013010f4206a043d00ae481714038905c30020a17048b8225c10aa0485012)) [(0x94a22358570864b87973649a6498517653a5b7285610213013240, (packedPaletteRows 10 0x2740178207c084e00928415300a9401448020a17024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x237b80b95695a51749452175640b9a462a71ba7103462162350, color 0x39b4236b54859a9542640784961765258963756810312012340, exclude, exclude, color 0x6977b65340518b1453a547985a9624764637848120123023190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7436a75269012798958689537a46556a43298a46a810113043270,
    color 0x486595aa1703a4783a968795924867256271839a6510321021340,
    color 0x2377885a560129644563948a96a28476589413575a10123073120,
    color 0x251838697a9a464897047a25a649817567a295186530312012340,
    color 0x3525817264014627487a79843aa769568154a3969a10923053120,
    color 0x724a861438159696a50934a8a28375a861896a256530124024130,
    color 0x04146a5673562aa5395761802a749947a12973848938221071350,
    color 0x57192a84079a464365264a7894a85617512586398a30312092340,
    color 0x65a949531883062752670781a428a397546428a99a10231461530,
    color 0x3a58259864014789a57692347a7a6754649827356410213032810,
    color 0x2a830453495974327859075665928403897816a4a611627081320,
    share 0x5ba83a18694a97b5450379b8b95267164914b72a2710223043150 (packedPaletteRows 3 0x2e801b100b810),
    color 0x972aa368491825759403a8744817a176532875965660213013240,
    color 0x416589840389a73a59a2976487a657165197a3685620312012340,
    color 0x325868a83927019a74a306914849725a487674359a10126476320,
    color 0x578a487284069537634aa529686549a5434a92177910312012360,
    color 0x17a375845168a439846a94759246720763a869215601325021340,
    color 0x97786344960529184553687aa4596276432817498610123023150,
    color 0x8169345a746a9545720a378474a6817659352a165620213013240,
    color 0x43522586980a6465a1067951a764573943917a288410231937260,
    color 0xa39861970298a437457514a6816752368682a3795640529021340,
    color 0x4924aa2607683938798a96746487a716593a78525610312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2308] treecertify1156_2308 (by decide +kernel)

private def treecertify1156_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x327a0364976549a378951087528a7b480299548a5621135021430, (packedPaletteRows 17 0x178046a201502125017104988134301a0a0d048682234109e049701418095b102d8416c10)) [(0x09458a71643916076a89236b58b75786ab0a35b74721213032a10, (packedPaletteRows 10 0x2682134089a0144c00a221110278122310118408c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa620049453b467a6b7051291a5578046b952a49213132761b30, color 0x35223a896860a9582740629a720687456a51310471113473820, color 0x3820477ba95844a3920936a973b860751652756641182021430, exclude, exclude, exclude, exclude, exclude, color 0x83a4a6357097b34a8548761948769a3025b6967112225015340, exclude, color 0x3857154491602a6b804a68364b805a4bb34899a221613035210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x302a59b786950369841768528b64678502541679b041132721430, (packedPaletteRows 10 0xf800b300a9405480a6181304898221308298214c02)) [(0x0b5974a6481a8b3985827950a2747092a289b3545631315024310, (packedPaletteRows 15 0x5f002ea003440ba105d042e810f300694014809e240f102186034240a0851014))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x89b60ba6723943986475075805764847658b350112123437620, exclude, color 0x3642545a62987a679302aa94068745917a36448152113073620, exclude, exclude, exclude, color 0x03b3b06ba5a83476a21075987ba840b6a257876142231812430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9755827310369423a4076a8249a680574a684573b421113068520, (packedPaletteRows 13 0x138209c084e012700494088980548086084d024b6202b082d8216c02)) [(0x0b4686742634a5975b187560789a3082435214795921135031260, (packedPaletteRows 16 0xbe0056012e8813420ba085d022e805130028a04448222053024a80a2308298214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa675578792604389a03a89ab068a45158463743221113095620, exclude, exclude, exclude, color 0x295047b7821193b6019858a9a3805448796a3563412a6034210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4657817960a6382902435a5805827679a453828321413064710, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x054886573aa59306943a2649581a43741606237ab912219012380 (packedPaletteRows 9 0x158408a802d08168109280490144481e1215044) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x03164b53a85b936b487894046a970431a492329612228081560, exclude, color 0x61374a7a5384984a9257846465a9716b5937a98021312062340, exclude, color 0x098536a35549674582680476711740354278989312219012360, exclude, color 0x075ba48368b91896112507494a5870466942b4b213231065830, exclude, color 0x64a096ab3704b5153a49753239348290973a6b5121625026410, exclude, color 0x6903082753ba4b4a90295864655a40678ab94a9151312462310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3206875b59984b0a675356214657496b81b8a239a901342142350, (packedPaletteRows 8 0x3d004d10226011120b8484c121e088f014)) [(0x0a937b845b382406b754158987a293780623195b5641125021340, (packedPaletteRows 13 0x17820aa80550822810d40279804ca01a404f11068811c302e048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7b585935a98718a746874465967a502b94a65a4021412062310, exclude, color 0x0224a3659830b9786b876ab43975208356b2156741158021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5874394a1562a33b4679b0b39270ba3639724a8921116067250, (packedPaletteRows 5 0x1540859802ca0060849014)) [(0x0ba829064975a4b837560a2946287609393568171921115756820, (packedPaletteRows 11 0x56802e8209408ba0114c02a501520238903c301e0911024)), (0x06b787514a4512395b263a8098a780ba4a3b96753921513028710, (packedPaletteRows 15 0x5e802b00494406a045500a260172804920245022204904848213c090a0285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0576b334b1532a9b487606ab4706a9936a745a9221115057420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x634997829a045455b9847a188521601872b6370023317613240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0397a846a8163986ab7492b04655907382b7a986b821412074310, (packedPaletteRows 8 0x5c021d00aa281511058820c3016048b014)) [(0x0764b9a8592107126348b71aa5b39587097ab6525631452024310, (packedPaletteRows 9 0x34207a0434a01a481712048885c41260849012)), (0x358978028716399ba46a29b7465a6b470b273a840701312462310, (packedPaletteRows 11 0x1e0816a00b4205a082d00ae40430c0a8225c10a6048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23626aba742b5471768535a6745b6043716598b001123531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x320a9536277846a99a867981465168075547823a8501342142390,
    color 0x6247168a94475902378035613a80873645a83469951212503a720,
    color 0x2195a23a893461347587692a4577069a596a78546501312042310,
    color 0x73239866478045a3a59728a0594560a3786965275611142021340,
    color 0x325806574679359a18408716a4282a05969a34855611327024310,
    color 0x0397643874a689a2752587604659a03818315a295611542021340,
    color 0x320535969748026875a469318a60685477a54638411212397a520,
    color 0x4705638a37308496915a29075189a7a0546624785812231612430,
    color 0x49567a498702689a37851a70635608795a3596488521123031420,
    color 0x8a6904837524375aa596298045670398a9321a865611642021340,
    color 0x0798386a456943785a12507a4657350698a319265621142021340,
    color 0x35a882759663a79a766285a146517048924953877001342142360,
    color 0x273a484669307a16497028944659831765387621a501552128340,
    color 0x76980a7345a0539783456591845384786908642a2912221061750,
    color 0x4364058387856379a98620796479aa03897a23155612215012340,
    color 0x251879359434a968824574a24656380759635a71a701162021340,
    color 0x7557348943206415a98610a743808597363897a4a912226063510,
    color 0x871a247958543642697495a853a3867a26903821a301109201657,
    color 0xa68507a65739143a1843895075a604897984162a2412223036150,
    color 0x6294373130587a87a5089654a7619023725378915641825021340,
    color 0xa50a8137701396478568972594a8934a0347928a5621512042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2312] treecertify1156_2312 (by decide +kernel)

private def treecertify1156_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3247154b8996b0348b67a95251398076548678ab4950132821730, (packedPaletteRows 16 0x2e001e200a84154102a010cc01e500f24018815424260893042a80a3404a98408c08)) [(0x3ab7158864240b3a92874256513980765486947bb850132621730, (packedPaletteRows 16 0xae001e20270415500aa1025042a811540219803ca0062045042981223102d8416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03679849a98150b545a67a3856874360276a861142231032450, color 0x428b46937274879b189b16735a05864756792ab310132025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2959566546742b472127973b1847b056a875b8b310132031590, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x582737543803899b4a2657b859669b580179b428a641132021430, (packedPaletteRows 13 0xb8205c015d021e500320208a01c421a209704868121308298114c02)) [(0x8b91409348643b27a572959b378056748527489aa601132521430, (packedPaletteRows 17 0x11c003c4046082ea00d440ba105d042e804320268603c241a0a0d04868210405258406c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x376a04b78923498249818375058647429167584501132521630, exclude, exclude, exclude, color 0x165034272aba9822490827b90675489b3a1654a583163963120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4935376a052714764a25b86ba29894a561a84b63b820113053420, (packedPaletteRows 14 0x1f04038029a804d0826820d4089a012c80a2209509008223c09198416c08)) [(0xba77968823567b483212946195a0538763481b975620154041320, (packedPaletteRows 17 0x15c00bc105e022f00955004a1055042a805330039014c48262091090282404111d8108c02))] [exclude, exclude, exclude, color 0x2541abb8a34a387725668457076548356829494160312082310, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3582189463740a2868939613ba74607654826a94a910271471230, (packedPaletteRows 11 0x1e0216a00b4205a082d0222405710898485c121e0853014)) [(0x54a319267982a67b29739b4336549086547b78467410251051230, (packedPaletteRows 14 0x2b40114403a0454c02a5011240a9015c40a2181105088240411260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa972a4b49384b9578273189537567048482a5651102a1082430, color 0x6893343ab4a08b5981593a249608654758a9649210221651830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x791a819a13254b37695a4796b7803ba7134a76955620624041320, (packedPaletteRows 11 0x45400e805130019011450222411104888114302a1201044)) [(0x437257b6a4130a49869a9a86a87086547274698bb910213832410, (packedPaletteRows 13 0xb5003a101d040e804b30079400c5016240b10828810c30260285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8411b926440283a57b6a36a9076548a37b4615b720123a31720, exclude, exclude, exclude, exclude, exclude, color 0x549896985103636a405746a91708562a63758a0742312812340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x675484a437029875a3136498a23b56a8727635183910221016540, (packedPaletteRows 10 0x1b400d808bc0245401e8113108b88204112e0497014)) [(0x95a5324783140b8a65264941893067548b24816a8a30112962530, (packedPaletteRows 10 0x1f10138049c012d00aa600f280b8813c300a1217012)), (0x5374695436016845a82579987a3873a461643728b920112027450, (packedPaletteRows 6 0x17010741068903442062041044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa928366354897754695b2a9305764889572a156110231082730, color 0x7866b7354016587b1a462489a3934a8b4a39859120132024160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x576838284b1046a91624594b5980657489264751b730231912630, (packedPaletteRows 8 0x5d002e081e840f4107a0454480e2115024)) [(0x4a68974b693754736804795916a1708562593a188a02312512340, (packedPaletteRows 15 0x5e201304098081c0255082a8205402b94034901a404714098904c412e1817090)), (0x9683245356173a5796a279715940675484279165ba80112082630, (packedPaletteRows 9 0x138809c022600aa8209202384804112a0289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x825a3a55a41649077907937169860754894871a64932112062530,
    color 0x6231859895207aa5970869476a85086479a764527431132a21530,
    color 0x34250866a79058a376942756893575894a046728a711132021430,
    color 0x392913886aa5732784579678a6904589aa1469286540132021430,
    color 0x0345a26612870449685a798157a6845707a941689723113053420,
    color 0x32a77825540a2968351463916a8058647a9516787640123831520,
    color 0x54490a2376836049725829a79a832607548689a5a811231751430,
    color 0x85a40859184769135a39374094a70654826473896312213072510,
    color 0x257449867a08a3259a3787892a6a35986317564a5610421031420,
    color 0x2589a9334708a6456557617a8626789a3416a2389310221017450,
    color 0xa6933801842596653779a3275a450674849162a58401221751630,
    color 0x1906a9a778641357363a254358965704882754a9a420112852730,
    color 0x7a3249a579082714968225868967a64897346537a310115065420,
    color 0x298476a1a763790438a4489aa7485527692163875601321021340,
    color 0x0493328a87856a79578929515644a5018627513a7610342142390,
    color 0x02a728179558346a454a89956a784306736789126a10132942150,
    color 0x379a491657a53889271649a34860657487186a425420132021730,
    color 0x85045676a3052436417a582978647a98192384166810223137450,
    color 0x423849780937a4a895275653a988a657014657287561132021430,
    color 0x89983a366a401976353927457a3076548516728a1420112a72630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2320] treecertify1156_2320 (by decide +kernel)

private def treecertify1156_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa0253a0436b04a9827176852693179476b08b4597b16132921430, (packedPaletteRows 14 0x2b1015810ac04560122804b30049405c900e28170c0b8285c1226048ac08)) [(0xa28b05434689436a7612398095a1b60854747a265613152021430, (packedPaletteRows 12 0xac0856010a8413408b9805ca022481104888214b102d8210c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x075637b343b16088a521aa82942a45b81587b94421631052630, exclude, exclude, color 0x37588a6265a9346152790a431769a8547964890012132451630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x936215a5ab7023a282a09b4579807864568b57a3b013163865120, (packedPaletteRows 16 0x9e0026022700938024a0414a0122103102786044241e0a09048a8122304198108c02)) [(0x608a79852926a7459345a1872351508673475698b901324143620, (packedPaletteRows 9 0xd8800a083cc00e4045140980a5b04298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x09a754879276a9638496056a3141085a4689765132217014230, exclude, exclude, color 0x9574a8325539a048296a86311608576a9452187201432164530, color 0x03a746657089738694b475b989a7b0129536756241123023140, color 0x4a9aa52831bb62309641b86206854731b54686850211343a520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7155b372a09641640975a84b8a7948b5338246518a31621093670, (packedPaletteRows 13 0x17500aa205cc02a4801110b88114302a089504298120405158104c02)) [(0x5739697a806a314512a087398250784652815496b641231052430, (packedPaletteRows 11 0x25081e810f402698044900a404d108b62053042d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x378537a7165461025846594326b87a89542a694021431062730, exclude, exclude, exclude, exclude, exclude, color 0x2580929a06947487a8539a817368a0684a53256141235032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05289b4439158b3636763014b47898760b9a67286912251057240, (packedPaletteRows 10 0x2f01135005a045480862813102784854108e0495012)) [(0x0b38867546259107a77689346345897ba601936b4921152023150, (packedPaletteRows 8 0xba2055082e81111048881141426048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0984737495423233680276359887604957894a9121152056130, color 0x7bb0895249056954376baa63485873b06531980321182627140, color 0x5088849206b9374b69a1893b6aa7059462b4339412251a51280, exclude, color 0x86459776523780ab5a8b43b6411065974a3b1a7021332126580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b7293645153402a856483984a98574043596b73921126076120, (packedPaletteRows 8 0xbd003d082e601728019204412060853024)) [(0x519485379a27a5084630476bb690ba459a37b9686a21321043520, (packedPaletteRows 13 0xb8805c0145400688034101a0144c01e5005140888444410a1815012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x357a466542875039b4089717ba0459866934b89121123026570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b54a8665b06483145729b3974a17056883275919b01332172540, (packedPaletteRows 13 0x58808c0155402e8417408ba0154c0024815110a88254409a120f050)) [(0x081497879a25b908b4a3b7389a143ba9067a35495621552023410, (packedPaletteRows 9 0x114203a04350086500d202488234408a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x712496439860a8a9a71ba3570675486b8a495a9301231782630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53885a195a79b466074a27b8703158974b2512b031224143560, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b762398946547460495b15b4a91708569a5b723a501223163740, (packedPaletteRows 8 0x3c405d402e8411280288444241a090d042)) [(0x237a54b63496a746085394b487216085787a56b1a501223183640, (packedPaletteRows 11 0x5e020b00574083a014c9022404b14058844c12060893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa36284b695257435091b2a48058746976a3481b701123463720, exclude, exclude, color 0x53864aa4b875146906a739822ab4589ba436506101326523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3788694549a21745a93564954a820756812a53976701123083140,
    color 0x2938689a4640a57872056372394a687016aa75985611542023140,
    color 0x93787a58a4642545a4039162849150768536a9872001223163540,
    color 0x32a487985068294575906aa286407a168961a3746911325053120,
    color 0x2a7938a4145827694329609684a50864735417987801153653120,
    color 0x7263087845a04867455863913a759294560549279611321023480,
    color 0x80793955286510244693701aa480487561653794a721321463520,
    color 0x766948a52734150985091a137560a68959538276a821432032410,
    color 0x03a54598975291061467a89a16778a35067843a23621432024510,
    color 0x3664530a857a94458a9476924a875816019a82532001223163540,
    color 0x3794886a6547a9461a3940a297870615859863272801223153640,
    color 0x862554847670a918359470a2a3296087563976386a12114034520,
    color 0x2a98843596657a01453416a9129a852677365948a601324023510,
    color 0x2638934a46605a124a8590747680789635349a767912115053a20,
    color 0x3698295453745a16682a93194785760488276495a103112082630,
    color 0x7214285568693445634927879413975689507681a801102302543,
    color 0x8548a7563062147a9346575918a04986a26374986712213035210,
    color 0x27a3463a3641879a1209458496a5870467a652984901132852730,
    color 0x57250634749a65463849a195842168057a2763858a01223173640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2336] treecertify1156_2336 (by decide +kernel)

private def treecertify1156_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x962a2095b434ba867570349814539086745b98524571112872630, (packedPaletteRows 14 0x2704138046a203500aa600b28039205c408e1801044b80953080d8214c08)) [(0xa6910a543737269b2872865028b39b798a4857b95641136024130, (packedPaletteRows 8 0xac4056042b01074406a103500822097014))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x472519062098a6359068a4b182508764535486718973123b41720, (packedPaletteRows 14 0x2b04098087a100cc02a241710828604c242e0915024980a1c04a9810ac02)) [(0x23a5b0217806835a4067536718b086a79a5b64289641213734210, (packedPaletteRows 17 0x58204a081d0096600b240a9015c482e221710478603c1092029501296105304258112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6254839157385390716b931ba8527329b67853b710624026810, exclude, exclude, color 0x845426374968aa7935671a58058274237495869120613073210, color 0x375747461859408365a21598a4857269845379a120613032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b6a3269475ab57b91204a925ab3087645986478410231712630, (packedPaletteRows 10 0x2f40078804a044c80962415104a8813c30060a0f048)) [(0x9247a867250ba884a7b062456a5b11b076a3b5675613312012340, (packedPaletteRows 12 0x9d004e202304138109c044e0112600924039015440ae1211024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb5573a36ab537b6140893a26b9085746962872a810221741530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a518b5b93581986706927445663975882b6495b910412062310, (packedPaletteRows 10 0x1f400f8023a2054c02a5007240a9011c300e0841014)) [(0x8a4b296b48067a7a84902b746a9170b6832b97165613312012340, (packedPaletteRows 8 0x9c0846009e8415410aa011c80a61213014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a7b92317988b977a02b44650396a828b4a39b9310412812370, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x24a852776b01953476982b698b71708568153967b503312612340 (packedPaletteRows 13 0x15a002c012540128809408598054a002481520258882c42261213014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x4922583140b5868797154879b656074857629a9103231671230, exclude, color 0x65984034607b5a5967a4897675948b2157b84a7102221819560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x673508b437a485592b536087953b0468714b97289821112027430, (packedPaletteRows 12 0x6d0036021b0055440494054902a1815050a82454112a084b024)) [(0xba8378415a9564453406926849107186529653a85620312923740, (packedPaletteRows 14 0x2f4003880bc085e022f00978027a8055042a810f30089403c481e2053044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42833099a88a465638729430195730567487429aa061112752630,
    color 0xa35768a74945982521908a1674950784682a49674903132621530,
    color 0x953521673a798a496473a1419720654787264a59a810223046510,
    color 0x73a12968107462798945a2a8945508647458a1962403132678130,
    color 0x587446a369293a9a7501a37889576a29786768496310421021450,
    color 0x8a7931aa721938436552769418a042678968475a6520315042310,
    color 0x09a8467915259a674845708629472085635a61785a13321021340,
    color 0x2aa3742467596395073854918373861a91459a828560214012670,
    color 0x0a57a2894a9736572864507149a650847427356a8913312062310,
    color 0x3a4797261985896a64859aa576401865798157325620312012340,
    color 0x5a2468a375826995720237847691a48576947356a910113043520,
    color 0x2a3464797885644569a870297198a5176198a2755603312012340,
    color 0x843779a6392687487209a1255649583a75a21498a210162051360,
    color 0x4784351a85637292a82a695369806754879862452510132041730,
    color 0x263579497848654559036182569042768a3198276810321713450,
    color 0x477aa696382569a72635478514a04198a93542185810213034970,
    color 0x673484392357859a04865992578a89627792651a5610134024130,
    color 0x86245527914a3469a9584048a651708567183a626503312912340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2368] treecertify1156_2368 (by decide +kernel)

private def treecertify1156_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x18630784b59814a379a5065297265ba906859461a532231012430, (packedPaletteRows 11 0x26200704114208a0134a026481710498245c111e0497014)) [(0x27b03259a430194bab5849ab28165659a308ba675641862012340, (packedPaletteRows 6 0x1ea0074407a101c900e1807042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x467a954239a873689103485a145860478456a79021123531620, exclude, color 0x762078b97438b1215396459ab55860478956394021123537120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b5a0973640416587564687a19867871ba44732b9831523023560, (packedPaletteRows 13 0x159002c0416012aa017420ba042500aa6015108a8810414020891024)) [(0x27a106b34747965a95b38a50b9283084276657895631125021430, (packedPaletteRows 12 0xbc0425101e810728049204c4806220310888485c12120853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435930a78409784ab527815615a838a654064729a021132621430, (packedPaletteRows 8 0x9a804cc01e500124098904c42262091024)) [(0xb5a38a99a7736b0865209751823ba0765481b29a4916231012630, (packedPaletteRows 8 0xbc405e042f008f4405a042d009e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9723a886b3a9604650471a2497076548167b248515231012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43903758a75849691a16825727a63ab967074819b802231612430, (packedPaletteRows 9 0x98804c100e0413008130058242c11160855014)) [(0x0a1456b3462a796972879ab091b36780b56b59145632234014230, (packedPaletteRows 9 0x9500aa1045042a811540288884424220a11012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x06a2b83875b19737340a8b78434570ab8a67156214251014230, color 0x48315497a0bb549079a5428ab9907821ab85256123385021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b5873640426171794704a5949768a805b696ba36b31123023140, (packedPaletteRows 12 0x2c0416012e8817410ba042cc0222411110888154091e028f012)) [(0x19639425847319ab372354a079b5a086547582b9b507182482130, (packedPaletteRows 9 0x38209a1015041a500d240a8901c42220915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4576a67019a35384b20a5848914617085687995623312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x276519843782058a53a04763398a6074a689a6756514125024130,
    color 0x96576384418a055a79089a6283216204783a45971732115023460,
    color 0x932594a8a409362847176852735185647908a6596001132721430,
    color 0x067384667885a309497a238947a19265a71805469412214012530,
    color 0x436329775420758a875658a03464909a146a45699a11223013780,
    color 0x3a7029627498753669474a50a6584405189584a28511332012760,
    color 0x2a9639a347a64805585987618765208479a472937011223513460,
    color 0x0854376374571614a89630546a458a2905885a977921123023140,
    color 0x3956762440a687945a1a3059a5412079568865377821123031640,
    color 0x7959034378032956624a2681571a6788a508a649a841132021430,
    color 0x45724a667409351a93685083962978a04523978aa812113052460,
    color 0x4250638a7630a748759a6752638598a9540271689814132021430,
    color 0x489a038854736a91542716a039725045869691485a12231072430,
    color 0x2474275a6432a83869135674978156507285a86989011a3031240,
    color 0x45769146083524976a3078562695aa40739587918213221031460,
    color 0x23578463620795375a74a1831894a95684086542a901192421630,
    color 0x540a72840a26191589796853a65246758a48965a9431123037120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2562] treecertify1156_2562 (by decide +kernel)

private def treecertify1156_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x38245b6b947a36ab48170259623ab0495765b7489a10231712430, (packedPaletteRows 11 0x1e201b01114406a04148082208f0c0b8480c141e0915024)) [(0xb9a24393a48476167562a0915768308654746a987510231812430, (packedPaletteRows 12 0xbc801e202f0417810bc045e0126840b408298014420a20510c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2b934b618744932670a53786598506795962ba4310214715230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8a45b09395943ab174125ab6265647b5076ba2190530231612430 (packedPaletteRows 17 0x119008c4046082302118047c014d102a84034104940248096205304898223c109a048f012) [exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3647176951b7a38ab8053b9608574652b76a986210213a32710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59a038478b435a8b5917563ab6864b9702645178b720132621430, (packedPaletteRows 11 0x2e021700815009a044d00aa600f280a90124300a084d024)) [(0x1980ba9a35386b2675b17058b39607548796b8254527132021a30, (packedPaletteRows 9 0x158801c040e008e88134205a0444a02a180d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x378275a4950a3768904ba818945a40951b5849175612237014230, (packedPaletteRows 11 0x1e200f0115804bc015d00a2501720228901440ae084d024)) [(0x468a047b5991372631796b795ba07569a18962545632254014230, (packedPaletteRows 12 0xac8026202aa00d408898044a0064055120a8811c24020881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a925b3946ab747a065186476430a97596a3156231725014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0796ab731536436529a7508249a380794a5372965614215042310, (packedPaletteRows 11 0x5e202b004f4207a0434c026500d10868820c302e1203048)) [(0x0b736569a194846293a4704a9761708562135a786982213013240, (packedPaletteRows 11 0x2e202e8817420ba0825022e804b0c058485411260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x182679a4a73598a4230169793565604784a518270530152621430,
    color 0x37490628a52495a61738562a6188659405186a390840123931420,
    color 0x2884039a373729569774a650976a8095a18a28696511234014230,
    color 0x845319a437a041795227a0566756057489a746830512213683410,
    color 0xa8154063799a34859a17567359849856062451780620132721430,
    color 0x5642a73347830698a096547284507593163a59279811226017340,
    color 0x08421a997601a3675974861a459846a50769a8536532213034210,
    color 0x1a384895a8916357024576571a4760548456a3799420312762310,
    color 0x8967602a3427915a2142589a983a4374890473560410635156720,
    color 0x35a13659a879066289497a58274834a7284a97265601136024130,
    color 0x8373a0854924969256a795816450817a646752a36510243173290,
    color 0x036748a4989436826576a23a59856074827a4159a810132921430,
    color 0x27982a3745a952543640816a89705186753687494910324163520,
    color 0x9454a076852428a57689513561709631a6372894a710234136250,
    color 0x82975a57063878343a509263a97408a5727486515614162021430,
    color 0x2590a7a891346857168257a2768478a9081a74590530231912430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2624] treecertify1156_2624 (by decide +kernel)

private def treecertify1156_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x056b2704280a658b3994b5631563779816032498a6132149142b0, (packedPaletteRows 9 0xf8045a105cc01a4057140b8844c241e048f014)) [(0x37b1724806453b549b90561269ba8a50974498ab2812331091760, (packedPaletteRows 8 0x3c0456011e880d408589044242a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38572041064352459586a968a77869a2a642769012331718450, exclude, exclude, color 0x952a120a76b346567b195a57944683707639aba013221941350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ab278684038927593084a9761b39054b9467ba5562372a041320, (packedPaletteRows 7 0xe04070083802aa102490264049048)) [(0xa725236806954737a965809a9831078634967a12b813214012750, (packedPaletteRows 8 0xac02260096a00940258902c421a1209012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03262948a5b85a9479860ba2680341a94b36556113529041320, exclude, color 0x0815a6a48b5396a59b08a3b77940b1924b86556214632021430, exclude, color 0x05894693725b52a4897607142a098567b458aa4162713036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0468562ba79b042954318593a7214a830781493a5621775031420, (packedPaletteRows 9 0x158408a8044c01a480d202889044422a1817090)) [(0x4b8759a607843a3954905612769a0827128a91575631425021430, (packedPaletteRows 11 0x5601130057500ba205d0806810540279804c242a0493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7561298b86470a45043619297a1307568958a327a813224043510, (packedPaletteRows 5 0x3300690144302e1211048)) [(0x0a7928b268294b451370658b3675730683456719b615421013420, (packedPaletteRows 10 0x2720135006a2055042a811540239014c48262113104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86713abb03799a46408256a7b98240589392a8475612316042310, (packedPaletteRows 6 0x26840d40218845c302e1215048)) [(0x096732812468a47b35b07a4981587ab26b8695745612513043210, (packedPaletteRows 15 0x56080300978029a804d080e820940879805c809e210709028214409220287012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a029598064734651780a58b57240837672483abba13221761350, (packedPaletteRows 14 0x27080d8086c014d100e841540898600c24260a1304898224c10920283012)) [(0xb84095204a78346519b8467294b683970967b23aa713221061340, (packedPaletteRows 8 0xbc105e010e84114088a012c30061203012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0973429b565ba4750bab9156a17089284697156132634041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7189a30a48365627806159a3587420587947562a6521936041230,
    color 0x2945049763a7219163083194375a8856047a8795a416221085630,
    color 0x89404656523874768a30715659aa7801993472182a11223039460,
    color 0x974031878435965a460a8738952a2409116827a56521536021430,
    color 0x5963a49807518a4521705698a13702468432869aa612335072410,
    color 0x536048536734a976901768186a972904a8a941534721523021560,
    color 0x38778a826509957a1096544a157049a8769541385621326041320,
    color 0x49820353642975a3680751635689a7a602876a899812143041250,
    color 0x23a025939083477498894a56457617a306a173525618612012340,
    color 0x2575816a0735298a4349603a9a860945836847159312713046720,
    color 0x271a9875389a0445a641629632783569771694586402134031520,
    color 0x465382a6051978549480a62a764809a62a7965317912331012540,
    color 0x28534766671485497290839138549a8751754296a603112052430,
    color 0x6a59349384653947751860187a224178986274a3a701326021450,
    color 0x819346504a29346505184642567a803792195a879a73221071340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2688] treecertify1156_2688 (by decide +kernel)

private def treecertify1156_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x3b7a58ba56a4831a462807516573b04b976452799710231812430 (packedPaletteRows 10 0xb0217420ba0835021e5015110a8845441122041044) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0b36ab6152762a753ba40761591708562ab678a454213013240, color 0x08a75594a683684425790746811807569753865213312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x472b395717a49839568345b0a26087546569b8326b10213842710 (packedPaletteRows 12 0x4c015d401e840f40299402c80862817120a8845c41061813090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x710548934a7656a799860a12804957916478556232136031420, exclude, color 0x0829b26193763b89b874075a17085639a7b62a8464312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a975a7325948874648907685a2807561528b67b913321021340, (packedPaletteRows 9 0x1350059405480a6241310898820c40921207042)) [(0x3b7956a905943b274a17565136aa4b79046751288920132621430, (packedPaletteRows 10 0xf1001440ba105d022e804f28098884c42122055014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95417358206731b6a380946748a0895a6843a5977a12253048210, (packedPaletteRows 9 0xd808aa082d022e2403110188454240a0857024)) [(0x65978895046b37b54a70322346a3049a5173a98bab21167021960, (packedPaletteRows 9 0xd8805a202d02168051280789024240e0483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x74b190b368539a3607969b37905a64257864156142251041230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0783449b960a2a8b176852a6b9564a890b2a56495831132021430 (packedPaletteRows 12 0xbc013d400a840f4087a0124a026481120238845c109a0483012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x14719738a0162b30ab9a49670b46973a67b2456239a12024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x26704516987a238596348190a9354608547789654a13221071630,
    color 0x95a0951847a0163867230479a68708546647953a8612213432510,
    color 0x80069418352a47968a47905a4867208562756198a913321721340,
    color 0x275953478309655478a3616a324498a60a1687240610221417530,
    color 0x2a7466140987a945079a5256714850a7434287569813312026310,
    color 0x82a4a539a62757861345902659460854795374867401123931820,
    color 0x688325940679187294a407122a594978a15475364310336165820,
    color 0x2597441887a60939861879a4649855276a2671355603321021340,
    share 0x06a74b49938b1a297352986056465b78138259678710342125340 (packedPaletteRows 0 0x0),
    color 0x72a03486304857859667526389a97864026a71985914132021430,
    color 0x6898775349a76845540391239a5371068a6389270210224143650,
    color 0x94a76427852615a9897053235a93a5784673481a5601126034120,
    color 0x4725a66307148654a2675979368049a1838942519510235132470,
    color 0x90778650a8392946176852615978654704285169a534132021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 2816] treecertify1156_2816 (by decide +kernel)

private def treecertify1156_3074 (α : Type) (reject color : Nat → α)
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
    color 0x0a524898649346573a964257908a1170856673a85971312012340,
    color 0x859239a76430674a14a82751a7365450876625989a01231812430,
    color 0xa948051167796a347a52768063498057184354294821332025160,
    color 0x784289a39667341576428051a34595078469245a6a01231512730,
    color 0x093288a46917353786247590589a4710856159a8a546312012340,
    color 0x60528a387434185693464a59207684a0756a67985012312712340,
    color 0x69a763884608951a598aa34092a47209648375464712513023510,
    color 0x050398268943987a16754051a764575604894a678421231a12930,
    color 0x456673125898a30154041a37a3982702598375468a12624096510,
    color 0x674527a379a39548932386a48634115067996875a901412012730,
    color 0x07358a46876a346a594681509576224098738759a012321921360,
    color 0x0a0255843549a7839442579074a81170856273686a91312812340,
    color 0xa46353a8845609186a97025165873098a765a9787021231912430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3074] treecertify1156_3074 (by decide +kernel)

private def treecertify1156_3080 (α : Type) (reject color : Nat → α)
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
    color 0x098a34545261937a7986708519884205a2a178495632716012430,
    color 0x3768759648a06437844170255a905286929456189a12331012670,
    color 0x869a62317a3519945720786454645076932679857a01312852310,
    color 0x0a2798a7316859437628506752a798054962534a6514316042310,
    color 0xa67908a74985341653762654a043a082749437983912115052760,
    color 0x278023a4399a84758596a96470651837537159625614a12012340,
    color 0x04073a6645356a89a78445708941807569a532185621312712340,
    color 0x748859a64150a317340617a2a3997042323576843912896026810,
    color 0x4345267a857a94875a930462286160528659831a7901319213540,
    color 0x4783084605a374a976941a5685967925023651875612321021340,
    color 0x65a7895404873a3649a0248545618097687536197921312012340,
    color 0x2a1093860657347a94176852569897a6062415899043132821430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3080] treecertify1156_3080 (by decide +kernel)

private def treecertify1156_3088 (α : Type) (reject color : Nat → α)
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
    color 0x204a76835759a604854361968426398a771952388a10221317540,
    color 0x78401a3395895a6538a6804a6979073a5235a4695612412024310,
    color 0x03714468239a65687a1570a52747208569a153785984321021340,
    color 0x36a7629584a9780293454891248a5071485574368510623136720,
    color 0x28713a5954345907a97449a878462865762937a55601321021340,
    color 0x849653a58332701976a9287a645a3068994267810710452124350,
    color 0xa96396a67878450a5445195398202716824871638a10324123650,
    color 0xa86482a6346539193506577459a3504685a837149721721018320,
    color 0xa75568960278a4896443513a27568091724931689710324123650,
    color 0x0a5a92a7761354847648506157917085658962a79032312812340,
    color 0x5a39439a84a5071a4527567286346897065792189701231612430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3088] treecertify1156_3088 (by decide +kernel)

private def treecertify1156_3104 (α : Type) (reject color : Nat → α)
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
    color 0x7832849562947a45305682917a61408676a17359a502315613420,
    color 0x398a4a712540684564a3598927a72816016539785001325623140,
    color 0x86745a0539205164310697839468a7839a43a972a912152428160,
    color 0x4746793a3628650154893547951a4896a36891a21a02712023640,
    color 0x3a820a38469562734856412076a07946373514896912175051820,
    color 0xa89438294710347a655069384a6076548756a9815621231012730,
    color 0x9652a31138698745340761864925704687284659a801223743510,
    color 0x53804a76801564792763596381a498760a6945289a12312023410,
    color 0x764252895208734a83a61937684963a80a5879141901521346520,
    color 0x61354a933571065804821a764984069358735a49982127a072310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3104] treecertify1156_3104 (by decide +kernel)

private def treecertify1156_3136 (α : Type) (reject color : Nat → α)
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
    color 0x376756144307a294208a5958791096a749a483268415312026310,
    color 0x7894526385248aa459073a91628195a0718673549610423173520,
    color 0x9a774326358604428638497a19a8751762178a955605213013240,
    color 0x286073a987436aa4817249616453a8960637952a5910552127340,
    color 0x496623a245031878a974691a684570648a1845728935112072530,
    color 0x848623aa9775166435908454789069851935672a2710223153640,
    color 0x985475063465643803794aa942176a95152a71862a10223137540,
    color 0x86a291570439365720458aa961857064992a38567841312062310,
    color 0xa836995a7503267504917a3a8495076486947a854712132021630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3136] treecertify1156_3136 (by decide +kernel)

private def treecertify1156_3328 (α : Type) (reject color : Nat → α)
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
    color 0x2058374662581a369a43a980a8729596781674359a10324154620,
    color 0x2a097579341856438a8274a07598a075668a32950a16312512340,
    color 0x27a689365639178749429a8065404381739742a1a510552142360,
    color 0x2a998673357618785692a48164a5670484287a951a03112052730,
    color 0x87435968a94625544396102769805816752391786810223173540,
    color 0x267351649307437a906852a987105648a72a89545a81312026310,
    color 0xa05676396854789a2a745052397831a6997428164610234132850,
    color 0x517a8462a937837a41859075264270856361a8579a04321621340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 3328] treecertify1156_3328 (by decide +kernel)

private def treecertify1156_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x39450629a28701a54235a67489258a799a384067435841716016320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6146] treecertify1156_6146 (by decide +kernel)

private def treecertify1156_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6148] treecertify1156_6148 (by decide +kernel)

private def treecertify1156_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7459982aa560618393a54629087654407a85238765a871312012390 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6152] treecertify1156_6152 (by decide +kernel)

private def treecertify1156_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x506134977a4832a05a976a164486a90657481745869952132821730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6160] treecertify1156_6160 (by decide +kernel)

private def treecertify1156_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64962a38534701a59544980a632794057863a895621871221013540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6176] treecertify1156_6176 (by decide +kernel)

private def treecertify1156_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x716913a856245293269985713249588a0652458367aa70341041690 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6208] treecertify1156_6208 (by decide +kernel)

private def treecertify1156_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x45a2067966893a437657482505938780159323a84199a1214032670 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6272] treecertify1156_6272 (by decide +kernel)

private def treecertify1156_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x80193037843278a7a59a14690546a90675489874162652132a41730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6400] treecertify1156_6400 (by decide +kernel)

private def treecertify1156_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x28103739a034956659a71685256a97876a40a2514899a4132021430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 6656] treecertify1156_6656 (by decide +kernel)

private def treecertify1156_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x38792a6459a543783464285905194617085626a9817a50312712340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1156, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1156, 7168] treecertify1156_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1156 : Classical.choose (branch_form_goal 0 4 [524, 560, 1156]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1156] [1296, 1312, 1344, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1156] [1296, 1312, 1344, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 1296])).mp certify1156_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 1312])).mp certify1156_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 1344])).mp certify1156_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2066])).mp certify1156_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2068])).mp certify1156_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2084])).mp certify1156_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2114])).mp certify1156_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2116])).mp certify1156_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2120])).mp certify1156_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2128])).mp certify1156_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2192])).mp certify1156_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2240])).mp certify1156_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2306])).mp certify1156_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2308])).mp certify1156_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2312])).mp certify1156_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2320])).mp certify1156_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2336])).mp certify1156_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2368])).mp certify1156_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2562])).mp certify1156_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2624])).mp certify1156_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2688])).mp certify1156_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 2816])).mp certify1156_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3074])).mp certify1156_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3080])).mp certify1156_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3088])).mp certify1156_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3104])).mp certify1156_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3136])).mp certify1156_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 3328])).mp certify1156_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6146])).mp certify1156_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6148])).mp certify1156_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6152])).mp certify1156_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6160])).mp certify1156_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6176])).mp certify1156_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6208])).mp certify1156_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6272])).mp certify1156_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6400])).mp certify1156_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 6656])).mp certify1156_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1156, 7168])).mp certify1156_7168 ht

private def treecertify1284_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x915a486737955a3b2846504927b87347a68286a96b21031241530, (packedPaletteRows 15 0x4e800f10138081a405d02226011120b884041416088b042362002900d2114848)) [(0xb3916a03652804a52745657839278938960947587a31124041620, (packedPaletteRows 21 0x17c00bd005e402f10178402c0435200e805530019404c80aa2415110a8845440960284c80860442a009280e908)), (0x0a915382b678248609465649279327575308376a5721134041890, (packedPaletteRows 20 0xae005e202a9015420aa0855020650170c0b8485c210a084d014b6205b02296014a80b5205a50292116848))] [exclude, color 0x0855736447a2390627a49b77495b95a01a384b8132112025370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x432688bab7a3140285ab60754625179951878b45a031024517320, (packedPaletteRows 21 0xda004c101d080e804d28019203480a22411108b8605c24261093024980a132025840cc0895803aa0192416908)) [(0x98556ab9329821407173607546ba489654846b357431221018390, (packedPaletteRows 19 0x47002704174088a0154c00e5015140a890544412204d0842824141082028ac20560432a01d2410908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71530a67632836958a946544972a2a379a53252041021417360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43678b016785917395835467926835b72439ab0021124524360, exclude, color 0x2a836799687b3a3b640754678ba44378b3482a4101221018360, color 0x69970834578243a3218796542b7a3782238595a101641026340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57936804685741963a3410654718b24107892ba8b721325025360, (packedPaletteRows 14 0x2b04154207a043d00a2600720288904c4092085502496404b08215014884)) [(0x5477aa8b26383604984a705648682135267b16379012014215380, (packedPaletteRows 16 0x5d002e4012804f280392054502a2215108a8815c109d9012c20958052a0252416884)), (0xa4659358178a93076689a056488a12451377249ab021026125380, (packedPaletteRows 18 0xf20158044a20250812810f40239802c808e20530c098284c111d9016c20b5801aa02d2416884))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x41a8320b65243794a98354a9b759935aab53856012812012340, exclude, exclude, exclude, exclude, color 0x51773b0ab6882b453a4805647485407869473a8212316016350, color 0x871602344b735a7945986505a9a952679451b0a162031261430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x546930a1374723982a8479446586509aa376597012112526340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81937649958408a365a78067457b259a248236a7b531021421390, (packedPaletteRows 14 0x1b20118081a4034481a21130904824241096049501496101302014808908)) [(0x412b8a7989a6a403736850764579a485298234899031021621370, (packedPaletteRows 21 0x17a004c100d202e6017280b9205c80aa2415110a88134301a090d04468215b102d8404c0875805a50152416908)), (0xb12376897b8408a368a7406745249a792b8536b9a931021421370, (packedPaletteRows 20 0xbd0036402f08178081a402d0096404d12068842c4092088904298124c0515840ac085580029015240a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72418963ab451a83638b3483b574564786b1740012052752130, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa973465b3901a713b405746754b9546862ba349221021615370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03567269a488b45b3687a0b3147365830a49854a4912112072560, (packedPaletteRows 13 0x178203a0134a02e240b0847828441226084b024780a2b08296014908)) [(0x0265715894a6520b37a8143774a6b485a20a8b743912361028560, (packedPaletteRows 13 0x178209a405d080a811328059010c480620510909842240929810a920)), (0x0254836773964091374a8543946a8b76581893175912062182740, (packedPaletteRows 16 0xbc0215202a8207108a8485c212a0a1704468215c092a028ac2056045ac02d2414908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5ba30794720586739a0692635469a74391743a4112251632750, exclude, color 0x025676946895534b7803414378a870659745689312112027630, exclude, color 0x0b5816796b2a23454708b841966750b979648a9512812027510, exclude, color 0x0258796b8396a495413a0b384a564b386b3a739112062482510, exclude, exclude, exclude, exclude, color 0x07869577b5b05421b1365638a22839701a387a9312691026750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32846835b3810976274150674594ab5643867a43a921021518320, (packedPaletteRows 9 0xf82088815c111e0497014a64053082d5000a40)) [(0x31b78b99a86803a4749a706845a9224b65752ba96761021421380, (packedPaletteRows 19 0x1e800f10078202c020d2016804b202b8a05c482e220b10298484c2122090ac80b6205b08155000a40)), (0x2abb5136a17703a493745068458729836b74267854610218213a0, (packedPaletteRows 16 0x3c1016012a8415410aa045cc02e501724049014c09260296c8036204b08155000a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x851a7689564930423692079382874a867546570132019215630, exclude, exclude, color 0xab9107643a8423862b3915784a37b9a6985b768012042721340, exclude, exclude, color 0xa65239797b048a7496085678364789b33a64b5611221a032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x823750a3481a9463245b69571675857906a698759a21132061430, (packedPaletteRows 18 0x2300954402a0815009e5001110a8605c242e0a15048a82124092e0296c80b6201b02115012a40)) [(0x92376a46781056974458402a14793b09867395b258211320316a0, (packedPaletteRows 14 0x2f0095300790144442a2117084b82224092e0294c80b6205302295016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47a59a2517079653a8859649867a308167b3861132214042350, exclude, exclude, color 0x73495a1a68b863455067aa82752047686a48286031123721450, exclude, color 0x513a3596a7b7624524785a79b484ba696b4a970021031241650, exclude, exclude, exclude, color 0x075a47a35828a39682790415649670453645764112362025310, exclude, color 0x4875ab635250b87aba472294860749588745336121331014520, exclude, color 0xa7438a4721a6039206758658197064a35483738162512025410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a7b91a935738067a9b0684568279468237238978041021421350, (packedPaletteRows 18 0x17400b8205c0455202a8815410aa045500ae5007240b901344226121308448125b20098106a80)) [(0x61839a8b53772089753067455279623694849b638041021421350, (packedPaletteRows 18 0x1b40178806c100d202a6015120a8882c422a20570c0b8485c211e088f042a640430821810aa80)), (0xb37598a23a81405651905746482577693a8a83699021021618320, (packedPaletteRows 14 0x2f8017a00bc405e081301178043a102c8092210f084a8213c091d900ec20))] [exclude, exclude, exclude, exclude, color 0x4163895573678928346574662941584127483a9001227015360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6389457796a12a5b7a30564782719231458a45935401026126370, (packedPaletteRows 11 0x5e080e901742049802448122111048b8124320218416c08)) [(0x954b37a6a85210745960754682a451034a873489a631227018350, (packedPaletteRows 16 0x9c804e202301138046a405cc01a5017202389014301a1085042181243202d8416c08)), (0x796b45862392107145b07645a84763054688b5395a31221018370, (packedPaletteRows 14 0x27800f8209a104d04268111402498034a02a2109102282414108e0490c08))] [exclude, exclude, exclude, color 0x092a4793862610513a88649b945859b68562a56241351012340, exclude, exclude, color 0x37281a4678b389ab69056479847b413849a3656201026124370, exclude, exclude, exclude, color 0x097a389384741959b75062b6a36450874185a81152231062430, exclude, exclude, exclude, color 0x075379984a61531398a78492a7845079a874956221351014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x057676ba335694b94188495013b2728916742758b921035812630, (packedPaletteRows 12 0xaa402d0812404714078905430221215084280a53101d8414c08)) [(0x037b26956851a349457498b013b5968971572546a921034812730, (packedPaletteRows 14 0xe9009410b9805c901e40451102884443022091104268123405118414c08)), (0x0a6467b17753926945ab905423b4a3890675469b8921135031620, (packedPaletteRows 12 0xae0055202a8205408aa013c9016205709078243c10ae0296c08))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x027175b866a807a4b6b94a2938248470634ab49321136031720, exclude, color 0x08753604b5091394a894523456189450b5498a9721237172830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08416781598b5492ab570b3a97375a89978a379221031531820, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x984741673602a393b560674552b97235478b3458a781021921360, (packedPaletteRows 16 0x9c102e022700834808a1045021a480f202489024422e204d048b8215320118408c08)) [(0xb3491a613602b3845b7068457289a2354875a8b989a1021521360, (packedPaletteRows 17 0x178807c045e010e840f4083a014ca01a480d14048902c40aa121508468243b201d8808c08))] [exclude, exclude, exclude, exclude, color 0x3b9a19b18247306783b674567289238a48b3a8a061421021390, color 0x6851458a674206379a06745a271891a82378990331025421360, exclude, color 0x5324193167b34586a9057467b45a9738a7b3964201621921350, exclude, color 0x0731a958a8470387299b7b4179491a303a98556221548041320, exclude, exclude, color 0x094b672683a435797a0b5216b749a0b2ab57656123513032410, exclude, exclude, color 0x3148a52720ba589738596687a449375b7a6b356021641041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37879a15029a644583068a86131075696498756241a72021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a388359b57406b916a9108645b4a268347736b21921021428350, (packedPaletteRows 11 0x2610170415480aa083d008e501110878814c24261089042)) [(0x418a5b33875206b796758086457a496b847b974aa921021421350, (packedPaletteRows 12 0x5c801e2006901740289012c420e180708428221410a60493014)), (0x67471593816826039b9370864558a23546792b47a041021521380, (packedPaletteRows 8 0xbc103d202e8413402394044902e2417024))] [exclude, exclude, exclude, exclude, color 0x5407984b3850a864793186a735249ba5ab63236121023125480, color 0x3485206675441ab318baa58b76792546a6b4856021831012430, exclude, exclude, exclude, exclude, exclude, color 0x39a7541456602173267aa9b4655879147431ab9012352024360, exclude, color 0x91784b63916408ba79087454a7ab723623a6987321029621340, exclude, exclude, exclude, color 0x01a8975623794a6437586407564531a7867a5a6321028418320, exclude, exclude, exclude, color 0x386987b76920456ab10854646725834772b3950191021428360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a52b0b38198b765457092414983574068879426921132471530, (packedPaletteRows 9 0x15a00a98054a02a481120298605c242e1093044)) [(0x37168a0653928b59a4509427b9a3457406895b26ab21132871530, (packedPaletteRows 10 0xf080d4800a083d021e80432808890444222204d090)), (0x9b843a0154ba85973452987063a9b07846558a427021132621430, (packedPaletteRows 12 0x9c403602270097410ba010ca016404d108a86054141a0915044))] [color 0x2783397a584103a4bb8ab2747b59835a952a856041251012340, color 0x397047624790931265b4957a563bba565b28a8a121034514270, color 0x39082b77124a853b69571608736945971b564a9142032152430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67a49b13b827364a46a48ba839386057867ab9b021132021640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x456a59871a08139708645695473269477638418231021426350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x593a17686a54093683a07546a96472375487593ab021021421360, (packedPaletteRows 9 0xb8205c04452026841341089403c80a21809042)) [(0x247a58b37261028841a08645b5679965437a78466031021517320, (packedPaletteRows 12 0x2c044e0112811540239402c48162053084b8245410a20493014)), (0x6374a8b258310374315076458b6295ab468ba8969021021518320, (packedPaletteRows 11 0x36801b10094203a013cc01e4055140489054442a2117042))] [exclude, exclude, exclude, color 0x28584633759402b5670754664b850b48a46b77a131227018350, exclude, color 0x41682633289a97a5746545a982896437957a870031021416320, exclude, color 0x0b25a863ab3a496a4b6059653b5460874891689112231052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x675189975841891706547a49682365484863950321021426370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b71685395a2068437753944325728739037498a912461021860, (packedPaletteRows 13 0x17a009a2045081a811730059404c902e404311018812c21260905024)) [(0x0657269b345a806a34883a9774b3918ab9098b733921562012560, (packedPaletteRows 15 0x56081a8113402594024901640491402888144092181109048280c11120843024)), (0x0a672654b35b806946358b74835a11839b0b341a7912412082650, (packedPaletteRows 7 0x4d082a820724069014c48161207050))] [color 0x08172646535a804537143abb43a18364ab38749712562072510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a78652985940ab384348574739746a06b39149112312072680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4a9703596835862301534a76459758a274926a791a01126827350,
    color 0x02487493183a7359a6581576406a98227189a678a631024124350,
    color 0x56904712432707839a6899486538a642786415648a12035152730,
    color 0xa6237598768a03415489705647147a931589a5388521026126370,
    color 0x796684a5158302937a438057462a923647834a688951021721350,
    color 0x81263375256aa798379a4564948a2469587a38945001021416320,
    color 0xa428034658713a486961556740697a2754873a290821021517360,
    color 0x0877432a84613a587a9146505a36946a287658949521031216430,
    color 0x046715a34388940a9768546a97a8232a68028a756513125023140,
    color 0x032a45897457369a88a71689201693549a1675645821032162430,
    color 0x689478a137620386a95a406745a49325478a29377451021521360,
    color 0x314a8542a9570298357896458652a4286a7973a46901321071350,
    color 0x024a79418564683595956740927a16372187396a8a31025127340,
    color 0x7433486829701961574067456a897593468a28539621021518370,
    color 0x385604757a4102563921aa79844a958782a606896921331017250,
    color 0xa24382a3576783958140674596a5269a4384386a7011027516320,
    color 0x7a4a156616028398934067454259a235478985a75831021721360,
    color 0x794361836602a395a7906845895a73254872a978a541021821360,
    color 0x85944235947609a1336a703827a369817a5966547a21052162430,
    color 0x964885a3a7510237874a9086452142319876473aa751026126350,
    color 0x4850398a697623a71157a645872592380677a9489a01124624350,
    color 0x75681492a17802a369a07645a2654439758583799631021481320,
    color 0x628513959160a48486a076457a586a43298283599731021421360,
    color 0xa4379856882603745a7086456924a235467534a97011021921380,
    color 0x170a63889a7352496784a567409684a573849358a021021521360,
    color 0x85a093757684836a2369267540467249178713490912015215360,
    color 0x6726895934830147654a905845a3908a5675876a7a12231012690,
    color 0xa569143961a20754a9607546876a95274382379a7031021421360,
    color 0x4690254730916a56498537487a81387623935764a312015297610,
    color 0x170567893362895893556740925842367486873aa041021421350,
    color 0x8214aa31940963876a906745295673762489378a6851021421350,
    color 0x6a179a3953027867834086459465a2684974a8398951021421350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2066] treecertify1284_2066 (by decide +kernel)

private def treecertify1284_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2146705a3924ba8479857789638a936a894479825610612012430, (packedPaletteRows 22 0xb20078803a405d10068107280b92034808228170c0a8425c142e0917044a8125b200d8416c0855805aa02d2406908)) [(0x412630583b9ab45a78a3b7526397a36a48527b4a5610612012430, (packedPaletteRows 18 0x1340098209c045d10228403408690104501e2213108b8284c122e0884c80860442c025240a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4326a0b7354a694797b573b891631b5474b2a56210912012430, exclude, color 0x8a64253748a63702b324357941978a5b9a45697210116065230, exclude, exclude, color 0x014a53737b27368498b708a682a58ab72a46556412531012430, exclude, exclude, exclude, exclude, color 0x419826a3906b74a3787b9839ba6887ab28ab656310412012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a6302b7b42b94a8a7b61649727996318917362561088a012340, (packedPaletteRows 19 0x26082300474803a10150202280f084b8285c112e085302456402b0815804ab0035402a8095240a902)) [(0x419870a332b675468ab479654b28bb73665328975610215012340, (packedPaletteRows 15 0x46801320078807a20550806804114098884c242a0492c8096101b008d6010902)), (0x2186307934287954aba389465847aa967896a2375610512012340, (packedPaletteRows 17 0x17820ba100d009a500f24008a05c481e1807084b8125b20298416c02358022a02d4056902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48a3586936707a51573aa478372925969582660161024124530, color 0x821b6787b62439089483a9237561ab3974b1853120413096420, exclude, exclude, exclude, color 0x82b7745615457603936b3987aa89b8959368b46120123021570, exclude, exclude, color 0x512867b590b574839527b86468a39b978b23464310412012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2198a7b14690764b7293ba7264a899b86a3876b95610342023140, (packedPaletteRows 18 0x2340058024a400d0806805128008a03c420e12150425610230215804ab0035012a4815210a902)) [(0x315827a947a0346a9659a267b891529a764258935610413032410, (packedPaletteRows 21 0xf9003c105e022e810f300894044901a404114078843c408a1097048b61043022d8056b0075015a48292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x378b48574b6045926aa243797568566ba312556110382023140, exclude, color 0x4831730a69849b7526ba83729b4a79a87b92656012143023140, exclude, color 0x36497108896247298439775168a497487236556012513023410, exclude, exclude, exclude, exclude, color 0x0738a424693948a91728a928676208284796b56117a63032410, color 0x20398755748b705461829398644956769243ba4110231632780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x834199a479b201653a57806758568377a9b627a4ba12034524130, (packedPaletteRows 14 0xf8011a008c40550806500524098904c44262105048b6205b022d5000a40)) [(0x6352046b9710417381ba858b6a832a67496a68249812035425130, (packedPaletteRows 16 0x3a405ca02a4049120588824422e180b090b842041406048b0125640530825500ea40)), (0x42316a93594704a31b9160576867ab99a6456b248a12035725130, (packedPaletteRows 16 0xbc1026020a8405408a89054441e180f04478215c09219016c4086101b02215000a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a694543289135653a256745ab9689ab39ab8b8020412012350, exclude, exclude, exclude, color 0x25491837809a46758601593632754579a75289b316021621430, color 0x59a49743a9016357765337628b73a965a96458a120412012430, exclude, color 0x4269a37835037a9435675a88a562965a2a46756110421021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4628bb993b107435a39a77945ba761726251769a5610325021340, (packedPaletteRows 18 0x1340098804c1035201a821130089404490224041140b8905c40a61090c8086204308158056a02)) [(0x26873b43b5804ab5645b7918a7a78172687216355610325021340, (packedPaletteRows 17 0x94206a083502022813110b8814c2406109305098094b20118810c2096014aa0254812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x34762a7846108234998b718b69b57b159b67256210348021340, color 0x04152748a534b6a9a9383906526797057a8526513821a012430, color 0x42835799a147a683a9541408986478637152a5601237a021340, color 0x251830779b583b64a7939ab657637b3b64a9746150419012350, exclude, exclude, exclude, color 0x034958292b798443b66a750a8676b9286495356112513032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a2378968b89b602ab3439254b4a64184563747110519035820, exclude, exclude, exclude, color 0x41730b384294759b858a46bab827161758a3256620315012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5798bb4964208657145615b9a2893374624368b71710231032450, (packedPaletteRows 17 0xb8805c043d081e811128008a034442a2113084a8241404a99014c40360152a0294814a02)) [(0x28670396b3515a6744554870b7258a1b6947a6210a13024123650, (packedPaletteRows 19 0x47002700514808a105d0222804730038841c40aa108304898215409260252c8096204b02215010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x832a06b5467a795845049ab15936b67683a419b213024123750, exclude, color 0x2a68b6334850ba4645487152a8b1969836b210a513024123650, exclude, color 0x92448866850739b467675b2948736435179245a130521021380, color 0x0368573a964296459a5805279825766784a51a811302a123690, exclude, exclude, exclude, exclude, color 0x37568768b42185079a4152aa94b3b547724b654120632016730, color 0x7260371985895445548609536aa71682a34710a613024123750, exclude, exclude, exclude, exclude, color 0x028559a6b118a04945b869b6a77526239b65a69314023423510, exclude, color 0x7915a03b17648945673819287a857653b862920014223643510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x674975482a3018638692567441975b5941935278a530812012360, (packedPaletteRows 15 0x36801b010f4202a084ca0162417084b8221c09099016c20b6042300ad5014a02)) [(0x369a227ba54013687467a925417581795952ba765640316012340, (packedPaletteRows 19 0x1e200f0407802ba4045082a4813202889014422e1817090b8424409219012c2096044300a1500aa02)), (0x14887b6723a07483465ab2469b14a6b572a538175630a12012340, (packedPaletteRows 16 0x9c044d020a8057300b8904c422e204d08498241c09099010c2086042b00955012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x05772853429a48461a98056a83252705a687265131436012430, exclude, exclude, color 0x812430794586936978857a7465768535a647956210312024310, exclude, exclude, exclude, exclude, exclude, color 0x9247a4413808673b96564a7682859a5213ba7b5130721021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x14672a845b0718b33564b95a629496a7ab85756830315012340,
    color 0x17898aa48b0a5437462b461b74583567617ba56320251012340,
    color 0x26a08745781b53318b792688754ab29592a7156430341012340,
    color 0x234b988b07853a9a741a754589aba7937b12865130521021340,
    reject 0,
    color 0x2387a9b8a7303a874b4849261671499b9236b561106a2012340,
    color 0x4a35258398a04b358b1902748b87a992a55467a121034912530,
    color 0x279510665343475286a3319a69a6481945897a8014223071560,
    color 0x8219798327404569a684450ab46506a55927665137312012340,
    color 0x9345207b5242763a43b6693769a116486a495ab017523015420,
    color 0x1658a9784902943674384867a9a245892a57956330126021340,
    color 0x4325a84796037b588b49b79295b49b257836565110128021340,
    color 0x052a749695a63b3745982b04b7a9ba592367565113162032140,
    color 0x287b49431aa03857985a72b8939a8459b792a06151032421530,
    color 0x0748b543176a2345a567258607b89872386b756121346021340,
    color 0x795a841a734368a53945842842172607617ba56021365021340,
    color 0x849246578a0217a6ab9a73573684a1b63759665110345023140,
    color 0x4255a717349a6b6395374a5924b78627ab9367b010123024150,
    color 0x01849a6327546a879576091a45b9950a2a7b556312346012340,
    color 0x38b45676297504564961758a851398b77386bb4120234031250,
    color 0x423968750789538a947481291674a9671a6b556320168021340,
    color 0xa4967836a421830b49737948a58397b79a5468b120216016230,
    color 0xab671a942132570ab8498a2b6564589726b87471303520513a0,
    color 0x486097135432a5875b9ab90a5b3478b4875949721a132021830,
    color 0x58963a395401367845278698694a475676941a7120231012530,
    color 0x03868334a7ab061b7a26987a78417b389178a56421246012340,
    color 0x5a6b9547086243319628a5142b85a698821b69613034102a340,
    color 0x2a74566b54098521a63954a836b492683b8a68412011303b250,
    color 0x389236467270184545067896798389a652961b9142031512430,
    color 0x17743865396b94a8b6250878b4713b8798b3656021246012340,
    color 0x362a58476b504359a6089518ab3246a1b219a90142035128430,
    color 0x25783784094ab568b4465b7927688627a176856130321021340,
    color 0x713b65930935a44b7581472a749b91733a76956210662021340],
    shareMany (0x961a047b2a8146735982859a47b9575868a512965630342012340, (packedPaletteRows 18 0x2f10118026a4015041a8115300b94004502e1817090b8420c1406090304478121320058402c08)) [(0x147ab24853606543459697a82913a921678a26955630815012430, (packedPaletteRows 18 0x2f20038022a042500aa6011280790104502e2417110b8845c40a6108f04276403b081d8114c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97842ba329348745057895b93a74562a8591bb5101032a12430, color 0x41803a682765a972287a17568a937617a358656320451014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92607353557ab646b7941860853491784a4b7125ba12036421730, (packedPaletteRows 12 0x9e0046022700454202a045480aa20470c058225404a1840cc02)) [(0x13260378b408563ba697a592a958726959b781a6564843b021430, (packedPaletteRows 14 0x780038083a044d00a64057120088854421e120904228121308098104c02)), (0x78930b7652369a494a3b7638a5397475618465ba5610152021430, (packedPaletteRows 17 0x58407c1056021f00514802a2045082e821140808a05c240a0a0504298120c04898404c02))] [exclude, exclude, exclude, color 0x897246b50b5949a8a2b645649a1a8632b5a6965130312012340, reject 0, exclude, exclude, exclude, color 0x25b809b727936aa3659a465a7869873189ab246150312012350, exclude, color 0x2388a1ba0746359a74415786527b2373518a65614062a021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42b5a3359a84973480167a517b17387386b2460012954721350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x714ab4853032b8a9b878a1645274627563168a756560321021340, (packedPaletteRows 15 0x4e080690134204940045026241711058845c40a60492c8096202308258112c02)) [(0x0b784a48b32a60729581276978495938761375ba5635142021340, (packedPaletteRows 14 0x2f8015880ba105d042e810d402a940448092280d10218484c21298812c20))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0b1839725579084936698a32369b74688427556142571012430, color 0x4178a384a38947b5372ab966ab81b879213a856021647012340, color 0x57130678a3a5949456a67588958963293687446120417012350, color 0x21883972aa3584634a956ab576457875a62b856041672012430, exclude, exclude, color 0x028965b235b94b9873a40a945789a5317528956142163032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0388196b473a4a9691a8073a96a7986b2918756272431021430, exclude, exclude, exclude, exclude, exclude, color 0x1a703418897a672928a96a9745972a859613756430641021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b2746157a63981229a843280a869589a4375469617053437120, (packedPaletteRows 12 0xd0056020a841730019405c902e404f1086860242406108d044)) [(0x7b08a3242355b9718852928b9019a4291ab365476014013473520, (packedPaletteRows 13 0x159007c103e022e900b440ba0454c0222415110a8812c11220487012)), (0x790924683a4b853021b495b7916278aab98375464a10321817320, (packedPaletteRows 9 0xf8806c0435022e4817140584834122e0855024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x347941753b02963a68b5a8b196b7865aa564756210732021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3648b97817a074b63943a1984aa4979282ab13865620126021340, (packedPaletteRows 9 0x7a00bc8035201a8401140b8905c442e210f024)) [(0x3a8a0737264158b4948396b53a263987ab4528695610215012430, (packedPaletteRows 11 0x5e009e9009420aa013ca002281710278480c11060849024)), (0x670914738a5978306ba285497246584a62394516ab10312624370, (packedPaletteRows 8 0x2c013d0816821712098604c12260897024))] [reject 0, exclude, exclude, exclude, exclude, color 0x83136087b525b43aa485793b712867471a28556021465012430, color 0x05827397ba1b802969a897a364657b36275a8a8215013613290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98663735b421450678594657854ab874478b3a7120123023150, color 0x06925a3a25793618a67109aa859805845291656432431012430, exclude, color 0x831563490b9538245b9b81679aab28198b64256420136021430, exclude, exclude, exclude, color 0x97b3a8627a1308b467a8639295147587a546256430216012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2493098847b1ab75363b8724a754835677532b915610251012340, (packedPaletteRows 8 0x8c4016022a811328008a034482a2111084)) [(0x1984023a9b7657b834532789b789a721628a9b455630415012430, (packedPaletteRows 15 0x56200701038026a2054a01a480520208a034302a1215084682834121a084f024)), (0x837b97a2a9312a0854507486b48295746a6b83716013021413520, (packedPaletteRows 10 0x2720054803a044cc0262413110b8844c40ae0915012))] [reject 0, exclude, exclude, color 0x2397b04735b51a928aa789449a7bab189257356041253013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x759467958a6098a23585967a178527168423a03124013614250, exclude, color 0x28507b639a19a485432b79b863a86574629b856310461012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843b647962a0983b78a265747a5b65ba61376258a510312012340, (packedPaletteRows 11 0x46802310118084a40250812810114098482c211e090b024)) [(0x21b193475360a68a8578a5273978164914782a565640235012430, (packedPaletteRows 16 0xbd0056080b01034101a014cc01e5017240b901045026241311098813c210e090d024)), (0x4863b5997540b78394a7986412746a396286735b5610215012340, (packedPaletteRows 11 0x5e400e841140869801480822817120b88454212a0885012))] [reject 0, exclude, exclude, exclude, exclude, color 0x4613a093854a67951897a29731768a87a654356021425013420, exclude, exclude, color 0x0267314369a0895798a76781524a76a57269356142913023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7908a373620a5148576438566a2b8579a1b6257ab612013423780, (packedPaletteRows 7 0x45082682134089a0154c0122209012)) [(0x60931a83582b094b8a358461792b62736453b6a9a410524625310, (packedPaletteRows 13 0x178207c043d0212804330099400c480621110c078244411220857024)), (0x970845735205614578a8396aab289b78913a2b746a12013423750, (packedPaletteRows 10 0x2740099009c012448122111090b8425c112e0491012))] [reject 0, exclude, exclude, exclude, exclude, color 0x67284063532784ab8751687a95b7a614935b79a012341021380, exclude, exclude, exclude, color 0x5a0796492a93563b7471380942abb74926a7460136021421530, exclude, exclude, exclude, color 0x6a43a8352394b52494b6884b5a17532b5631a58010612026340, color 0x768847461650a359260835435912a7933a57690212014328710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x1467aa3624930754989a8874619285a56581273a6530251012340,
    color 0x02748827563a369047a599a6253915aa978485a76511432012430,
    color 0x41285302673a38749a867279869a48523795361a5601a46012340,
    color 0x34189025972a86475a69427a4945656a87a869356510312012340,
    color 0x4a2782033964379859a3697886591576817865426501452012430,
    color 0x16889a72a94034a5834a8479569214716752369a5620315012340,
    color 0x43658a94783027a5993489762156485377a213856510129021340,
    color 0x027794834686459a157580729a367850932915866513142023140,
    color 0x482763595630a59615839a4783397a82a7679a266011024124530,
    color 0x07623944a51578a63984782074492a80232185966511357021340,
    color 0x497123765393086a42a58285a9617872678145965601435021430,
    color 0x042a9583184281795456a470873a6794656937a19a13021623580,
    color 0x1428a9434956738536a256746587a7618a7162589800312012340,
    shareMany (0x4316537728428a50bab49874919ab64ba965987a6910223013540, (packedPaletteRows 3 0x3e200e9007410)) [(0x849663751342a750ba5893a579b25a6798b7283b9b10123021850, (packedPaletteRows 6 0x1380118804a202508128209408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x12987a3934a076556a808479a4621368787169356542519012340,
    color 0x2937358455870636a490a769861a447a5a9851247011032621530,
    color 0x3217448a9024857569a7895a9a5768197a9758316510342021340,
    color 0x825a039465379408a21376928195742375a46537a710641816320,
    color 0x260741573963879019a286598256485a659a3764a410312825310,
    color 0x4a36a37728a08715481396939758a1597591426a6520452012430,
    color 0x38a592429486127054587a397698a57464a536810710321613520,
    color 0x027327a8934a56734a969023a56399607417658a5618412012430,
    color 0x528a970360183a476932485649a173724a8325976410615725310,
    color 0x83a5389247390672a6a9105481792a44953465375716028168320,
    color 0xa7084235a2686357935897658056493a6239781a6014012412350,
    color 0x950429a328956287445a615067a39471678364a98a13025163420,
    color 0x3275036489378a5a9872657417589861354192389a60412012370,
    color 0x264963a455018933a740856778912a74994528a38712016326410,
    color 0x15698349703849a78a446a279a765a81981237695620312012340,
    color 0x38a15851603679474a6198759723869a249587265620431021430,
    color 0x79153318a0a9846283a61972a26878956972563a5640741021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2068] treecertify1284_2068 (by decide +kernel)

private def treecertify1284_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x41b26870356a6a548b51032917984625706a7b587012341823540, (packedPaletteRows 17 0x98809c040504268107280290144482a2053048a8094b202d8216c0875804aa025220e908)) [(0x49618830a7b424b79b540a72357ba96560938a6b6012163253140, (packedPaletteRows 17 0x13c004c0826022684014103a010ca0222811120888844420a181508428243aa0292212908)), (0x39618870a4364a729b740583267a498580a2ba676012193253140, (packedPaletteRows 16 0x9e0005042680432804920444822204905058222b04198116b0045405a44252108890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7931b04696828497a4880b68652b5b093b97260412153253140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x398491a3875a42a47870249457a85b0a2a78360012159253140, exclude, exclude, exclude, exclude, color 0x6bb30474536a8785a1703857a8143109a785250212645123640, color 0x4917930b428679a640678247846557098592360312153253140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31690a96b7a223b868940ab78478b5476684a2934b1201373a210, (packedPaletteRows 17 0x34802a204ca02a210b08408282c1116028ac805608230095600aa8055012a4415204a890)) [(0x526680941387b4a56456a03b4889a7a953a7b8299b12113023640, (packedPaletteRows 17 0xba005c402e00ae88054102a043480822807102b8603c111e028cc0245803aa01d2208890)), (0x63975079ab862b859456502b379a887a91372a68b812113023650, (packedPaletteRows 16 0x6e00562012841528008a02448161208c8046082300916008a80450122440d2048890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x07664978283557048a4391a76a45b680389644a121223013870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a724a378398954645696473476503938652a16012118023540, exclude, exclude, exclude, color 0xa87473b1897a8543a2045399b45476b52a9383901201352b710, exclude, color 0x3a9a754b920b58456982374b848a70753289a10012113723540, color 0x5a062934825a9857978b184606ba8a67376457012402141b920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034287b4926b41938ab51804b9586650781956b25653261012340, (packedPaletteRows 20 0x7c801d202a840740279803c501e240f10878814c24261089048764023021d8054b0075403a80a52114902)) [(0x7a9342379a8545b6387a129b653810675b2615875601462012430, (packedPaletteRows 18 0x1f100f808bc015510068215408aa014ca02e20490c098422410a19012c08960122a0114050908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x418792036752684bab839b89b46596832b97556012741013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x215096a3a6883195698829473a54677826541ab401032412530, exclude, exclude, color 0x6435046b96439712ab9518a2ba54958b257a38a101223035940, color 0x3979045284a6b383648a675139ab8562b8971561012b4014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51786a3498a2b596446504876432a36897895132ba12031271540, (packedPaletteRows 14 0x1e4055120a88854408a180708408285b101d8112c0205203280ad2812908)) [(0x02416783b579235064656b98a782b587039786458513124041320, (packedPaletteRows 22 0x2b01054809a2055022e501324019013c481e221510898605c21260913044680a5310258054b00a5204a80a92814902)), (0x57a16073327b04529465954a62ba3ab6024389768b13124061750, (packedPaletteRows 17 0xb8087a104d042e4803202b8a054212e0a17042980a4310218114c0285014250212112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb3487987a06b834560729839a26a78261a94b7a112034241630, color 0xa62971863a9045688a2093a4789259784653738123041741620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073243976855b84456a82096b6987970587495231512113023460, (packedPaletteRows 21 0x15810bc0435201e840f410694054442e2115090a8282c12260895014a8093302298054b00a5015a44292114902)) [(0x093a44916a772908b6386a94274851b60b5163a25612553023140, (packedPaletteRows 21 0x15a00bc013d102284134089a015c809e2809120b8811c241e0a0f04478215c04a1820ec08b58052441d2112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x987307544643866b9a89150ba62797145782302213025135460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5384097846654566374909628775981b95382a7212113023560, exclude, color 0x530737a686244562a7b90942a56b74168a7b3ab012113423650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3827954953640b238b78285719179b6671aa48760614035125430, (packedPaletteRows 14 0xf0111408aa015480921813084a82114050a0254c80a6201302295000a40)) [(0x3526994b43870ab56186284719a76b387164b52a0615032124530, (packedPaletteRows 16 0xbc40560216900f44079203480a62413108b8485c2122088f042a6203b02255000a40)), (0x0177882b935365978485a429109b4325746694b72512031641830, (packedPaletteRows 17 0x1a003c2056042e9015410b94054442a1217084a8282c052a0246c80a6203b02295014a40))] [exclude, exclude, exclude, color 0x26588645b33097b6a79179497238b7587592606314021421530, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4320a27678467b83b9a7b51a05465ba8a685280131062152370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x719067a3b25284b54647a905a3b747652659b90312031451230, exclude, exclude, exclude, color 0x31564a6b7029a3b34097318649b557469a764a7212051451230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x912a72536827068a145605437989bb952647983b5813014342610, (packedPaletteRows 13 0x15a00a94034809e2805102b8423c121e0894c80a6081300995000a40)) [(0x3a92847ba161075a47860729386595764843a5269612013423a10, (packedPaletteRows 18 0x2f1017480aa1035022e500912088815c302e120b084580a4b202d8816c10960142a0014816a02)), (0x036799ab518172b546a88ab2304985764a372b962b12013563710, (packedPaletteRows 14 0x340118108a0825021e601312098885c212a084b01488092300a15008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x3166047852a7a5819858723a9457647438a9629012013463510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x918a8775340b513ab072a9647aa834645b37856212615024310, exclude, exclude, color 0x0753b965b271284985326978048a3754476359812b016416320, exclude, exclude, exclude, color 0x7a502818b36274456843069a68675a3526417b1032114753280, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5620925a19bb406784568a791783295ab7a418533803124741520, (packedPaletteRows 18 0x1b80178406a405d101a820d4086a0154a02e2817048b8214405099016c08b6015aa0194812a02)) [(0x81445a3b297093684967756127b6a65783179b5256032b1012340, (packedPaletteRows 17 0x11c008d0046202301118021a1024c0262415102b8605c21020894c8046045300895014a02)), (0x186782359360a957b456371497a56b786624183aab03124041850, (packedPaletteRows 13 0xb8801c04452022840f20228a01442161201044b80a1300a1500aa40))] [exclude, exclude, exclude, exclude, exclude, color 0x8734166a3705825a94897a9674b89a2648a3192103221046370, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x698248615a74352569034587ab54174693178296b902113038250, (packedPaletteRows 13 0xd8806c044d20268111108a8242410820294c8086043b009d5008a02)) [(0x628347615984356b480754b281b595789a2673189b03112027340, (packedPaletteRows 20 0x6c0836022b0045420aa011ca02a405712078845440921809048a82104052a0252c8076085302115012a02)), (0x89a24764528b356ab90345781684a5b4a3b572166102113037280, (packedPaletteRows 17 0x13c009a404d102682134089a0114902a240f108b8285c12020294c8066045300a55008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x6352446a82785b5b39748538b15740716824bb310271301a250, exclude, exclude, color 0x38b24761784259a3807654318ab68ab65721865502113037240, color 0x032845957b763294b65702786446986897354a9113025148320, exclude, exclude, exclude, color 0x6170853526a94745604a3946a8895652a936779213012342510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x041939467b814a563a85285047b578985ba73b8156232b1012340, (packedPaletteRows 13 0x1840bc043520128409408398034a02a240f102284834212d9014c40)) [(0x139980b2784b45a634b9086491654a7750aa158b5623251012340, (packedPaletteRows 14 0x2f080740289804c90222411108b86014242e0917044780a3b20258812c08)), (0x3491074a8b6201754b7664a9387b6a9876095ba15621253013240, (packedPaletteRows 11 0x1f000f20158804a1025022a50050c0a8423404a19014c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x97502376789a3b82a298b61a0369455b97465b8121038156230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07627614383520a9981815753981a7696458289412034524630, exclude, color 0x046386a4275b06b8a873b5152a731b7a675a479213024534620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x196a0434727958947481690758940567b521a56232351013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0843482739b9205b7319674367398a6b025196785612554014230, (packedPaletteRows 13 0x114808a103ca02e240910278423412260883014a6405304298108c02)) [(0x074a3852357936a89749b0611769b6b07b51647a5621234014230, (packedPaletteRows 13 0x178028a1054c02e4047108b8814c30121213044982123202d8214c08)), (0x014629a7369476aa2b389051978458207b5a1896562154b013240, (packedPaletteRows 16 0xbc011d0406811740279401c440a20490c0884244112e084701438091b202d8214c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x09243852478579a3b9805871a2b30775b198456131429014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x312aa5258196b368754935862b9786647b81a06701023435120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0374853486752b9894076675a392b5b57428156121638014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067746aa835b87281b28415053a81976ab4352a71912034234680, (packedPaletteRows 13 0x178026a40350816810d402b9012c42261087044980a5c0495880ec08)) [(0x549764936905a748b5061853b281617292b75384a813024321760, (packedPaletteRows 12 0x5c0425080a804d30068905c422618130489821530409810ec02)), (0x0269478573596a2ab618456083a9bb987643b2797912034534210, (packedPaletteRows 9 0x34108a040c4416108305038225c0521820cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x40bb3874609a1325697055389796b875a942b8a121234154230, exclude, color 0x25384736b0865967b49187297b63784a8257606115032421530, exclude, exclude, exclude, color 0x076b8aa254836b5475160538b717ab341276a89212334041250, exclude, color 0x7431a3358a9481b2497619b756a7b8698743a50012054627310, exclude, exclude, exclude, exclude, exclude, color 0x42b6083632a489b19a3589ab452760563a9b2ab015143521640, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x982a1631720a879456b84056379540b577b638195641326023140, (packedPaletteRows 15 0x45202284174108a043d00aa5015202b8885c140a090504428215310098104c02)) [(0x047a7341789b24616593a0b76b28aba062a9b6185612349023140, (packedPaletteRows 18 0x2308114404a041ca022480f12098883c421e20510c0984844110a024ac8056202b0415810ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2b1a93a7403b7957a092148379ba568a514277b154032421530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a769841407289a4538a95a6980567721835626101223573140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x539ab467645039b524791068972753a8a4564782a912031216430, (packedPaletteRows 11 0x5e400e900f28009204c80ae241711028845c409e1083050)) [(0x0874159b3483965b2678ab2710965385746462752812031b61430, (packedPaletteRows 12 0xd0056040e88114109a045444122055090584254142a0295012)), (0xb789436364524305aab91068975892b6b9594b820512031216430, (packedPaletteRows 9 0x17a00bc083d201e840b408894024480a1803050))] [reject 0, reject 0, color 0x35047a26b37568322a6497ba0a6497b49664590127035154230, color 0x534824193769607275ab0894587b6387698b206112035254130, color 0x037957841838703992aab59725648b412a1b8ba143042125390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7408b5537606741b7258ab1ba385689484627a4312031218630, exclude, exclude, exclude, color 0x8963193a3075a26a5074189a569857464786a7a212031861230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097439bb8361a49724b58326a06a55764a7652b92b12013a43710, (packedPaletteRows 13 0x1a009a404d0822820314088881c4086181709058424414160291012)) [(0x6207348b28510b46346575a249597865ba9567839a13012312640, (packedPaletteRows 12 0xbc4025081e8205402b94054808e211510278480c1106084f014)), (0x09a749b6b7513680435a782695b5728b085a37915641346012340, (packedPaletteRows 10 0x2b40034409a104500aa50032408881142106090f014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35484a958b10379a409762828567458b69523b7712013236410, exclude, exclude, exclude, exclude, color 0x8747a598102b9434609652348667545b3947896212013538710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b5498a2b3386a0975a258187a6465b091823565643291012340, (packedPaletteRows 10 0x2f40158803a200d08268049300b90124482a120d084)) [(0x29877063462a54b37b8a6480485b9056719735825613251012340, (packedPaletteRows 15 0x56100b0107480aa204d0822601524078903c422a1815050a824541106084d012)), (0x29ab4067362397854ba86380853ab05671754ba25614251012430, (packedPaletteRows 10 0x2b40058089a404d0822811340279401c9006084d012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06898a97142630b8456a7a3754b65831862a975142031231640, exclude, color 0x0798ab21a67905465839a35b966b85598a236ab123012382710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a247655827463a6398340979564816053758a26ba12813015240, (packedPaletteRows 9 0x13808aa10550426810530078903c42121813048)) [(0x0243398645aa27b87618607397b58789ab5872645612451014230, (packedPaletteRows 13 0x178022a404d021a5017202a8a01c480e2117102684254122a0843012)), (0x86249064928a57138405b869714a8b50716975235732113036280, (packedPaletteRows 11 0x35020a601524098904c42121809090484254142a0895042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08128664b97548a9b91504729b3297956ba1856231548012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x20879a932543273848590a156a89a684475636a107321415720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a7648361360b44a90987528671ab7937ab43865018012327410, (packedPaletteRows 9 0x58024a104d02268055300a94034482e1097014)) [(0x0968b722535a914a367640a8148ab4603836a4255912517087210, (packedPaletteRows 15 0x5e4026840f4109a044d00ae600724038a05c482e221710238603c240e090f012)), (0x72088a53660573446b16795b52968b7a89b8312aa913021421350, (packedPaletteRows 8 0x7c802e021f005320248905c211a088d042))] [reject 0, reject 0, exclude, exclude, exclude, color 0x0257768a65a02889385b3648133b1713729b6b9912019356280, exclude, exclude, exclude, exclude, color 0x3587a44370429b9a7249ba5b7a0761a6b153765112365021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb2440518167267997b340a9684079636972a878832113063240, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x38a67745925493a0847a209867a813607455289a5611632012430,
    color 0x3a6246051837746924570983657598a979a782145182113043260,
    color 0x031a823967255824a5a674958095a849a9a478634612713013250,
    color 0x759601249a4737965465428135a9486a7263a719a801032132640,
    color 0x02175a7669359740246563487a8a5168034829159812319043270,
    color 0x7419489385a0392a45a70257a6748395a2a371696512661021340,
    color 0x0248a491389697556737a052a8764760992538a66511342023140,
    color 0x3a7928a45972950737850624818a3965689468a76011034124530,
    color 0x0417a8593a1369245a67295067478570a87236a16512346021340,
    color 0xa347931279a601548456684752783869515687a29801234052130,
    color 0x87165373689579a0452039589a2560716a4618274912443023150,
    color 0x7a5240613688952435968750597a1076a61278a38a32113047250,
    color 0x0436397a2746785097688a156425a6195a049a235811223013760,
    color 0x9564a0523175a987480a835648962860432761496711223043150,
    color 0x0456397486215099745a38747865a8a702394186a711223063150,
    color 0x6284a35677209414568095a6a3728945719457a35701326193420,
    color 0x9702a6448a56158295283a97202589a8675375467014013613420,
    color 0x9260853376801749aa9248a75246579865687a392a13012546310,
    color 0x93a07246a5906971846548751589a843a37a86415821032132690,
    color 0x52706193485a7983658a549098675271646718230913024324150,
    color 0x3624605173816928970573689a58775a959a7234a842113045260,
    color 0x7880451363a2794647269a5091a385768a9726540412034521730,
    color 0x8a974367514642803a982071853967a067945a965612531021430,
    color 0x2369385576aa49801456904782847095a85a29637a12113023540,
    color 0x4385694927638170a1975a8927835a56771698425604231012430,
    color 0x49a52a76483186992813605778a94875932715a85601346013240,
    color 0x473806a265094276a595873a84531a46023679847912119083250,
    color 0x7854626a84392716499a34501965889a63157268a702113035240,
    color 0x74097253940583689a98a5716784aa890321a8765613245012340,
    color 0x87906752304728945a398546a894168a0236975a5612315013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2084] treecertify1284_2084 (by decide +kernel)

private def treecertify1284_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa3625087871746531789542a9069a38ba58458279b21134042130, (packedPaletteRows 14 0xf8015a000c8056081a210b09078243c112e049701466103304258106908)) [(0x08325697941ba6381a945820a436ba5a0b94582b7b21134052130, (packedPaletteRows 17 0x114208a044ca02e4817140689034441a20530c0580a3b081d820cc0875802248212212908)), (0x039a513948bba8457a15247810872a35746657299821031472530, (packedPaletteRows 18 0x34007480ba203500aa500d202b8a03440ae0a17048b82233082d820cc08658032482d220c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa9360561ba53714ba085794357b6609a427567b221134042130, exclude, exclude, color 0x03877a63a56795b456b42709623a547625b48ab121031412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036782565834790a935aba9314935a796b562a878921112072630, (packedPaletteRows 16 0xc0225102e820b280492024502e22090c0482824112e024cc2046042ac0292408908)) [(0x076672531388a46993483907b48a3a8607442a785921112042630, (packedPaletteRows 15 0x5e022b008f4807a043480a62417108a8425c1226049501466102ac015240a908))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x065b87978a413a9a6382750319285a17b84568b132016265430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025878749854374395b071398b469083a492869321112052470, color 0x6408273a643a7198b3a79b0b17949a182454640132016286a30, exclude, exclude, color 0x06a795bb85352a6478a076378b78a05b5b84929121261018560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036876a1354a4302542925a469978789530b95374921116076320, (packedPaletteRows 15 0x5d00a2601128089012c481a20550c0a8243c111e0497012b6405b08298216a80)) [(0x0863758432a9a278745a653074b1318502aa74622921416016830, (packedPaletteRows 18 0x268811420ba0445008e601324058a02c40a6180d09098284c1226088f02466405b082d8214a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02667a848a89563435975349051a87629723839121019472650, exclude, exclude, exclude, color 0x095a84236987694748b738031a16732964b72b9521015215680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x089583135a34702549a748a4a9769530a7459b9221118078320, exclude, exclude, color 0x08a35746279353b98456130738627458925b787161021426930, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0127a2467983496aa489862bb93a89840ba4b6895631712012430, (packedPaletteRows 13 0x17808aa100d020e480f202b88414408e180d08456402b0815810aa80)) [(0x23a7983942506493a89568a5b3168157a69456275601412012430, (packedPaletteRows 17 0xfa00bc041d080e821740879803c902a2417108888134242e0901044b6403b081d8116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x314478a68b22b65297437b56789047867863b56021513013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48217528a3365a5b1b678394b760148575b6256031742042130, exclude, exclude, color 0x014a3b357384a98676780a78658b76454278a56221a31012430, exclude, color 0x538a43124708573975a3782a498bb95a8445678201112094530, exclude, exclude, exclude, color 0x0b6278893ba029a242968a812614a9803849a56431613013420, color 0x0875912334a05a4382ab76b5a88a76504b96556131264042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3725ba132789b044570a3926b8750487655489b9821113053420, (packedPaletteRows 14 0x2b100d808ac0235020e8051140688444141a090f012664033042d810ca80)) [(0x836745b13869a20545a0932629b84057864b48676a21113043520, (packedPaletteRows 15 0x3e802302054083a012cc01e4813140a8882c40a61815090982254052a024cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa7b283558ab60424503269886a1745675378460121013473520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0976377362628b5452834b0ab184148765ba685521013413720, exclude, color 0x36a580b7024654578b36a1647b54876093754a7221113843520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4751047806973b81a24381586a543b5870658399521261062740, (packedPaletteRows 10 0x2b02078044a4025082e240702428094b080d8212c08)) [(0x0b68a737954b6834599534b02315a18a3626842a4921019a12650, (packedPaletteRows 15 0x5f002b200f480ba1015022e805130059203480aa240b0c078483c21260a13012)), (0x3a45267468904317890918579a736687523728a6b02104131a240, (packedPaletteRows 12 0x3c1055202a820b3005901145022181104868122b082d8208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x0174a5954370b245696847583ab48a70b687a79621215018240, exclude, exclude, exclude, exclude, exclude, color 0x95b0533243768a6941378b07261987621946560241025175430, color 0x04568a162a308a3848635494763794205942a79921115035280, color 0x619384560596374310718a729445b7838473993221061872560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a268b660953a9659a4b14b7a78a520925b789421119057260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0199262b334a07b7a37b3a96a37b98a4b90426755641612012430, (packedPaletteRows 12 0x8c020d022640451108842441122048f01456402b0821820ac08)) [(0x0826195a874a03b41aa83276376854918702b7645631552042130, (packedPaletteRows 16 0xbc10560426900f4408a1045009a500f140b8904c30261217024a80a540489900ec08)), (0x083a3156745803b4787895a69726b298750645725621134042130, (packedPaletteRows 17 0x17820ba104502228043280a9203480ae240710828422414260917024b64053082d8206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4ba0124553789a8753789b07b21a9582b156480231024174530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27867326043b9a987b0879813610b8464672956341912012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b826a73a4ab702143b85476353837b4809834a4921126086120, (packedPaletteRows 9 0x17a007a403500a6404b10898812c122a0893012)) [(0x0b7896a43815493b1458853076a7827503a673593921126027180, (packedPaletteRows 11 0x5d082e820d40249402c9026241310848482421160905044)), (0x0767853a39445b28348b964057b43187093538722921615016840, (packedPaletteRows 11 0x56202a900f42069403480a622150c0a8485421260a13012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x089860735b03864b135179ba96b76280297b619521321627850, exclude, exclude, exclude, color 0x038753674b50884722583b9987169250a9b5479621413013680, exclude, exclude, exclude, color 0x73520768a94179a48867a25456a4b86016a94b9013312842370, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0847342987aab354b93810b7235a97520a86a8795621951012430, (packedPaletteRows 12 0xbc10451022810d40299402480ae2407110688154141e048d012)) [(0x0387243687a4a905a9b716937365bb52860952a75621951012430, (packedPaletteRows 16 0xac105e010e90094403a1044c01a500924089011442121817084782424112a0497014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x086532485374806a475ba9a1831745804ba7856231a12012430, exclude, exclude, exclude, exclude, exclude, color 0x26747aa8952944972852695a67107a693568756031413013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x376490216b85896245259a70a95840857648657bb721113043620, (packedPaletteRows 9 0x79003c401e042b010f40898904c40aa0911012)) [(0x3580294a432b85a7450a73927518917846594a786821013913420, (packedPaletteRows 11 0x2d202e880b402b9205c500a21170c0a84204142e0917044)), (0x0726a3434b78a076456832abb5182178465945b75921013813420, (packedPaletteRows 14 0x2b2001810bc0435041e8113402a98014a02640551206888544226204d012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x53749b839225b07450a7919b24075864a453bb8821113043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b8267a989a4b43b9154083548b26740a99a4873921321017620, (packedPaletteRows 10 0x2f40034105a045c8096211509068422c121a088d024)) [(0x0897468b6a6b39345a25308753a9878306a673291921112072650, (packedPaletteRows 13 0x114208a0124c02a4809140488824421220550c0b8485c2116090f024)), (0x0a5825b844570ab3689674b86487b3796507b6a21921112062580, (packedPaletteRows 14 0x2f0409440aa104d042a810b28059014c440e109305038225c090e0293012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41a85bb50976397204765736145a18b3386299b8210123a2870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x482659a8275369341395301697a93758a727a42556014a1012430,
    color 0x0a274962135968048574398a25a95586790645374721113083620,
    color 0x3149770828a564a369842759a59374a79588529a5601231012430,
    color 0x0648938535a734089a17129a65a789659802a6485641231012430,
    color 0x0138239484969a07a45776a8957637a54904a5895621231012430,
    color 0x6a85980337a685974a4a915075364046783314962112221043850,
    color 0x6583a7945a8927438963a03176137a8742a184650221025165430,
    color 0x0142785a934483757a6993702a25665704889a455631219012430,
    color 0x01287869a3439a0764a95786736a8a925704897a5621431012430,
    color 0x073685289534890a4117a8232a975926780a27695631451012430,
    color 0x3941756a2783a978a3206935895a44a58976892a5601142042130,
    color 0x5934386697a4a0537a4180275917892a247915460621035128430,
    color 0x07393a865a2603941717928aa8267827965287965641431012430,
    color 0x03426897548539157a2910a79365a7a4085a96785681231012430,
    color 0x06a539428894a7a73639806572183185097457925621416012430,
    color 0x3570872a634598321a46947a1068a144276986450921035157230,
    color 0x0738852795aa3704641313a928a79928570489a75621451012430,
    color 0x097423667a837984986a209aa52768a207648a975611431012430,
    color 0xa32874a428986405793026a965723096a48946875611551012430,
    color 0x8329908346767a17950a168972a38a59067675a25641231012430,
    color 0x09a7725a246937841615206a637952850a9954a75631431012430,
    color 0x1783324654943598a86779203a9a8677658257865601a12012430,
    color 0x500795683797153664323680246892850794987aa912413218560,
    color 0x15896344a2734508a7699857983a624698a78a565601731012430,
    color 0x3768a0325690517a4584a1767318959386048a939612224043510,
    color 0x58092567a6143586a7704a984a317976a3236745a312015289610,
    color 0x6374227853a974981a1295a8a52368a957045a975601431012430,
    color 0x180373a4869a87975a726950a976380946a2a6485641231012430,
    color 0x8203a37567a9649a15109825a58736980472759a5641231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2114] treecertify1284_2114 (by decide +kernel)

private def treecertify1284_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x82446523698910a21b370765a76947b983587164b913021548320, (packedPaletteRows 14 0x2320118082a044c9016240b10868424c14260848c20a6015280ad2404908)) [(0x63213a944ab840299a63056724186b34858961347015029851320, (packedPaletteRows 17 0x15300590154502a2215108a88144302e049701476103b021d804eb0075013a481d210e902)), (0x56310473b48894137a18076524a97a73839275a49812026526310, (packedPaletteRows 22 0x1b800b8205c04352022880d402b94024482e181508408284412220855014b6105b022d8056b00950152482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x793804565423769a28378156948b76937685256410192021340, color 0x2571076a7458a494584a649687956168a5317b6130223013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b735867324a57086b4a20879418ab6057691b355621312012340, (packedPaletteRows 16 0x4c045d202e880d420ba084d00a26015240990144482a181505098214b081d8114a80)) [(0x425a93613985807a9738806a73b874976a46ab490612021421530, (packedPaletteRows 23 0x5680131009820bc040d200a810540239802c9016281312038842c3006121704858214c0922029101256402b082d8206a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3196a74b470798a482a87b394a48b650938b656221613013240, exclude, exclude, exclude, color 0x5170356a599284349378a1072865a857294a680316021621930, exclude, exclude, exclude, exclude, color 0x356507488264b784561789327b6a42959347ab9120123031460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31229b347580749b953780459aab863b2789523b5641817012340, (packedPaletteRows 14 0x68103402b98014a002280d084681234051e0244c80a6105300a95014a02)) [(0x342286a89ab0b573a578706248b16926a1783ba95641317012340, (packedPaletteRows 14 0xf04094404a1034c00a404114068813c2422109302496402b08098052a80)), (0x01794866a9345a073584294a58ba67260a3285965621315012340, (packedPaletteRows 14 0x1a90034081a014cc012180904878123c052d900ec2076083b00915010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0274873a4913297391824058a69328635948756115667024310, exclude, exclude, exclude, exclude, color 0x7145b3a23898461396582954ba854b23598b465010912042310, color 0x1324698792a78b1540854629647469548b7636b230115053720, exclude, exclude, color 0x0178b7a4598a339287249808a99b7a239a57b56415352021340, exclude, exclude, exclude, exclude, color 0x0847a9845a24b033927249aba9718093b158756115352021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a496893ba05b943b85872ab54a87560a86523b5641312012340, (packedPaletteRows 14 0xb80134801a040d009a6001140688444241e108f024880a53080d500ea02)) [(0x24a698593240679a37baa975b516475601b5a2365641312012340, (packedPaletteRows 16 0x4a1044c01a500114088904442222053084b824540521900ec20860443008d5010a02)), (0x0194325986b6b7043b478275b57697560a256b395641312012340, (packedPaletteRows 16 0xac01450406810340299405480aa205308468285410a2029101286404b081d8106a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x49187016b956439aba389534687a1b286b93765120842032140, exclude, exclude, exclude, exclude, exclude, color 0x34950772a6635613515399786aa4978a74916562402a1014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3185144986371b2462b596b9840b98a86952494506312028310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x397b50a2638169754574a91ba9132576382435a66a10224043510, (packedPaletteRows 18 0x2f40118029a404d08228057300b9400c902e4041110888144109e0256c8086083b021d804ca80)) [(0x387690318352485645b6a729a1297576395678147b20114043520, (packedPaletteRows 18 0xf01078028a10450422811340269801490022215108b8485c142a0917014b8095304255014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x214b56a8a6a81594506391493b86675a6932889310224043510, exclude, color 0x829977667364a450439a85a4393465638a471a5112028123690, exclude, exclude, exclude, color 0x521b9883758397904596248a56645732674589b160312024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54a8608a735464539671a238591460762491897012327123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7945457a9741863268390368b42b169b87135b798210223015740, (packedPaletteRows 14 0x2b100d820aa402ca0122401110488454302a121508468122308198208c08)) [(0x79550863a74b4731892424359a41892a5b81a78b6320113025790, (packedPaletteRows 13 0xf8209a205c902e2801110b8605c122a04850146640330819820ac08)), (0x34557968a642873196b4083ab41b2596589a9865b120113025640, (packedPaletteRows 17 0x9c007c801e200f0409408aa0144a01e240111078843c408a0a1504276403b081d820ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x347874686954389160287519b2571279a598656210346012340, exclude, exclude, color 0x35508762b42a649a4966ba77a651451994ab38b110223013460, color 0x39a06362579ab58545789a18b372736b2b873ba110229013650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb385046679a758a3982749b319b2475488a247b54120113032a90, (packedPaletteRows 18 0x2f20178206a401d00a64811202a89004441a180d09068420c121e04850145610330415810cc02)) [(0xb32508649287966943176453957247b89a6b45188410123075a20, (packedPaletteRows 17 0x7c00bc805e082f0217808ac011d200e8055202088854408a1809084a821340929840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x38454062a375815b79584ab2949b86689421bba012123039150, exclude, exclude, exclude, exclude, color 0x0472985195a46786a862790487a751319758b65132349021340, exclude, exclude, color 0x7385368947a14a94065796a27896782674813a9012123026150, exclude, exclude, color 0x526379106a2a9843749a582a7965709a3457640014123563120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b27397819602426b6739b4a1487b67093176a85648213013240, (packedPaletteRows 10 0x2b0111420aa041480aa210ac8056102b0415810ac02)) [(0x0832732b91a5074a6b6978a4b7469a690951732b564b213013240, (packedPaletteRows 14 0x2380114808a20450822811140278904c408e120d050182434048d8202c02)), (0x173293a8765b824b6708b34ab7a61ab87821ab755640213013240, (packedPaletteRows 17 0x942069204480a6281312008884c4226204d0c068283410aa0492c8096104b04258106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x683a4a933107697a808437929b6a65b42598650112024624130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3427572968a5b84b80a938169b9ba7a934b7107104123531420, exclude, exclude, color 0x0ab67398a460534b974b9498ab9675215783656152321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214a60793480735a37a8892a74b56487560a92b55681312012340, (packedPaletteRows 13 0x9a002c405e02269003408698034501a221710868814c30261091014)) [(0x256307986ba18239ab244908279472a749b37546b810618416320, (packedPaletteRows 11 0x560816900b4405a102d04168101300a8903c2106090f024)), (0x4165209932b097a83ba782756bba5867560a3b595681312012340, (packedPaletteRows 13 0x9a004c8026201304098104c040d021a600d20228813c21220295012))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x57188292a5ba219a69b9ba69b26464183746540017045675120, exclude, color 0x26a1379a988a51396585706548a9b5387652449130227067310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a634059a6708a933978852647b7575601758a695641312012340, (packedPaletteRows 17 0x59002c4046040b0053480aa1055040680493009940245012241710888484c212e0911014)) [(0x0a4729a92b369b073b54852b64b6575601a657395641312012340, (packedPaletteRows 17 0x78208c0855202a88154208a080d0092500d24088881440a2121308488283c091e0291012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x367407ab79b854829295b37a899670859234656112413023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x819b6053458ab47673494a70b784109b621768355625312012340, (packedPaletteRows 13 0x13a008c1055100e5013240990134481a2105102a86054122a084f024)) [(0x239a4b3a8428a67313650865b75646587758ba125610241012340, (packedPaletteRows 13 0x13a004c8016022e810740299804ca022480f202088854242a1091048)), (0x9848605b45901b7a3b747a6417b96a76b21678355625312012340, (packedPaletteRows 10 0xf04138028a40451022841140869801440820a15024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36a6972b591ba47ba06479a7b61798b1a329574520312012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4865b9738b919b422603756a97386a75b7b623515610241013240, (packedPaletteRows 12 0x4c4026022288114108a011ca02e2401110b8841c211e0855024)) [(0x93687a4a5932456845078941846b75763125b396b610221013540, (packedPaletteRows 14 0x274013808aa401d021e600d2807890044422210f102286054242a1085048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x3790841158657a9456a73a92615a68279a3646a012023423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6ba5465963a724537584b8a1762760137b24678021314013250, color 0x6b703528747864a583469514596296b82379a89110223013740, color 0x52a6378473516457048ab378baa5639635a8118012021623540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41692089b0b7943b858a9765b75687560a375b625621312012340, (packedPaletteRows 15 0x26801320098204c082602068103402a9015440a2120f084a8213c09220291012)) [(0x248915b3692a657a64069a4863a845781a481932b810332021560, (packedPaletteRows 9 0x58207a1044a01e240111018844c3026090b024)), (0x645a18b368b9a5b2940ba947a7251273595827467410614026810, (packedPaletteRows 9 0xd8089c011ca022480111038601c242e0485014))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x62507363448a58a545716a8653476314a796897012021321450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x528a7493856329646507271684a84963795a8b8140312027310, exclude, exclude, exclude, color 0x96353715934a42972065847b1226345b32469b6010715427310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5913803527a95a93a94662745846a743a8a362494610812012350,
    color 0x7915610428a38794437626898a47167843458267a905312052310,
    color 0x01547a293a5943078a676874957428a50398256a5621316012340,
    color 0x35401963598814a647a8065778219a7982a867346912025725310,
    color 0x24856074398a959176a43867895a275893a219856510123023140,
    color 0x78a92353947a3096516706248128967412945827601503a124530,
    color 0x0284198539a87304764a94a71575aa8503a175986512329021340,
    color 0x04a5369892aa570337648954941767650127659a6521312012340,
    color 0x941763a653828579450769148a96157633279568a810224043510,
    color 0x0962a748219365a54634706871584678543875295819213037210,
    color 0x2965036873468741a1583479a559a724578825a67a10123023190,
    color 0x184703838957962a67963a485914a7a85a2596176540216013240,
    color 0x3a25046679472868975189a32758a45a68a345177910123035420,
    color 0x028598a4336805a79662759414589768093162785641312012340,
    color 0x9a26079348575a26852442089361938573a37546a810614319720,
    color 0x0957a68832a9a4053479428596a477650285673a6511312012340,
    color 0x563741a6438a94019a73075618467076872a59848923512025310,
    color 0x87650672a3956a484543a951329879768a1583277910221013640,
    share 0x2a45037893285ba89b374869945a775601b796255661213013240 (packedPaletteRows 3 0x6400b0417802),
    color 0x6241a5936238657a9307684989571378154831a29810452024a60,
    color 0x42a87959a7626018538a04981386a29359a374566017024134720,
    color 0x3840872532605798a976764391654914a24a91686a12053143250,
    color 0x17482a685436a507346728a4a9548768592875365601312012340,
    color 0x689a39453967586145a738402571947618627a490412023123650,
    color 0x54296873606814937a7089534a2393761a6935728712045125640,
    color 0x428492a9538a54a36865a4899816776501953a625601312012340,
    color 0x41a8772961549385640a824694a5868a529786a15630392012340,
    color 0x4504982572a654a987689a379a1687650176a3955631213013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2116] treecertify1284_2116 (by decide +kernel)

private def treecertify1284_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a5841ba4153408aba850832796b45746236b7549021013732510, (packedPaletteRows 15 0x3e082a82154082a0144a00a404d108b8124b0819804cb00950132482d2212902)) [(0x0275879aa966423595361b5830465891734871a9b621043148250, (packedPaletteRows 16 0xd001e00aa90054202a013c501e240f108184834141a088d04236105304256016910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x426a885b465043b7107135a986b786619473870132021326450, color 0x5ba42b536785061268a012497a48721887ba660143036124530, exclude, color 0x81905796873564b7b3a3b404285746b47258990221013432710, exclude, exclude, exclude, color 0x01383797ab20629b8648b9789aa9709b7628356421613013240, exclude, color 0x5368b8740274614957348b945698b5698b351a0221063193240, exclude, exclude, exclude, exclude, color 0x2a5978698a497867a65204a46508471457329a7331112025360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428a97a46a334097b371056896b159a47869b3145012028186320, (packedPaletteRows 17 0xf900bc1015200e8817420798034a02a404f108788134210e089702436103280a92414902)) [(0x52389763a5b14098981b0657b816a9378379a8544012025726310, (packedPaletteRows 13 0xb820aa405d020a8043240788454301a1086c20b60122c011240c902))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x514a0238796625bb789546279b875648a569786021014714320, exclude, exclude, exclude, exclude, color 0x5176349a9836a8486375724a9a3546798532448021217059310, color 0x92a464389a53906380587149a0349635617a478612125051320, color 0x5974a30746073b9a40578a6b3094166b39a5424112225156370, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb33428959a6b7048943494659635ba152673ba0021112562340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0569774234838ba1a41b457390ba918765a635988912223057140, (packedPaletteRows 12 0xac10060116880b40869013c42120a0d01266403308198214a80)) [(0xb36899a2a465934845a7a25890786083a67172646431214012350, (packedPaletteRows 17 0x17c00bd005e202f04178100c021d0806804b24089012c502624131085860540499820ea80)), (0x0365786439195a376489751084b74186059a49832912223051670, (packedPaletteRows 14 0xe8417408aa0144c012500b20278884442121095012a6405308298216a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa268453639703b8a197a74894569b173a378a94bb021062142360, (packedPaletteRows 14 0x2b8011a002a40150096600124058a00c4816204d0c00828430095500aa02)) [(0x0988a135726630593478a4874567638192369741b921052142350, (packedPaletteRows 14 0x171013420aa084d02224055090682854052a0256c80b61043009d5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5174ba668a0487393a87245862897a32574a864201315052310, exclude, exclude, exclude, color 0x738a5759424296382a3697a5046875136457896201113085420, exclude, exclude, exclude, exclude, color 0x265781a803476941a192a4a9a39854784259656301286042310, exclude, exclude, exclude, exclude, exclude, color 0x2b68759367985854952b4456048b36167b328a9301112026350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02668a5b379547924587305a3987a806919837649521114043620, (packedPaletteRows 19 0x5e202e90054102a0434c01a5007108a8815c302e121708488282c1116084f02466405b042d8056a02)) [(0x52b877a18930628b456a3029983307a6ba376958b621115053720, (packedPaletteRows 13 0xb8104a1015022a804f14068883424120488c8046082300915008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03769775948b5a2b558143024549871a4a839a2131223014750, color 0x834657278979445091a3669b7a5b689368457a5112223063410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54986039151874517a96ba877385608673b9420012224643510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6185a06236403745354b8453794b8b986a09a5867b21213012a40, (packedPaletteRows 11 0x56401b0403402a9805450262045090b8425c112e028ec20)) [(0x964508623748a7353785b0396479a168045a14684521213019270, (packedPaletteRows 16 0x9c405e0427008d420ba083502224817110788414302e1217050b80a5404ad9016c20)), (0x04657961754387a695a82370a96958a9046a3458b821113032470, (packedPaletteRows 12 0x4e0025100a820f12028883c420a1211084280a5b20198416c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0475ab63125709ba3979b34889416548065841329321213086570, (packedPaletteRows 13 0x9c004a103500966015140788854422a204f090b81234049d8410c02)) [(0x716580694a374624b7389b704790b89646384152b921213038670, (packedPaletteRows 13 0x3480aa202cc02a4815140888454302a0a15044a8212b08158214c02)), (0x0345796b8497259b64285a306a51598a48a143b6a621b13013b20, (packedPaletteRows 13 0x7c000c8006010a820b20278903c441e210f10248603b081d820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a571831538b646ba2b408a984a086837a64564321215052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0354876a9863487b93670956748b521594278b9221113052460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07241a6173a68b854a29578098b5837bab73a2566431612052310, (packedPaletteRows 14 0x2b1001804bc013d081e81174024940249012405310828485c04899012c10)) [(0x81a329b4a058b343b9702a59574b98a74a29b7486451312012350, (packedPaletteRows 15 0x470023040f8101a014ca00e404114078483c140208970146640330819820cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01539379897a6a9685786a0724857946a57326422131a052310, exclude, color 0x5a802a27586b6173961b06798b37a5913584770132021953820, color 0x0198725443b0953a82ab98598ba83790b298464351412012350, exclude, color 0x0a33b58164a034718862b72629683084b635a56121554042310, color 0x082617657580a64497a365a7389250a43269595231114043270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015846283672305b948365b84937ba724b3b39877921016416250, (packedPaletteRows 12 0xc08560126840b280b9012442122051084a8224c092a028d012)) [(0x72850934a6b3496868a7927a50a8b109738b78565631516012340, (packedPaletteRows 9 0x98802a404d040a8109280386024242e0853012)), (0x097835a236558947a47b86429065917435ab47a34921012312780, (packedPaletteRows 11 0x6802b0413420b9011c4822220710888482c14160857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02886a637b30534a295438a18ba72180b279649712916016730, exclude, color 0x028793b7a7081b4933562498a1168ba07594a496124193a6720, exclude, exclude, exclude, color 0x95430615783467849a65748465073a69698728b231112025340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036298b83b9ba874459aa52978419a380271a3585641215012340, (packedPaletteRows 12 0xc801d081e810d300694034901a405310898815c142e0897042)) [(0x0b3268a475673498a56b20b5984193087831756a5641215012340, (packedPaletteRows 13 0x158207a205508268117402398044809e280d110688414242a0485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x03455389b39564aa849b0587aba0b9168723464821712012350, exclude, color 0x653748959876084650368a46703594938514729112221073560, exclude, exclude, exclude, color 0x06416537965104845871b94829476575b9364a8132023723610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02668337580a495648759439376284a498563b9121015423610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3b7969864698b54554b032b8a83b06926593781521112023640, (packedPaletteRows 11 0x3e402a9015440aa0855009e600912078883c4222048b014)) [(0x0839986b43a794054567a482a4b53786025b87a91621112023540, (packedPaletteRows 15 0x5e201e880d4108a041cc02e500f24039014c482621170c068485c211a0a0d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x24a75884793a095b77093a898a58129b9257406131024124530, exclude, exclude, exclude, color 0x5a7873635bb5246204b7ab62398756847a56316021114043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093775458871b3a48116307a4b328b034b32a8456912a25025810, (packedPaletteRows 12 0xac105e00a688134209a08250226805720278903c421e2057012)) [(0x0168954b5350a7748326a784a6847a863539a26b8921012362510, (packedPaletteRows 10 0x3020f42099805ca026281312098884c420e1809084)), (0x06b8a67957925334a22583a0459876a54137ab865921113086720, (packedPaletteRows 12 0xbd0006400300874204a044ca02e480910878604c24261091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa2460159739578369637862a4563714595283a918901042142360,
    color 0x37a520947489835a456aa857608920784162a8496421316012350,
    color 0x2a88773952a4302996540756548394a186a931740411026168320,
    color 0xa899431085607565a807342671920a879537a2484612613273510,
    color 0x43aa837865308591596a914873796259a167296a6012024124530,
    color 0x542749a3a9587042a86760351a597465813896570621023183420,
    color 0x21537687329985344a379486a7480a76558642a76401912052310,
    color 0x2a6358a6374027589880475945654a3717a394629711062124380,
    color 0x3178a899567a63a6272945a74567085966295a485401312028310,
    color 0x274590aa82706943398767159a4568a6710398525611342012340,
    color 0x01272457a386053947657a488a9936750a8563925641812012340,
    color 0x82590473679a653a89604298a781280679718a355641315012340,
    color 0x01782a93656a044387265a798a99528a07a956346431417052310,
    color 0x2965704938704385376a845629479a86750a82675611312012340,
    color 0x980716483566a87474395a93705a592864265a913021023125470,
    color 0x24a807493266a5983a850a7445675a01889612355611392012340,
    color 0x590426987a378a35a81027694656314989278164a831052142350,
    color 0x7489180637a349325695278646550179a2a87951a601342128340,
    color 0x75490688393a763a7580a24559a13a097a2173496421412012350,
    color 0x7057368a38146a5984a765307195428406926a840912123423a50,
    color 0x138732a68454960395742489757a8978aa9237865601512012340,
    color 0x95791635a3428076a3294a79465349a71827a4366701052124350,
    color 0x73a7586359846907548019656a70948639483a172612221013450,
    color 0x2638a09a659748745305479393687309a43718a66912125051820,
    color 0x128a2a37635478479856842096a284a67754396a6401315052310,
    color 0x722089546067a3835968a574a8419286037196525641315012340,
    color 0x8309a98246598735747092a4a862a506817a25365641317012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2120] treecertify1284_2120 (by decide +kernel)

private def treecertify1284_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x412a32767a9894139a8556a861b8a067436489b2b950312042310, (packedPaletteRows 18 0x1304098081a402d041e501520278603c24220893024580943082d810eb0085015a481d210e902)) [(0x5394602814585736b7a42658a4761796468239479130112072350, (packedPaletteRows 17 0xb8205c0445100e8417120a8841424220911044b8124b08258110c02a5805280ad2114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb9553494687263569373789278618b568a79406110024124530, exclude, color 0x94205783b428735ab5996831645647687159274110032621530, exclude, color 0x7283624a175a99a65579261987067443a978689150312062310, exclude, color 0x347418586723562592879793615876a59846106910032124530, exclude, color 0x4a275b353782968b991462b96a5647768935b03110023671520, color 0x7225589a58b8a6461429a7249ba289a437456041600b1617520, color 0x29957835ba3a768b7358796645a16b618b29a04130012612350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x247a39bb4591875385a339a76927b58a2717b5980610024124530, (packedPaletteRows 14 0x2b40178803a083502128055240a90144481a21030c0b8485c21060914c20)) [(0x97358b634578a23625b71248a7681621587489760610034124530, (packedPaletteRows 16 0x9e004e202704138089c02250096600b202b8a05c442a210d02446405b080d8114a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa275074a436196b58916273b583865a7b647a86120432032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x325580412739167b8b9678b6465b69875674b932a910312052310, (packedPaletteRows 10 0xf041324059014448120914c8056102300a1500ea02)) [(0x26a3897a9b175483472ab16887905768a13865275610352021340, (packedPaletteRows 16 0x4c10352012840d408998054a0122413110988154302e029701246405300a55016a02)), (0xba30628348914736879a529b46578193692736816910042172340, (packedPaletteRows 19 0x57002f4017820bc025e00aa90154405a0855022a804b11058482c0516024ac8056102b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x79a51349374b975ab7521868435647625b1a404160032621530, exclude, exclude, exclude, exclude, exclude, color 0x824a7465137b47396568745616a9403b85a14ba012312025370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43267b48a61148752aa1379875605427673526a85610853023410, (packedPaletteRows 16 0x9c0426008e9013408b9805c502a2213108b8810c122a0292c8026044b00a55012a02)) [(0x5a8043a93b812b5445694a8a4b9275861b2359a87910023123540, (packedPaletteRows 17 0x17802aa10350426500711088840c301a121308418240c109a024cc806604330099500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x874a6959683a542482531a19580746586287495120172071630, color 0x82baa86937a744931989276807b986748632a56110423023410, exclude, exclude, color 0x2a05785723496286738498935a98b74647635b6130021415720, exclude, exclude, exclude, color 0x1974a887a95433441725a896064758637a18998220361061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x761a847b8569385a39461b322389605748649a185620251012430, (packedPaletteRows 12 0x7e005e201f040f8086a015ca02648130c0b8424c11058414c08)) [(0x718903bb4a5354a989b429836539840865ba45b656212a1012430, (packedPaletteRows 16 0x7e003e401f100f8207c043e0106840d4081a011c9002280111068841424299016c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x25b07941a778356a63831ab987ba8a52472b860154021421530, exclude, exclude, color 0x84720a6398087b14a968a7a294a17920316a7561923b6023140, exclude, exclude, exclude, color 0x234798a4806a259841795a62854579a07954a60013123531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a850a7b2346284b387935697519475a81354b9a8510123097420, (packedPaletteRows 14 0xb0115480aa20350212240d10838605c242e1093024180933081d810cc02)) [(0x679505746b3619a349314b14a8297a46528b46798b10223035610, (packedPaletteRows 15 0x56080b004f4807a103d041e811724059015c502a2417048b8221c04a58110c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x35274a49239756875a1969762a85a4979a56406110023431520, exclude, color 0x839547784563925466596a586a30981324879a7012132021450, exclude, exclude, exclude, exclude, color 0x32127b4397a8579a9b5b95a20895a197ab58356140423031420, color 0x74061589231874689972538b765369b857346a9120034645120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x148307a2825b73653b9185a2756b3987487b53165640621014320, (packedPaletteRows 19 0xe082f00894809a08250212804f28028a04c442a210f090b84254122e0293012a6404308218112c02)) [(0x812923974a68454756749864879016785b3978125650312012340, (packedPaletteRows 18 0x2f00554401a045d008e5015240b90154502e20470c0a82454112a085701226405308298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2417a7388ab796936ab587960a6247932a64865140823023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3809a2382a7894647a6b74268674516ab431979110023643820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9208621b5468347943b97a51a678254a17b374561710023536920, (packedPaletteRows 15 0x4e802f10158089c021520228817280a88444301e121504888224410960487012)) [(0x49682955b691b487a547b53873869864397374560710021316420, (packedPaletteRows 13 0x5900ac10550826820f40828a054482e2205108584244092e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7a043881353679a459a28769a75168457164556120032128430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5873375285913a94a9749a2746564381bb2918740610082412350, (packedPaletteRows 12 0x5c105e008a9017402b9011c480e204d08468225c109a048d014)) [(0x2b571639874328a17349a58645669b487853a4720410012625310, (packedPaletteRows 13 0x58209a405d102e84154108a012ca01e24070c098481c111a0495014)), (0xb7a884b53261437937569a244a80175862a175686560312012340, (packedPaletteRows 12 0xbc405e082f00858027a082ca02a481311058480c12260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x643940589120763a51b0a7658ba9659356a84b0121324824310, exclude, exclude, color 0x756a2928a5743b54882794560478959387a54a9110312042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9432847682b2b85ab61723738a6057486a7569185610351013420, (packedPaletteRows 12 0x9d004e20270113804ac012520128047202b89014122e0495012)) [(0x27870a6438b123b537948aab528b47a8668ba4715610321014320, (packedPaletteRows 11 0x16201e820f4086a0124a026221309068215c09260293012)), (0x79053672a7686125455a49b4589a2476113289466810023413750, (packedPaletteRows 10 0x2f010f8028a205d020e221710888605c12220895024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x82034754563a86b5b9b37a93875276728b15460161024124530, exclude, exclude, color 0x58a8a474ab0b9384995b33b287291ab72974a60131025125430, exclude, exclude, exclude, exclude, exclude, color 0x3886b1753b5a145597a92a8b17826b2ab7398a0016023623150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7908847366753453894b17a24582659431954b28b510021321970, (packedPaletteRows 8 0x7c103e021a881540868a054421a090d042)) [(0x6908154352b6745476b4a74389a7b6538a2673898710021321640, (packedPaletteRows 12 0xac011510168415402a9010c440620470c0384814120a0897012)), (0x84039683525714a7247956197b654786b6584792ba10012623810, (packedPaletteRows 9 0x11820aa10250412811330098901c240e108b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48aa86374362975197553a989745a8652917a76012032521430, color 0x455267978147185819639b4a685397a39685207120032432510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x673a14877845293a8a952416391a4564792a56780410032621530,
    color 0x0538934aa4672409a2869841a78978530286193a6516152021340,
    color 0x4315706a8942872985869a9a735a3596772598a36510412023410,
    color 0x7984235354a2507659260647a6389849a12a76896011037124530,
    color 0x237053758239a8618a45a587465796431618a47246100621a2350,
    color 0x8a975765318273499a4556648a502786431248674610321021350,
    color 0x2730675812996a45456983498275a41673547a81a810023163520,
    color 0x0845374327668518a6450a75284a6804769175389a21321017320,
    color 0x84950377234516486459378921867a659717652a9a10223013540,
    color 0x41a7028235626a7895987481697597816a6754916530324014320,
    color 0x8965417a552689a9722194734a104875662a45383710332064510,
    color 0x712894a75a9453356424a99457601678583a72165660312012340,
    color 0x65048a72978782344295926531629a86173364575710015316420,
    color 0x68392765328735a48a634786456a17845925741a0510012412360,
    color 0x5a7802429433798a413765648929384a7a7953148610521015320,
    color 0x5971a36673995a144537918a24628576442a57860610023423510,
    color 0x18460278345a57946a376a59a86a764587a134856520321013420,
    color 0x590894537a56748a463615267a8426378712489a6710021321450,
    color 0x8a04523a79526891687a741349275938a15574363510026164a20,
    color 0x3597093729a468a3a8752a686a471673983162975610812012340,
    color 0xa55982a4a3834697738192716456798a528973160610042152340,
    color 0xa20a3745436958674548198679a2581677895a236910023123540,
    color 0x94094a73578364287352166358a35716887a6523a610042125740,
    color 0xa1764134835a825a76987a8729405768448931756420321051320,
    color 0x12a0764987849298450a83257364970a587364a95631621013420,
    color 0x98037a4766135871368a233589a1a5786475a8915620452012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2128] treecertify1284_2128 (by decide +kernel)

private def treecertify1284_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa1785b675a23405858ba0632194b68a96373a7b86012041231540, (packedPaletteRows 14 0x2b0209808b9801c80ae2209108786014120a084b02446203b081d8106a40)) [(0x8b9564a1487380562a6b041279ab3643a7697b286012031231540, (packedPaletteRows 17 0xba007c204608230117480ba205d042a810930059403c9016404f14048903c12158412c08))] [exclude, exclude, color 0x4196726b5358049a8950671274865ab885b72b0312043732540, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x73a0b29b88613ba91855670a8215693857624b9132027567310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x486782bb1930b49567385920869a70147a2957841513512042360, (packedPaletteRows 15 0x27002b005140879401c902a404714068905440ae1207042a8095b101d8414a40)) [(0x49658736b9a03b85378b2940868740147b2149751513512042360, (packedPaletteRows 23 0x56102f00534409a10150426810f300694054902a2805110a86014242a0a15048a8225410ae024cc20a6081300ad4810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79435832924750a9643b031766b90859567348b121627041520, exclude, exclude, exclude, exclude, color 0x28543760793854a3b80729696bba847928a4565113512042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4830768b2575b4399857146039718564726915a8a021032641530, (packedPaletteRows 15 0x26021300514801a085ca01a240d10878605c240a0853024b620530829810ea02)) [(0x3450a84b257b189a678aa36098764564726a71541021012672530, (packedPaletteRows 17 0x9c003d001e100f04078084a404d022e5011102b8482c092a0296c4056104b00ad4812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x62703495a8a547539a430841a756474a8751610321012672530, color 0x3496a7754083512971486a424a876a87a869352101223036140, color 0xb487259384915657b02487618a5647825b47610331012672530, exclude, color 0x4a862499710867a390283537a4654712986a480351012572630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017b8743875a409145a5362b6b918926829a536786240132a3410, (packedPaletteRows 18 0x780018106a045cc02e501720258a03c4216180b04858224c0926028ec4036083b02294810a02)) [(0x8130a36684706b4245b9473a24918a9689678a125b21013293640, (packedPaletteRows 16 0x7c205d041e4813202b8881c409e181709078243c112a0497014b8091b0095480aa02)), (0x3b5502616807814a944a25767b385a97884a273b6812034732150, (packedPaletteRows 12 0x1a405d1026840b28028842424020a1502496084b02258052a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37b9532b464a709890638529a61b7839567344b121415065720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b275a96a401383a4b2968b54b8691760913b2675643512012340 (packedPaletteRows 16 0x7d0046082300574409a013cc01a5007120a88854422a204509076104b041d810aa02) [exclude, color 0x5a067a9842186b9283845a041769175682b5767342013513240, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x315698aab25b8674285605674a06572a486b9ab914312024310, exclude, exclude, exclude, exclude, color 0x369647ab48a52983505418324189b64aa56495b101223031680, color 0x01988a6a76842567483593579a9570a7395465a213214043210, exclude, exclude, exclude, color 0x7269855833789a3542549b646504674697b1898101312072350, color 0x27687aa3702b49a560458348ba564746a18728b131032421630, color 0x598791a3527a84538ab45b2589046773b4a194a101223073150, exclude, color 0x18a42b7b721872a0543a8491759ab773a584b56302513043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83659572544016a7a3987480636b418094a1ab59ba21213032580, (packedPaletteRows 13 0x139007c083d040e805330048a034420a1209042780a3c0499840ec08)) [(0x073538796415460229a6675489469188a40a8973b421213053260, (packedPaletteRows 13 0xf4801a203d081e8113280a8810c10a20495012b62053082d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63595144607827489086759279834b63a26418b132025135470, exclude, exclude, color 0x03668594845802ba32b7b238417a768aba67829121043731640, color 0x346896b8a0a7b8645a02419983b1236b69a455b125034132680, exclude, color 0x839456b87723aa21920476853a8b76b96715a06141032524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2373b84a658a38469129674b914669a898b172a0601032421530, (packedPaletteRows 14 0x2b010b4402a104c8096280311038842c302e090b04458212b080d810ac02)) [(0x8217a02186951734650a4b564796b64795b749a2b532315042310, (packedPaletteRows 16 0x8c8046082302118088c0115021e6015120a8844c30020a0101466105304058116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x726b9525663743b8a3a855a7b88967a89761209102093132650, exclude, color 0x58a2753790936481679648a93587a89262a4560114036425130, exclude, exclude, exclude, exclude, exclude, color 0x2a19862432837855364a9b94a581a765941a804106023536120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b384367704a39652709154814a8b5647a874b529761032521630, (packedPaletteRows 14 0x2f8005840ac015d202e841741089400c422a204f048a8094b040d8110c02)) [(0x0927ab68287b3539484510968ab29106764359a85613524041320, (packedPaletteRows 11 0x45021e500d202a89054441a20450c0b84824141d8814c08)), (0x375ab847072b9549851097a492a186a782819a355641325021340, (packedPaletteRows 16 0x3c103d021e805128008a05c482e2217108b88104111a048d014b6105b04298116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a99b6453622b51162a78834ba5b943ab541960021036134520, exclude, exclude, exclude, exclude, exclude, color 0x49a892330b867350283b53814a5647256ba1910761012572630, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b083457861a672359768549b0239b449b794752a012031218630, (packedPaletteRows 8 0xba202d0826405111018282409220291012)) [(0x038b28ab5441835676a9a54b906917a1756563979a23012712340, (packedPaletteRows 16 0xd0026101f04174803a10350222500b20248a014441a21170c0a84824122a0295012)), (0x3508475b861a6723267b854a70a4b3574ab648929012031218630, (packedPaletteRows 9 0xb4805a1055022e500912068815c30060a11014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34627853a4a6889741025797a69367a897a56a8012031512430, exclude, color 0x64788362570911394048193596287486946a2b0312051256730, exclude, color 0x07836594623908545879a7157a148a9414975a4621032126830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a456384541a89637647952a09a517566219738b583012712340, (packedPaletteRows 8 0xd0015200e840d20258813c24120a09048)) [(0x840a72452b35b9a86738248590b9417569b58317a013012712340, (packedPaletteRows 10 0x1b04138024a40250826804b280392034481e2105012)), (0xa206749b5495ba3637a84285908a41756583b2176013012712340, (packedPaletteRows 12 0x9c2056042b00454809a20250416404f108b8484412260893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x98706a46547824639389140a89568a21a6b350b152023135640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7947153a20653885969a6b18b9469a8b4865a10621032421530, (packedPaletteRows 13 0x7808bc012d2006810f28079203c80922409110b8814c240a0853012)) [(0x7b894052a45a9b38367a07566149710989b36214a423612012370, (packedPaletteRows 14 0x1f400b840ba402d102e84174088980448092280912058242c11160853012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8a25970644376594864584321930717b8a25906102536132740, exclude, color 0x82939a7984067536578a0587a20a97328679156141325021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3488205ba748ba2a125268167ab5b0855643709106331516420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069826515aa5730938873a6454238b1a073a41254912426076180, (packedPaletteRows 11 0x561022820d40299800ca01e4051090a8245c110e0497014)) [(0x0758a72687951683438630943451a205713b4925b921419057280, (packedPaletteRows 9 0x159006a404d101e810f402a98054482a2215102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07a76546549828739514048297569821a68379a132023135640, exclude, color 0x0538ba98b89375a792a105b564a0894179328b4123442021350, exclude, exclude, color 0x01278337963a2578560b774915b09a63ab219a9921516068270, exclude, color 0x0a845795a79086a364871b4695549013b42a989212351013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53b064a7b9a69487432895a04967b175692a3b570613012712340, (packedPaletteRows 11 0x2e801701114202a0834480a220d102284854122a0891024)) [(0x79ba3048670294a9724b3a5665478176023a96575612513013240, (packedPaletteRows 11 0x26042290134109a041500ae6011280b9205c80a21215024)), (0x289430aba70394793447b82a684751760a57b2895613512012340, (packedPaletteRows 9 0x158028a4045081a811328068841c40ae180d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a49427b6b49a2837869a654781760237896b56012513013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x023a9568568567149874a490619737a1534852974712034132860,
    color 0x5970426756328489457138404a8196579386597aa012023136540,
    color 0x86543a9a98203a74978579106532a6809a84276a5611425021430,
    color 0x2319703a781986a4584704a82569780977a526396543215012340,
    color 0x2344835a799750a486a702687a893564765178240911032621530,
    color 0x382a98494520685a4506a9316a92774654536a985711023163420,
    color 0x246a3869a8710569750a32487481a56478527a491031012572630,
    color 0x42303878a4579a466a49926170751a3a8759752a0611032521430,
    color 0x532aa389840a461476295178689734296874951a0671035125430,
    color 0x47a6087890154357436539a712958a69039641a28321213062450,
    color 0x7135228a80a4196975049863a64975647982765a4a31012672530,
    color 0x5294498a960782a376a28a5329287613647375466011015375420,
    color 0x326a5489632039a578a90781465644769a6917828911052421350,
    color 0x850462343a3785a9a975348096a1456477a498161021012672530,
    color 0x93576a945386702a4505849178a353467a1268932012021413650,
    color 0x8154097a280a464683925a487a985175027a35166533612012340,
    color 0x1967809505384a3a4748a296a48697160926a3755623512012340,
    color 0x6a5843295a302984267904178a89356754686a79a712031461230,
    color 0x342a97451606981a896a40a89352765477389642a812013732610,
    color 0x176a80942704653a38978459a94687160913827a5623512012340,
    color 0x5a69734268902a87450831a48792641673487a59a615023193520,
    color 0xa16874a254895a4298957384394611760876392a5603215013240,
    color 0x4165498a04398737a989264aa867571601a983655623512012340,
    color 0x28806a910257383764614a5919a549a50753a9685643128021340,
    color 0x9830747a018469a538746a258914a176067a52385623512012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2180] treecertify1284_2180 (by decide +kernel)

private def treecertify1284_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x65009a6942b3950a24654b981a3863852708a1457521134831260, (packedPaletteRows 16 0xbc201508168115300b9205c502a2409110b8604c212e0917044b8213b101d810ea40)) [(0x073a44925838b20467ab9467b59a6896520167935621153031240, (packedPaletteRows 13 0x15a00bc0415201e8115280a9200c8092240910888124405218806c20)), (0x348257bb19073146195a970b84a95a079b5697a35612243032140, (packedPaletteRows 15 0x1e082b00894806a0114809e240f108a842441206049501468094310218414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4580316269a607543a789308793b7a962691472a8021451231450, (packedPaletteRows 20 0x5e0026082f008b480aa202d022a481514098885c212a091704438125c051a0256c40a6104300ad4806a02)) [(0x6a7851a92b24903a7b3406755483a4158b8536744021026156320, (packedPaletteRows 18 0xf0095420aa0855022a805130089400c48062047084b8213c092e0252c4036104300914806a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x628745b45a306a5740518895316487436827bb0172032132450, exclude, exclude, exclude, exclude, color 0xa646475a432150979360786b9a207ba1b237497113523024560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328a4795a789350b459682b6937058467174856a6a21132041530, (packedPaletteRows 15 0x5e02030085480ba041500aa601524019015c42220901014980943021d8056a02)) [(0x328b9849ba7a38024556b96b43505846717956b2a421132051830, (packedPaletteRows 15 0x360203008f44079200c809e281110278604c211a0901014a6203b0099480ea02)), (0x527b6758a960874345069aa49853a79681938a249821132061750, (packedPaletteRows 19 0x5e800f00854804a1015042e6017280b9200c8082220f10268243410920481014b62023020d804ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7234583b98180364710576a946796743838179545a21021649320, (packedPaletteRows 13 0x54802a045ca0222411108b8605c212a0913014b6105b022d8056a02)) [(0x81a4093a2664737931068524869368a475398714b721021548320, (packedPaletteRows 12 0x5c013d0826601528098882c40820a0d042a6105302298056a02)), (0x6288014b733ab974930675a74569b47a853176844921021581320, (packedPaletteRows 16 0x6d0036082b010d8045c0115200e8805408a88404140e0893014861043020d8054a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8346577a44753a258926863891056a47a6324b7101132026580, color 0x32601443a9569830567a547697635878a65b45a821021784320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7136924875360aa4585248836294862b0987466921135051730, (packedPaletteRows 16 0xbe0056082e9017440aa105d042e8113402792054481e180f044a8122c049d8414c08)) [(0x027b368a4995370854a745a683954785290169a8692113a021730, (packedPaletteRows 14 0xa84054102a045cc02e501724048883c21260a0901448095b10298416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02453839b85379a97a54870b8721a95b125467a121034142530, color 0x04224768b35a8679768b704a52785029815b656131356021340, exclude, exclude, color 0x0358752846907941862957342ba863544768b59121039632810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x784b491975210816b8057662a575069783827654a531324024310, (packedPaletteRows 9 0x134806a045cc026501720228222c09198414c08)) [(0x64871499782105356805768295a506798a925684b731324024310, (packedPaletteRows 15 0x36022b0049480aa010cc01e404312018845440a61805044a80953082d8116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x413a71786953ab928a865b412057343847b6256021658024310, exclude, color 0x37a453b288a56980576624ab9465a8a81769487201021641320, exclude, exclude, exclude, exclude, exclude, color 0x7a810369a03a8382592a26492536a0931265756441861021340, color 0x43897aa866254543b89b9a17529864289b3a606101023423510, color 0x7264013499ba368057686752b960782a9b6345b181324024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437652a58243ab73940685ab2979a80b71857364b901124861320, (packedPaletteRows 11 0x1d2002820320258902c4226109104898224c052d810ac02)) [(0x6823947828493ab73a067559a27a4b09813975647a01126561320, (packedPaletteRows 15 0x36081701114200a08450222804728019015c482622050c0a80a5b102d8116c02)), (0x63249a452ba378b375068575b298ab04718573645701126861320, (packedPaletteRows 13 0xd8203a4005042a500924019014c4826221310228604409258412c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x51837253094a6470685b2a566098578a561744b241321761320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x82529670962a63408754b58739b456759613467131021458320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a27163768352b0494b883a75382ab896306a7844912451051620, (packedPaletteRows 11 0x5e011e90134205a043480a6240311038603c210e0857014)) [(0x074886bb5325460913256b71a4823578a60973843912991017520, (packedPaletteRows 13 0x158087a4035041e810930049401490222411110a8845c302e108d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x58278b76aa04629b479695743a7596b8a44ba09121081541270, exclude, exclude, exclude, color 0x02a685584567b43798b04b49689710567b29a69112412072580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73518484a9035a46708565a92862349798a7440231021791350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6138492b6703a28479307655b99634b8358b164a821027471320, (packedPaletteRows 9 0x178409c02350822601112058844c211e0853014)) [(0x8b9337123b406a2756940865ab91493b77b169846921028481320, (packedPaletteRows 12 0x5c105d101684174107a013c808e24151083881243012090b024)), (0x73694818b5206a3954a907659b81364b8b693a74ab21027471320, (packedPaletteRows 12 0x5c101d200e8411280b901145016240910828605c10960497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x72585489a39862763584a4651a407994a3718a0012312714350, exclude, exclude, exclude, color 0x91a431275032a64590856ab95b34a73769a54b5721026461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x781b30854a2a37b6459b40b3a74048567a5749826821132021530, (packedPaletteRows 9 0xb4808a084502165003202a8814c14260295012)) [(0x38a87066742a358b459640b643705846714b7a625721132021830, (packedPaletteRows 11 0x5e02268211402a9400c809e2413110b8844c14260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x327994846064567076886319b157494785231a8152032132560, exclude, exclude, exclude, exclude, color 0x75a8948a538624660751a6593074589431a7225021132731460, exclude, color 0x59668aa62432845284a37b951a576b8349b6570021038531620, exclude, color 0x588475b0b3a9445a4729a7383795682315b79b0121032981540, exclude, exclude, exclude, color 0x814ab05a965824525699537b30746869b843aba021132731450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6985273469308ab9140765785945476a8a3871941021021457320, (packedPaletteRows 16 0x6d0036081b010d802ba104d042a8051280a9015c480a211510238601c11160495012)) [(0x3b95124493203a8657085654269a9653768379147071021684320, (packedPaletteRows 11 0x5601129017420ba085d022e804312028602421220495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x67a8972543087938a6547a26508467ba1659484021321961320, exclude, exclude, exclude, color 0x910273396458356065848796a6439765381945a721021481320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0877a64945538241955610385792364879614a78a912031236450,
    color 0x2794863937a34026378506855a2986489a75a6748011021541320,
    color 0x642530923a3a7824749506755a9a9503818573649781126061320,
    color 0x613402152724738a7a8965875a998305739a8564a501426961320,
    color 0x4287624943801932a3067569a5753647835786a4a711021586320,
    color 0x27940a3387426aa63906858742953984795187346811021547320,
    color 0x327970885792364a6a4948a0a49570895375a3895611152021340,
    color 0x324a0759a307a885914865721866852a0a9584375611324024310,
    color 0x74a60575189547641a5690a286330467893741a28921231032450,
    color 0x713a084669813735a756802671a043567a8576249241228054310,
    color 0x028347975aa41536156858609a7522649a7971846831021427350,
    color 0x82942037a53746a965370865a92a6309753671844911528081320,
    color 0x93174a32a4a48026857965724895893a736985746001126571320,
    color 0x074329a926721938a158608694565349718675a4a431021576320,
    color 0x35871246950937a43708564976558346776139849a21021681320,
    color 0x6a098145358624746595705839a236784a7486914012031231650,
    color 0x49906753560618345a398745758a228796a672a9a412014217650,
    color 0x8a0417379836418598645760a5192495869275a44021026527310,
    color 0x280976a95347123a843267504983a769853a7894a012015615320,
    color 0x43267855a79a64035401a764938a0856935789168912231012540,
    color 0x2940863586482767a90675a2759743a581537a649a31021541320,
    color 0x870a434673281a4513567064a599654781837654a021021586320,
    color 0x1a609397032574275878a9a97588256a095631a25641361021340,
    share 0x0627369842a7839564586074596894537a875194b031021451320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2192] treecertify1284_2192 (by decide +kernel)

private def treecertify1284_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06a154a9283948a4892340a58956a786039b39685621162032140, (packedPaletteRows 15 0x3e012e8047240190124421e108704878225c109e048f014b8093b081d820ec08)) [(0x0691b489253b95a4872340b7857b4786039b37685621162032140, (packedPaletteRows 14 0x2b040f804aa103502126007240190154481e1087048a8124b0829820ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x42395765a376aa819792889a541095767619556021832032140, exclude, color 0x48613529637975aa0265978a9539a867579a365021182032140, exclude, exclude, color 0x7b9b5943a04957a0831598a2b5146782487baa0221043132750, exclude, exclude, exclude, color 0x04154985a3a859867307979384679058a937656221142032140, exclude, color 0x013514a29a79b862790646978176405b46795b4523312052310, color 0x3785a965804485709364216b876453b7763b890221012436510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4658716b7273403985a0285691a03687b28ab7535621415032410, (packedPaletteRows 16 0x4c1056041300574806a1035021a8051280a88854241e0a0f048a80a4b08298056a02)) [(0x475b7612a803ab891510b865987a3b872382476a5621435032410, (packedPaletteRows 17 0x17a004c1056011e900f4109a0434c00a501720208a03448260901044a8124b082d820ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3b450a9ab4679a65709362867b2765b1526377a121043132540, exclude, exclude, exclude, exclude, color 0x4157986a480893570965aa7503897b286574356321416032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21863794250648ab5687b99531bb9638534982565601412032410, (packedPaletteRows 15 0x56082a840f30078a03c481e210f102884804112a0487012b610430229804ea02)) [(0x43b681729406a9954a72b3a916bb3746982ab4765601812032410, (packedPaletteRows 13 0x158083a103d040e81074026940041122085702488092b081d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x21847a45809789a7682a36931aa396877a24956301412032410, color 0x317a876a82a94817639a29580976a8283967a56401423023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9324866a9871a79a5767265907435935974a25640123a032410, color 0x4371a9430a79b748459b895407658129ab1835a102223831740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a871645a3790a8b3658224186782560563478a6021413234710, (packedPaletteRows 17 0x13c009c084e0227008b802ba082c80ae220909078425c141e0497014b80953022d8056a02)) [(0x9860816623295074370584541874576b9b354782a021312743610, (packedPaletteRows 13 0x13a009c044e00a28417402b9015c40ae0857012a6085302198054a02)), (0x7350816a7469709643058ab418529587656897328021413234710, (packedPaletteRows 15 0x5e022a9007420ba0454a0164057108284234120a0889012b6085302298054a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb05778542b05a8395263947568ba10941368ba0121342643150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3ab615483b0596964a298047589344068ba76831b421251092650, (packedPaletteRows 16 0xae001e080f0207804aa4055102a810f40289400c481e204509098123b082d820ec08)) [(0x056a950875b473349a27043913a2668205a48b567921119b62530, (packedPaletteRows 12 0x3a101504225015240988144242e0a17048b8223409198406c08)), (0x0467a7b58932a56432859370b3a1728495a918641921016568230, (packedPaletteRows 12 0xac805e0212880940839205448262045084b8245b08198214c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x012ba74697a085362867933781549b67063a72455641512032410, (packedPaletteRows 15 0x4d1026481720298a044482a221510828484c12260849024b6105b042d8114c02)) [(0x04317a296580b58a28796487659395a7092a76b55641132032140, (packedPaletteRows 18 0x2f04094804a10250226805528069200c809e2817120288844422a1207044b8125b040d8106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x795a279038543b9824b5ab8a7930a719982b356141275032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a72984b90958182ba37ab5b9a840824ba3956141532032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b7758965396063ab86b13aa486728ab9043a591921321028560, (packedPaletteRows 13 0x17a00ac042d0826500920278903c4412205109038241411120849012)) [(0x056775a3b42a30a4168631749378bb8a9304835a1921421028560, (packedPaletteRows 17 0x15820bc022d201684114109a0434a01a480f14078904c421e2051090282414112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a86439264b14839518a08357a6789b3ba13439521421027650, exclude, exclude, exclude, color 0x0a71532a5909374869234341a6789350469a769521612072510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0658153397a70b94b6263ab9874b762a443a29677921019423510, (packedPaletteRows 9 0x1810bc022ca016480b202188424408e1091048)) [(0x0638159b7a7a4ba43726504394847302a53b7a988921815025710, (packedPaletteRows 12 0xac1035201a880d4206a011cc02e5003108b8485c210a0a05012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0735878964895145371305972653899368125a9621421026470, color 0x0328634ab69a44b7542801a7872b6ab376829a9921119078640, color 0x96840352657b54a0ba2984563a10642835b46a6113812042390, exclude, exclude, exclude, exclude, exclude, color 0x065127ab9354884968960ba9978635496857356231412032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x412730b648064a89279578a571972954bb8954725631813023410, (packedPaletteRows 13 0x15808bc0155022e804d28029204c440e204d09068420414020897042)) [(0x01a26857863647947b8095b521829508747582965631413032410, (packedPaletteRows 14 0x2b40178089a105d022a600f280a92054809a240d10828425c120e0845014)), (0x378410b9450a94b987a9866518b47a83028b3a575621512032410, (packedPaletteRows 9 0x178203c043d201e880d40868841440a61089024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x41837997446a584785939618608793289735656021512023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87091386a7264045b607853b1a8a0b76354836929a21412b23410, (packedPaletteRows 12 0x8c022e008e810b40269402c80ae2217050a82254092a0297012)) [(0x759416784ba604450b73926319835796829b3875b021012823410, (packedPaletteRows 12 0x7c042d2016880b408a92054500e1095050a82454112a0849024)), (0x03698a3578765045985b42b517aa7386026871431421412023650, (packedPaletteRows 15 0x5e02268207408698034a022241311088844c242a108f050b8245409260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7581834973107a909643a92a642a1987b762860136025425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3859247478064aa93827409368a95705816a96785611253032140,
    color 0x064279a8543a9043759216a5587a874907a954835611283032410,
    color 0x0788925452364aa716a26093a8725a987643a9855611436032410,
    color 0xa938927684075445204a9645a89375861782a9355611032132740,
    color 0x423752186a9619a7601a75a87933a576997586a25601432032410,
    color 0x9435604a870687145878a3548729a2a957027a965631126023140,
    color 0x9275846698a01845036a427a538a0596832897655641172023140,
    color 0x853a946446027621029857697a33768911584796a021035135420,
    color 0x0a58727538901a498492a57965463975092318a75641132032140,
    color 0x0275486a9886a014a9295a74638599a5380712585631132032140,
    color 0x0738829a957540643523618aa6895768049867355611472032410,
    color 0x0998a3138542677468509a825692760986a345875611423023410,
    color 0x02356984978a40759a615723879748290a8594635611326023410,
    color 0x027814939625a918237056658798a7059975138a5641643023140,
    color 0x9a58a576059234796081438264a165487734a6894721023136520,
    color 0x470a647356783a56a320654998126a571283985a8312014214760,
    color 0x287a1433694957a9166370529248a7829873196a5601a46023140,
    color 0x90370585a66409a462867423367487a3013857297921119238560,
    color 0xa5831497862470927893563817547395869245875601612023410,
    color 0xa3455877936490548079523786509486394283761621112023450,
    color 0x291796484365a5873876907452882a96593658725601143032140,
    color 0x781792486a30a5340968543295880751393156725641276032140,
    color 0x671292987830a9380825a6356a4806913931a6575641742032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2240] treecertify1284_2240 (by decide +kernel)

private def treecertify1284_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3479baa835869474a660b51729531157ab9594ba0621036125430, (packedPaletteRows 19 0x5620228805408b9804ca022280f120b8843424220a110488822441086048d012864053082d820ec08)) [(0x562193849731b5a3b84735a9798a6281756ba6280601024524130, (packedPaletteRows 20 0xac102e021a900d4204a083d02266011280b9014c4812220f10838601c122a048901246405b081d8204c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x634a73465753bb1a529708157b62057a266458a102431216430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x645084ab1a6729948a582b7023964394871ba6397021035135a20, (packedPaletteRows 17 0xd8206c08360112820940289805c80a6240b11088840c3016121508418245c10960246c08)) [(0x6b5074541a67294986a42510239a83b84199a63b8021035135620, (packedPaletteRows 15 0x36012e9017440ba105d0226404f12078883c422a1203048a80a3b081d8206c08))] [exclude, exclude, exclude, color 0x68047a2546934652890477948191587617635b7032312512340, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x34a5762436b876b1096787689229874aa749398012123031460, exclude, color 0x83554949a2174691627a82a863437689a964560021035135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0747a2236a35b96164a5b690548b718907295ba75921315072360, (packedPaletteRows 11 0x5e0412600928039202480aa2211108b84844120e0857014)) [(0x0858a2635b15376994b376908448a27105337482b921419072560, (packedPaletteRows 10 0x1a90034408a102cc01a5007202989054440a1083048)), (0x0598a5638435467a74a316385049827198ab9a248921623021750, (packedPaletteRows 9 0x18045a100d042e8053280b90124420e0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6234875860793a34507ab28465b8a674857465a112312042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31508ab869975843a495761069832254a694a2680621031421530, (packedPaletteRows 15 0x5e202b041748059402c80a6281112078885c301e1217084982114091e0289012)) [(0x375086b81a975843a4671a6069b32254a874826b0621031421530, (packedPaletteRows 21 0x17880ac103d202688154207a043d0096600b28099202c80a6281111088844c302e109305098224c108a0489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a734538945937676264870b4791981a43835296921512028570, (packedPaletteRows 13 0x15a00bc0406012e8115300a94044808e240710848605c12120853024)) [(0x0457b863b475130a9336a482843ab1896a028a47a921512028530, (packedPaletteRows 12 0x6a403d102e600b28059013c5026241711078600c211e090f044)), (0x03675aa3642548b186b6a870748361853b4953a24921752027160, (packedPaletteRows 12 0xac405e040300874109a014c80962117090a8424c10860493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a59b8739430681724608512986a145a76b856b70641032125430, (packedPaletteRows 12 0x7a4055082a8215402b9802ca00e2817120988434240e0903024)) [(0x0a8476b3273b0469482564a9478b61867509738b5612312012340, (packedPaletteRows 10 0x2f1017480aa10550226805128099013c481e2217084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x31056a86b316784247950493a6b54a1875a4606821032425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a75b244930656a54084762946a1157b298b5a3b012013237540, (packedPaletteRows 8 0x3c103d021e805528089014c4222084d024)) [(0x3a786a24068b75b548107462976b4547329435a88a12031231560, (packedPaletteRows 14 0x2f0407808aa10550426810d30009203c809a240311098844c122e0483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3424578039a98270a549857864b542a789a73a9112013735210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8933b677605ab3920879445ba80183767a89556142512012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8716532789a0348193a7092a564974a3968368545612512042310,
    color 0x7a902516796038429827a1853456a83a947584764521031631920,
    color 0x316407a9266298578754a6109a843754a98832490721031531260,
    color 0x319486a4236a7597542087947a691016985579366582312012340,
    color 0x063738528496a573a4758a42101924845a1875467821036162530,
    color 0x293047a4137a585a78384970658a3795216826950611024524130,
    color 0x384a48715930a47826107592a56979256a82a4860661031521430,
    color 0x6424731a80754698370785931596a5a82612a896a931027621430,
    color 0x895604a4377358a63a4520879447a81918075a966512612012340,
    color 0x58928564177360a9a9761094827942a584742a560631031421530,
    color 0x7a655a3897438095a478046292376294758859a70611031421530,
    color 0x52189764a37390a1a640837529756a798168462a0631024524130,
    color 0x255043341778969a65193780632a478924687a5406a1021421530,
    color 0x32785a462a507387a9096451a5934467928679829011031426730,
    color 0x1690387a36038179594a87a452689544a1647259a421037526130,
    color 0x46689053912054a634a58504a923707286378a31a912129381650,
    color 0xa2793a5376608579876596131839a2581a79582a0641024124530,
    color 0x53450676a86081927aa817438a217275a80367459412423035610,
    color 0x3249a583a780392857907416679811457987482a0651032124530,
    color 0x935a467838501264a8a0856986174279654769a30912013437210,
    color 0x72375319804a57978619a8632839665a947a98250641021521430,
    color 0x74894326305879956a2890a46975a075186a83655612312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2306] treecertify1284_2306 (by decide +kernel)

private def treecertify1284_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa43507857430864179b828569a9a517a960b65736b21213032480, (packedPaletteRows 11 0x27002b04094209a042500a2501710228485c10ae0246c20)) [(0x0629a6413a37540b85b7194b5ab762879307a5265634125021340, (packedPaletteRows 9 0xd4806a104cc026500714088900c04ad8412c10)), (0x869537931415460b27b60b742aa52b067494a8937421213053610, (packedPaletteRows 10 0x1b80118808c2046082302118046a014ca00d9012c20))] [exclude, exclude, color 0x72658924730a84537b08264a761839678a67906134012912340, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa8357192420764874b5b4639a546ba873569ab7012123031820, exclude, exclude, color 0x0ab47147b24033a567518a9b872985b0695ab5683134a021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083495175971bab5a6289a40628398527a4b7895562141a024310, (packedPaletteRows 16 0xbc1006012b004f4408a1035021e2813120384234120e088702428091b200d8406c02)) [(0x04327b92131b58a568897650b8738b6746758a325641215042310, (packedPaletteRows 15 0x56080300934804a10250212804f30099403480a61813084381253200d8412c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x94215658450478a578ab67b92018473718624a6031326721350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04437a536960172b68b72678894730278a45656131552024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31487367956701493aa0b254ba807ab56285ab375621814042310, (packedPaletteRows 15 0x56040f00934402a014c9026280f12098604c1426091304498214b082d8208c02)) [(0x7a8587b114b603695330746a4690675b82a346899321213057210, (packedPaletteRows 11 0x3e00aa90154204a0444c0164051120b848141091880ac20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x37b579220569b196a6a43b9a6a74b98534617a4012123037120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46507a1109648234bba679726a9b7087a46327932121303a810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74958ab26430a8b9638728b0a4176098157ab2795614312012340, (packedPaletteRows 12 0x7d003e2012840541099801c901a241110238605c210e084d024)) [(0x07284ab345a5973694b75629706a1172863836ba3912019612850, (packedPaletteRows 15 0x6802f10158405a083d0212601728029012450122209102a8605c242e1095044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x854972398790a3ba80a82b54b8a05b477a53465121312042310, color 0x7699a83109b363b468270a4467049a76a428956231812042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07472395baa34b58b8378049691193057315897a5624812012340, (packedPaletteRows 12 0xac205e081e90154406a044ca02a2817120288134122a0897024)) [(0x17658b9b2320b7a638a9a61946509a84bb39a1485642321041320, (packedPaletteRows 8 0x7a403d081e810f40289804ca01a4041014)), (0x2947a819b6801a376579b0a97860384a738a97b6564161b042310, (packedPaletteRows 9 0x5a002c4016010b00534083a011c80ae2211050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a884941315b63856263970b8437698463457284921512027510, (packedPaletteRows 10 0x2b40018049a403d021a8055300994054902a4047024)) [(0x9a75b83692015627462039585ba178456681b7948b24013413720, (packedPaletteRows 10 0x2740078809c0255202a820d40209205c502e2417110))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x670583856937ba62b10a84651a9687937142687021352421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x915ab8738903513ba6805a2949ba6584b28b49a66541312042310, (packedPaletteRows 15 0x3e202704138042c013d200a805730079402c8082280510278603c241e1081044)) [(0x78699bb32a18063a78206a7b4a70b8a64a2b46395641312042310, (packedPaletteRows 10 0x1f400f8047c01450422811140298a04c480a22030c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1887b9b170a3798042967a4120384b69723b856432619042310, exclude, exclude, exclude, exclude, exclude, color 0x97638a8692165454730185478a7469658479b02101223543610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b987a2407ab15657b105862a494673295a379848912035234710, (packedPaletteRows 9 0x98046a105d042e8117402994004901a240b102)) [(0x87549ab316a8053ab8204b6745907ab48a3872456521312042310, (packedPaletteRows 10 0x6880f4207a042cc02e501312098884c40861815012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa18b5b3846a358a20785946554916a695a23496021312042380, color 0x47697243025a15163a94078b96086795a569367132123054120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x793587a21610543939a5648a4680a364984236756521812042310,
    color 0x54a047a8166238546919765076a93274a37514928021035231460,
    color 0x51476a3a253947897420854646567185aa2538179801312062340,
    color 0x6a453727545216098964039814487908a56a35877811223063540,
    color 0x084279451782066798297684a591a9520936157a5631358021340,
    color 0x438908568054a22a9617a946a4963978092765385671235031240,
    color 0x183a92a8085917457629405aa147036a864928375637215042310,
    color 0x4a72a4372825809658430692a397a8941a7367456011015357420,
    color 0x356a028913108467a4757248695972a604867a355621318042310,
    color 0x0897a674133574962a94209a65819508783a15265641352021340,
    color 0x579031219886254746a9873065a78615443a78960a12023453120,
    color 0x324a0928951653654790a674a1987a09519572a85674312012340,
    color 0x95863537526074789a01a853a284a693727839a46014021421950,
    color 0x35a89353648095a174a626409348707265a265486912119082530,
    color 0x752a09a84330984649a564279581a2760938761a5612315012340,
    color 0x8275a396a41350686937792a5643719a5289a4714a01082152360,
    color 0xa5680a74232047319736845a9784786a053618978912125065120,
    color 0x243987658a1893739a98752a465a794601a562745601312042380,
    color 0x7423472890a156875aa8605368409a837359a8725612145032140,
    color 0x2167729580549a4578a840679860981a517a85325634312012340,
    color 0x35761368891705647907a52449aa076599a542365621312042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2312] treecertify1284_2312 (by decide +kernel)

private def treecertify1284_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x962527b69408364aa3451b857ba694a52b6358ba8510123031490, (packedPaletteRows 18 0x27040f8084c0235081e810d402b94054480a210510218483c1202088701226403b10118404c08)) [(0x9428541786056b733456b049769846052782198aa831321721340, (packedPaletteRows 16 0x9c404e082700974105980049002280b10858815c241a0297012a6405310298404c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7504a476295133a682a649675a81504752789a8130312427360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62a1b8895a46723475716aa28150178655746a989530324041320, (packedPaletteRows 15 0x46201b011730019400c80ae2817120b8845c40920a0104496405308218116c02)) [(0x3b119b48577816a57686192937a023587679852b5640426023410, (packedPaletteRows 15 0x5f002b0407802ba405d102a840540899804c48020895024a6400b08058114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x366b121a504a8a98245915a26b8b691a4753695120334046820, exclude, color 0x28b0891628a2ba9268067b954056873b7519656135341041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2635479b0896173b167a5b1a582b5a4768674539a710223035410, (packedPaletteRows 11 0x16009a900d4088a01448092241308408224404a18808c20)) [(0x4155673a029618b789a29493b87897a652a645377810332025610, (packedPaletteRows 14 0x1380098204c0426010684034101a045c48020897024880a3b0815810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x39b1249587b62ab769ab1452843075a57b961562a0146041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb9826ba47307ba2929a81286463a87865b3367455a10441013720, (packedPaletteRows 12 0xbc405e02268213408890134480e2055090a8420c1402088f024)) [(0x682ba97345057a89425b1682b9263586b74365479710331016520, (packedPaletteRows 10 0x1304114208a0414c00a5009120a8845440860a01044)), (0x57a6b2645723098a974512858297b4897b6356470910331816420, (packedPaletteRows 10 0x2b400b8085c0235202a601520298905c408a1803050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b349b7915624803836449baa6928675017298565651321021340 (packedPaletteRows 10 0x1e90174408a105d009e500d24039014c482a2109090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x246b337a54976a936872597b039a76756293456110214042310, exclude, exclude, exclude, color 0x0912a4863ba09a82576158723b5470147568956452136031420, exclude, color 0x42b3861b7087a948327a396ba286b77964128561a0461021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8260931295094b6345b57a7a6283785645b14a79a631021741320, (packedPaletteRows 12 0x8d002e008a8817410998034a01a405312078845c24020a17014)) [(0x9a675938b2130b7446296ab48a6067854726a4918b10231412730, (packedPaletteRows 9 0x138809c044e010e900f40259802c5016210b102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7298a623bba47453591a3b251a496b947136a50016027613420, exclude, exclude, exclude, color 0x69754387123507689b64956449587171938a204120352821360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a46527984b03397b95b87569a185760b3298575612312012340, (packedPaletteRows 15 0x56802f00514208a045d009a6015280a90124501e210d10248602414120913014)) [(0x0184a7b87a63043984945a4569727685073a98565621321021340, (packedPaletteRows 15 0x5e200690134101a015ca01a480d140a89054422e1813090b8424c1426028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a934137297064b2857b651568a0458715724a388a103a2521360, (packedPaletteRows 9 0xda006c104cc0265013202489024420a0a17024)) [(0x2a467537190a6457298362986150358676458379b510412923410, (packedPaletteRows 8 0x2c015508228215408aa011ca01e2111090)), (0xa786933527b954645a18735938602687548271a9b510421021430, (packedPaletteRows 10 0x2b4015808ac0235081e8111280490134480a0901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9265363184450a9745849178946025867a7198236a10321723540,
    color 0x93148a12866a95a39584a7572640493867a653816520721041320,
    color 0x9286478594037521a14965a474658376a59238975a10132036140,
    color 0x97a465135782148764296a418970586945246798a630312025310,
    color 0x2a3547a908765367495241348a99654877154628891013202a630,
    color 0x2389835a07432995a747166a985a1783574165a85610624041320,
    color 0x648a532754018926a874739a42a8539a758367459510621013620,
    color 0x32788a2a6101832994716a87564a6758959467a24710352056310,
    color 0x97a80213963457822a49807285940568785137a45661351041320,
    color 0x560867728a47a9164524159a7438350673192a86a910231532840,
    color 0x083594a4172903834a7a844956a2768501a285765661321021340,
    color 0x4a85a336720a94293865733726506587251827699810441721a30,
    color 0x2580a467895812944a7396307398a39a758456370412016316520,
    color 0x248337153a6a5984a785478092a4772357815a365601621021340,
    color 0x026925571373681a35484a89564946075a8947568610312742310,
    color 0x938934a562041569456a78268735a876942768a17810231012430,
    color 0x14a578839629543a8467a8475a628576092a76355601321021340,
    color 0x82596746405a9375940156946573872642674189a713021321850,
    color 0x140aa285902486789465972765389456345379a85631721031420,
    color 0xa4094a87609583734a97148264a285760395872a5615321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2320] treecertify1284_2320 (by decide +kernel)

private def treecertify1284_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x53b9a5136ab0a638452480916a4b9085467819567621231042530, (packedPaletteRows 14 0xe8117240a88834422220570c028485c142e089704276403b102d820ec08)) [(0x5b6789637a308572451420869736a0854672459aa912132041530, (packedPaletteRows 13 0x17c00ba405d102e84174109a045d00a2600d28038a04442222043090))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x793584b287265445097318682791497653b48916a501023163420 (packedPaletteRows 14 0x1b010f802ba404d0816500b20228a05c302e121708436405304298114c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x095137a48926a74205a293a7879053a84675956312184043120, color 0x682ba725b96738254a982a97413198b75764307103015315620, color 0x924b78341652927783961564562794379248a04101053653210, color 0x84549731ba289955ba1126572945b7b78a3490b301023723410, exclude, color 0x93468589146750583b1126578745693645b87ba201023723410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x574834b9638b014520b679a83950784659615b781921231052430, (packedPaletteRows 15 0x56021a880f4207a0444c01a4813202a88434302e108d04828095310298208c02)) [(0x3178ab6a503967452490b1b963a08546795467ba7a21231042530, (packedPaletteRows 12 0xbc040d202e810340289802c9022404b140988134240a024cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03269a9475806b6912395a72185a70341759656712453031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0637769358250b341b568471847b9b82630428a3a912991418250, (packedPaletteRows 11 0x6802f008d4802a2035081a810f14058883c40ae1097014)) [(0x0748a7932b1543065a86b3723468b674ab0b568a2912512017530, (packedPaletteRows 15 0x4d2022820740849804ca0124055108b8814c3022121308418240c111a0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x078ab932565015425b84a84a57178ba0ba42349312372078150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a73874152541069516978aba358a97063a95744921624028510, (packedPaletteRows 10 0x2b400f4808a011cc01a4047110b8845c120a0885042)) [(0x0989756b37187b9545346820ab62584675684329b712013243510, (packedPaletteRows 10 0x340078109a4025081a500314078843c40861815048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a854836151644916407397a27503a647532839721826028510, exclude, exclude, exclude, color 0x89557137a06b195460a6476a6a92572746389ab321023823510, exclude, color 0x1855027ba6b4546697382b7a384750745381aa0032116463520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9b66838175980344674212379a04675882a97651701231452630, (packedPaletteRows 12 0xad0056201708158043a402d10268417300b9402c902e404b048)) [(0x8197b8345b5021a946071b627482b7458a9853747a31023423510, (packedPaletteRows 12 0x8c402e101b0103408aa014cc02a404b14068845c409a0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65847a2ab630251605487992a46483756a73b681b013021714320, (packedPaletteRows 10 0x2701054805a042d00a25007240788424212a0855012)) [(0x54836b92752403b97059b1a927506475834b75961781321086320, (packedPaletteRows 12 0xac04250812820940869804ca022404514068844c212a0917024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937816b5052b47658a6549549862368474682731a012031431250, (packedPaletteRows 8 0x7d004e01270047408092044240a1081050)) [(0x03967a244a618565578460a876913728984a7532b512035237160, (packedPaletteRows 9 0x1a004a201d0226601328089012412120883024)), (0x3a84166a709248450945769738525ba785a89731b812031731240, (packedPaletteRows 7 0x1e012a8415410aa042c80a62105084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x53487299508a870694397ab68462ba63b1a7206112053234150, exclude, exclude, exclude, exclude, color 0x75304369057a446b69851284566b78505872384129321013790, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1845a7a632926845239a746873a30576875a38169702114043520,
    color 0x936084134702a96545a87364749a1258761a27896751023123540,
    color 0x7a68243a499275451385768293a94186a65378495001025163420,
    color 0x736865390479a645104258592838a7169928675aa521034142630,
    color 0x31767a95056a734580a421693a8528467a4275969821031462530,
    color 0x67250434989127a58470a3265a69848706936745a912513013420,
    color 0x5a70254298a78946968957a04653671a4617a8320813012412350,
    color 0x640a4772983019a4a889171375659a876973485a8521032632410,
    color 0x2430469538092a868165a778a95a673595a897146713021514320,
    color 0x6498305716a15246198a34a539873865082a36952001224543610,
    color 0x29540a3630a854478a4657a784965728076238199811321026340,
    color 0x856704432170436aa1563a7234659985130a53892912782085160,
    color 0x64899a163275268a452783505897174693a75694a102113043620,
    color 0x7528855324608791a906437234a478539946a7383912116064520,
    color 0x766aa5173905289645974a89a6428576152873169031023123540,
    color 0x7354a997866751453648a98926a1a586765a87412801023143590,
    color 0xa3549628064a57452a8469679a878536035698218912132031540,
    color 0x789a236952946a4516a780a93288471633a468756701025153420,
    color 0x68278293596087450a796494a6275436837854a1a013021451320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2336] treecertify1284_2336 (by decide +kernel)

private def treecertify1284_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x46853723741a6976540a396882167b784a194827a510223013460 (packedPaletteRows 14 0x2f009340259802ca0164807102b8425c112e0481014b64043082d8212c08) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x537388a4526476b75075438465416b899b716a8120213013250, color 0x2951773a441689b844a6767489081a79a73288a310623023140, color 0x3bb846285968b45517934489720571682537a79160223013640, color 0xa1586682471465a0382741ba4624a58676589b7320713032510, color 0x2bb78579a53a15b5309414825b0762383817a89140421324750, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x374597b318678a5b0915a425a19674598a89432b4b10223083710, (packedPaletteRows 18 0xf02058086c025d201e840f40299802c80aa20570c0684254109a04810144610330411810cc02)) [(0x4755372b1867a76b08163482419b9854763a45299b10223043510, (packedPaletteRows 11 0x56081b004f4087a015448222117044a8120405158406c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x012a9796828a58470693a48797204569852a356431316043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a84455397163276b9094b679a56b67b54a36745b51032101a320, (packedPaletteRows 12 0x8d0016022a900f420898044a022481120248840c14260901014)) [(0x286a1846b27249b89709a218543a69783a637654ab10431031720, (packedPaletteRows 9 0x58202c043d1016811712058843c302e0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x7a56432599138b47885744987b81b7501725656230912012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x538aa929a419b3b4730782544656378a99823ba67b10412082310, (packedPaletteRows 13 0xba002c402e0817008b802ba1054442a21030c0684234111a0481014)) [(0x1975a28713378643566487abb1508ba722a6b8455620316042310, (packedPaletteRows 12 0x9a404d101284134109a0154c01e4055120a8841c10920481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01aa7329b7a27b995306b7698970646ba932756441213043210, color 0xb654767386b874954318a2570854677354829a2110223035610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2834459746539263a80756a8724753a481657384ba10621017320, (packedPaletteRows 8 0x9c4045202a211309098422c12060841014)) [(0x4ab36537b6148a8b740947981767a8b9621678355620312012340, (packedPaletteRows 12 0x4d002602228413408aa015cc02e404d12028814c12060881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02a89479ba8136b9a6b74869a8369069b731856312421014320, color 0x645572b796a8a513694b76a204517829a4b57ab110223043560, exclude, exclude, exclude, exclude, color 0x84398728a956593a746275a8093a7514a657956310421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95853ba893187245740a192739a037568ba798436b10224a43510, (packedPaletteRows 10 0xb01138045a402d0086480f110a8420c122e0857012)) [(0xb59a3165a3147245740a19268ba037568a8657b38210224b43510, (packedPaletteRows 12 0x9d005e201f02178047a084cc01a5013202388434301a1203048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x80b6871a528a645945387671573460a37645215320112423a80, exclude, color 0x08479628b693b1a504b9542a4b35a9a9b341656213621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8064b337a254264572395b1354845638057b98649b10712827610, (packedPaletteRows 11 0x46042a880d300a9205c480621150c0a8280c122a0895042)) [(0x283876b909434365ab40261978a906ba864ba28956a1312042310, (packedPaletteRows 9 0x114201a043cc02e500720278903c441e2049024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x483b9a639a79b85257ab6785611758601b25856620312012340, exclude, color 0x45613372ba46a3b3a69b9a73025748a79b5619b710621021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43855723647568691806937182469915478a7924a710223013560,
    color 0x0124a889576a3a7573904556879972068483627a6521413034210,
    color 0x37459779a1625a8661385449a1806a749826439a2810223043710,
    color 0x28a5513894764365679425a4768069378795621a1830112072340,
    color 0x6882543527273674a809428a47931a14937367459a10615015620,
    color 0x35872a6149486378690a9521465965a1852a3196a910342082340,
    color 0x4a830638959146794a7940a164760785a12578365625312012340,
    color 0x7559372a86a71946819a346831203785642a38579610224043510,
    color 0x02439568179aa573298746175688a376074a68255631412024310,
    color 0x58923a377a4564912905418a693076258412869aa610431528730,
    color 0x3928459a267548628703721a57682a47958476358610193031420,
    color 0xa134286947789a43969850248a7465176126593a5605312012340,
    color 0x827654236931a8647a0597a6465a7549849538729a10312012360,
    color 0x1243872a597a86376a4689a875161708595862375604312012340,
    color 0x38466727158a16450a513759782a4856975683949210223043610,
    color 0x2a5984377634a497364952438a9076538927631a6510112028740,
    color 0x1208a37595683746659a2078694809a57298a5745641312042310,
    share 0x477b89133a67b87504b652154a8a04567635a4b85621312024310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2368] treecertify1284_2368 (by decide +kernel)

private def treecertify1284_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x137809498b0ab543985bab9621256b358a06a3955642241012340 (packedPaletteRows 11 0xe080e840d40279803ca01e481111088844440aa1213024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4827a69a49357087a63085615a082157a864256325416012430, exclude, color 0x184897a939a0467b3207a6ba7803b6a99a67556342241012340, color 0x6848a4207b31695722049a83657a9285583a7a3121064574160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26710881793726b49584a9b049b750859b7b95815643321021340 (packedPaletteRows 12 0x2c0416011a900d4206a043500aa22070c0884854142a0295012) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, color 0x3980245a6753ba9170596286b96120877b98156124435012430, color 0x083599624730578b4187a63978978620a46b95642116b021430, color 0x497184a20b8a3b986089775ab483b97aa396b56321142021340, exclude, exclude, exclude, color 0x7530623845749a45708536245848701a87a24ba161223016750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a593735b41056487529807b8b36a07934564b71ba12231012480, (packedPaletteRows 11 0x46022a90154106a014cc026281312088844c408a120d012)) [(0x784049b39a1873a5a3295b4065a843089ba935b15612281012340, (packedPaletteRows 12 0x7c803e201f020f8087c025d201a8111402b94034420a120d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07b27545689763315812907ba82458920b66b9a55643341012340 (packedPaletteRows 16 0xac043d0806820f4087a0114c02e5013240a8841440a6180305098244411220283012) [exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9831b377a85b73a25a04358b91046258a85b96a102713529710, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a746963258a3b9462174096b39a45840a3831953912b81081260 (packedPaletteRows 12 0xbc0415102a8215402498034a01e480910228602c210a088b024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5616537039ba4a75480ab56a75486237b687179214021321450, exclude, color 0x0a57b3725863a46165097836ab986053b319a69712281081270, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x41a876725a0458596a36804aa3947013687973156528215013240,
    color 0x9637867504853985922140673a296508269475a8a612134041530,
    color 0x01879148329a06a45985a1746a758295760728595643321021340,
    color 0x59821a3a61735069a4879024586739a4821975460612035482130,
    color 0x6a8a34594308679a423870951246535849a287349711062521360,
    color 0x2565471a6403a52978469078962a440579aa79648731123031520,
    color 0x685457a3540796319692a0681478a709584349278a21132024560,
    color 0x4850968a34074637586573191697572584094538a321123021460,
    color 0x3865744741a063a6798091527928525694a96a740a12031528630,
    color 0x98634aa7484a276572582179608567998a51a5385609142021340,
    color 0x396907751406251324738362a4849a8276054687471251308a510,
    color 0x7863471754269503493a69a89526a529487a45738a01123021460,
    color 0x385a04257a965783454a19608367a098467796186412231012530,
    color 0xa96437356a14622a4584307991587179865789565602213013240,
    color 0x240738845a192747598931a06594898562436547a012063763210,
    color 0x124a7149a5089334569671a48a9476852702a7685903321621340,
    color 0x56a71784095643264374205848791a06289968a38132113027650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2562] treecertify1284_2562 (by decide +kernel)

private def treecertify1284_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb7a87293b81265549a29a3786259a46a9b5375460510013613420, (packedPaletteRows 15 0x46402f02178087a203d081e8113280a901444822211110228482421060903044)) [(0x6b8251a3491a92978a046378582b34a8739374657910026364120, (packedPaletteRows 14 0xb200d820ba405d102684174105a0444c02a501120218605424160903044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b827479430782a48963908135640a975981764a5625321013420 (packedPaletteRows 10 0x70417480ba2055081a8217402990154481a120d014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x634765a92578a61734a9159a296475a29436804110023523610, color 0x38897ba1698a6915a37604657b1a592956b71600122b3753280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a103762983b67756825b9b739180a5b7487b2a65614436012430, (packedPaletteRows 13 0x13820bc044e01270055420aa040c80822801110b8841c30220885014)) [(0x2a789ab85618039a7305763716960a75941697585634418012430, (packedPaletteRows 17 0x59002c4016020b0085802ba405510268415408aa015ca02224170c0b8485c2106088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03828697b4b89aa71470364593779508a62a95185613451014230, (packedPaletteRows 10 0x1a8045300894014500a2413090b8285c122e0897042)) [(0xb8a3917ab324864598a6455637912876363284170410024623150, (packedPaletteRows 17 0x179007c405e04170117804bc013d2026820b408a9803ca02a405309018421412260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86215a37b764968747a852a24917965235a264890410018523610, (packedPaletteRows 10 0x2e881342039405c502e1817050a8245c112e0849014)) [(0x46b851375874175a064b5378239236187ab764289a10024326150, (packedPaletteRows 10 0x1304058046a045500a26017280a9012c122a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5860a37189496a57365ba2132850347b35862a3012716b27810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5934266221783978a8459367894714a568a641570410023536120,
    color 0x074a85379602a2953928676759848957013897455621143043120,
    color 0x459a853792829469a272638a2a84751a689376540610013413520,
    color 0x53896232677a186a97a178954562954864826a930710043543210,
    color 0x2937089875852a5164a930a72590647984389a176514321013420,
    color 0x62a8372754549a4571a6983a92649376598754130510021613420,
    color 0x74352a89650396534018761a84503481aa8346756521726014320,
    color 0x2a65943772349647017856359688469524762159a810031521430,
    color 0x2735388a966a724869054178928a37651a957643a910024145620,
    color 0xa7638a2547437a9a8512506979648361883126575601245012340,
    share 0x32b97a7489a461657809536864528a9b75396b718610043153240 (packedPaletteRows 0 0x0),
    color 0x8a364a28979784a21752317369247605819485675605361013420,
    color 0x25962789354a92450378a67a9185817643486a51a710023143520,
    color 0x236743579a543a78064931a796858621742651788910024126530,
    color 0x2198893a3a01a596407265186a903764862453795674512042310,
    color 0x320963a40147792817852a8a769a89540916a7835642361013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2624] treecertify1284_2624 (by decide +kernel)

private def treecertify1284_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06146aa495741b84ab572830b389a2873143928a7912065b52160, (packedPaletteRows 13 0x178086a40351016820d408390124420e20530c0a8424c1426088b012)) [(0x06317ba375b6a19354569240b4a9328641a4a39b8912075452170, (packedPaletteRows 9 0x178087a2035081a810330078603c1226048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435287a80b764297657a5063698897a4b13a4658b621123031420, (packedPaletteRows 5 0x18403a100411220483012)) [(0x2a4037b637859269b810765482b94705878435695651126041320, (packedPaletteRows 10 0x2a9007440aa1055042a80470c0b8484c210e0883012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0844a3a9706653a135b72a9b79b540987b54a56221193031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x276085a9472398b5a49a7019526304a8584697515631127031420 (packedPaletteRows 11 0x5e0812880f4208a0134c0124811202b8901c09260291012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0xa083a375937b4b8574160b989456a825684a960121032421530, exclude, exclude, color 0x0926a51879448b587607521b645a723a78425a7132013536410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5ba3b98a9a340745209851738ab084567195b48a6712231012430, (packedPaletteRows 9 0xb808ba405d041e810f10898604c12260885012)) [(0x4851076b0956877427961bb8793368450a364b189b12231032470, (packedPaletteRows 7 0x5600aa804b30059015440aa0845012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x46a65373b851b2850497ab36806457b58a4265b02113242a130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x285047647659976846b170a879410b8493514628b931223031570 (packedPaletteRows 8 0x2c044520268415408a88434212a0907012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0792b1b86a4974a6089638278b7063973a64b56321124043120, color 0xa8059b45428679426a897798614b6980473659810271561a420, exclude, color 0x6a857375934725a49681a3474756909845627b9201132621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x021776528a09345648a9169a72486a790a9468356513325041320,
    color 0x046283a352a0793a954971687529697536a376458611024541320,
    color 0x29075856308a47613948a296465a689418a293179713052412350,
    color 0x8a504734205618a28996a746983659a7473645929711332024510,
    color 0xa5857336037a6428402159698a12478a6783642a9611075425310,
    color 0x2854579706847a49039a678756264a95819642a5a631123031470,
    color 0x36a4560138749a486072598729a2465785897a637912013532410,
    color 0x25957a368a70344832031956a9841647918986247612075415230,
    color 0x216927a874a8563594485a901a689517689756325603312012340,
    color 0x7860673a2915a6a745409387584847095536498a9512213043210,
    color 0x937648352a8054524a196786a73157684482519aa901032621530,
    color 0x8046379aa53947452690813a7985940677418a650812231512430,
    color 0x6a516738963a897a94357145187785460235498aa701223045610,
    color 0x287661429a78354a9451a089a25175698a1798365603324041320,
    color 0x40968730194a94a5675248758a6185760a1687595623312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2688] treecertify1284_2688 (by decide +kernel)

private def treecertify1284_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0xba879a76209a3846290984261768b64b187376455812019b17320 (packedPaletteRows 7 0x5e082f0209420aa0855020e4045048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x83923670ba8497b0a42566b874a1b5687863b56124312012340, color 0x694a8a0b687b97a03879174ab228b9643764587121023423610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1682391690a472b5364a90b578607ab96a4b91385623521041320 (packedPaletteRows 13 0x178201c0825041a805128089205480a62817120a8811c21260909014) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2453845a57b394667b92097881745a7952a14b6130236a12530, color 0x271397a086145a7872065a84082734648523956913519042310, color 0x8a4670746392a5770918a36554a892917482569125031821430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x026a758a483b7697b53025b3a1289103a14538a75612485031420, (packedPaletteRows 10 0x2f010f4802a103ca012480320298905c4212180f084)) [(0x09417438b2a67569b835a0a87b327685b852ba475613421021430, (packedPaletteRows 13 0x17840ac0406012690134406a104d0222804f28068900c40ae1811012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9538647036a454510762965a78249768792481ab712031812430, (packedPaletteRows 6 0x2310158049a040490164047108)) [(0x596a293502894645b068a18a29b3785641458ba37813021413520, (packedPaletteRows 8 0xbc084d04268041240690154482e1217014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x08797a296083b415a6364b5a2a476ba57462956123971014230, color 0x87ba9059a84352059b75974b478361934b728a4121042821350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x368298250b56497b7280b4b5497a0786917b38965614312012340, (packedPaletteRows 13 0x78803c105e022b00934806a044ca01e2205102a84254112a0495014)) [(0x07b812baa60395a62869544791b3967b0643258a5613215042310, (packedPaletteRows 12 0x7a403d081e82094087a015c80aa2811120888454122a0887024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x576937120374a96484265a279a6b8697043a25870610315425310 (packedPaletteRows 13 0x15820bc0245041a404314088884c40a2121708418245c112a0497014) [reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, color 0x6573701a3648763430b58a53272469a7b642aba120521415630, color 0x09a3768b304743b23795a935576180418a27bb6125412012430, exclude, color 0x79437109a34b80867528379559687362b8579b5216012326410, color 0x7813793a46a54439052a2831206538584697a94015714a28710, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x866724930172865a2992837a4932535896037645a710441513620,
    color 0x63837a49970a4228790587314655186a4a2615894910263513270,
    color 0x794018a9345862568aa170a3789805a79913a5786522431031420,
    color 0x364a512389a5274667059195876724058285a1430a10321783460,
    color 0x0872a2631905839695a7481a7866987a037169a25644312012340,
    color 0x972337610894726a8a36525821aa46790468a7590510513423710,
    color 0x674595a62680a1a893032984341878a3947476357012015345620,
    color 0x91a2375964789a83a472684049865617518267395605312012340,
    color 0x42523689893a7565a97a9510564a4713698741620713082142350,
    color 0x95234789742603a965781a83a6912687968147525601435021430,
    color 0x587262a50624974590143aa9378348567457a8168713021613520,
    color 0x183985965713297a4260a8a14566a498773a56295604312024310,
    color 0x4307575026a3a7852968413a768856917629517a9814032124530,
    color 0xa61389387506976870a9544517204a95889435a15621326041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 2816] treecertify1284_2816 (by decide +kernel)

private def treecertify1284_3074 (α : Type) (reject color : Nat → α)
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
    color 0xa86703576462859a14a80374819a748306a376459521521013620,
    color 0x782209a4531630826593947a58a699365a8375464a01714617320,
    color 0x862a459748158306a84039a27952a065938376455321714017620,
    color 0x049a288427530a93462a645767a54716850357695618312012340,
    color 0x39402693409a857a64578a4686591186750a85326521312012340,
    color 0x8432a995a6041a87395678402967945867aa87365612312012340,
    color 0x4056a8261957819a9854749180a2389567237546a0120a4672510,
    color 0xa958231762749065395a31a22647a5a9876465376301041741520,
    color 0x9658935748287106a44017937381a06a97837645a412524025610,
    color 0x23772a9364964a49a5a4768565481185760859325601312012340,
    color 0x60947872563a18a8939a52407419223a947375468012016467310,
    color 0x2485659772a3181379a468108a32957a683367459601421035720,
    color 0x72891328928306894aa501975794a6a4578375464601321571320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3074] treecertify1284_3074 (by decide +kernel)

private def treecertify1284_3080 (α : Type) (reject color : Nat → α)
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
    color 0x984056736a60a9453897a9474a8a7926821758365612321021340,
    color 0x178805298697642a4a0a7931365a64085431a7866552321013420,
    color 0x967720156a341934582076854565a7869a8239748601312942310,
    color 0x94506837709a34a46731a9588a65762802a891576812421021430,
    color 0x637264839550789474a895406247a08219389a37a912516016840,
    color 0x8a92453a27785364654a42798098a617513a87965601312012340,
    color 0x86548a97142a679339569184a5872608513287565604321021340,
    color 0xa9439883764680a1640536a76757842512a475985712023123460,
    color 0x89442839756398a3466795247a518675025a67185601312012340,
    color 0x957453a8308415a43906429768a782653237a6988912019672510,
    color 0x138593727146a88a93246750a8967a35842376595605214042310,
    color 0x9347a279652a8179a24a51305642869178631a791701083653240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3080] treecertify1284_3080 (by decide +kernel)

private def treecertify1284_3088 (α : Type) (reject color : Nat → α)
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
    color 0x149708287a0367a9455938a68358751609a152476532412012430,
    color 0x83a50674a96745a3490a894957897608521758366512312012340,
    color 0x20379846567a43a785615848a698570623167a299a10341521340,
    color 0x49079625a88a5726639a5340a8159379158754360612014314720,
    color 0x7a724568a2354809836719764a5815a1891836755602346012340,
    color 0x763347465859a067829a9812654a893742a319870710152421350,
    color 0xa952805a23725a98643741497a664705883175460710321413520,
    color 0x983287a2642a5315734976675a8395780748561a5601421014320,
    color 0x6760784528506332945a6994751a9745383249a74510112327860,
    color 0x1389736464857a495aa4908745995817621768355602312012340,
    color 0x9407745a02a68328436a9739765856470a7245915613152021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3088] treecertify1284_3088 (by decide +kernel)

private def treecertify1284_3104 (α : Type) (reject color : Nat → α)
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
    color 0x08742a6a53365839a490719548a7940a518a53965621621014320,
    color 0x469918377a530435806752a58610769832674a895812412026410,
    color 0x798057634580942aa346a8233419657819086a572912612017530,
    color 0x8957645a98a460814527a049694a77563315a9281802112723540,
    color 0x528a5684377069419346705a49307624963a5782391281a025810,
    color 0x7692488724129a03356a589a867486597a3459615601321014320,
    color 0x968273427aa783361450867a852a365898564a175601421014320,
    color 0x54805773301a42612683479432687a540a3458917912991068520,
    color 0x534686a5124a7945a30975956a82740687a894616901321713450,
    color 0x23a995871675424568a730a238973a86984536a15701021613420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3104] treecertify1284_3104 (by decide +kernel)

private def treecertify1284_3136 (α : Type) (reject color : Nat → α)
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
    color 0x95a479366714857a3490527125a02754826a8397a810613423610,
    color 0x472850a6289421349a23a9785987a679580764350810113537420,
    color 0x1943762845780a426583a9746a8496175a9378265605213013240,
    color 0x537850798aa463234904276164568471a42761989610352128350,
    color 0x7a382949252406649a35879867535798617563895601421013420,
    color 0x848950594776a2646a1738a376937845024a38190210221513460,
    color 0x6035a87526939634325047a893184657949276a87510112428630,
    color 0x8647a8233947794a42a5969576a176850236a9575601312012340,
    color 0x792a85a63502a98560384717546087a2923487955641613034210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3136] treecertify1284_3136 (by decide +kernel)

private def treecertify1284_3200 (α : Type) (reject color : Nat → α)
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
    color 0x40476937503a249715687a5189a37a56849684932a12021516470,
    color 0x718a53369a6504273962a85754978738143871298901442021350,
    color 0x5a3805366a8794753a946250935067183271863a4812412012750,
    color 0x576178358a703445a94679a29569862352384a516401021321870,
    color 0x6869a437705324a8a980512576a086957531a7864712321016320,
    color 0x94684337a895794a1537462a85453628aa7296186801021523940,
    color 0x465437529a348926168a57a36989a607224a81697801531021430,
    color 0x5983378a75646381143750259a34962787268419a701021429630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 3200] treecertify1284_3200 (by decide +kernel)

private def treecertify1284_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4205263389454a8127389693a709a58787a94167435a01026156420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6146] treecertify1284_6146 (by decide +kernel)

private def treecertify1284_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x16a824673a43789565a98427980895a4517691237a5650312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6148] treecertify1284_6148 (by decide +kernel)

private def treecertify1284_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4758927639a7036a5a56809217856436891a24893168a1042142370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6152] treecertify1284_6152 (by decide +kernel)

private def treecertify1284_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a74419169a23687439567a85a845952708697238a1650321021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6160] treecertify1284_6160 (by decide +kernel)

private def treecertify1284_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x258a39746395490a8450374a6a786178526192a5178601023123540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6176] treecertify1284_6176 (by decide +kernel)

private def treecertify1284_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7138425598469a39a48a697248456717685023a7918650312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6208] treecertify1284_6208 (by decide +kernel)

private def treecertify1284_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa9408365706284364895a31479745a2569187265a19381023125640 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6272] treecertify1284_6272 (by decide +kernel)

private def treecertify1284_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6400] treecertify1284_6400 (by decide +kernel)

private def treecertify1284_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa128a724630687593548970a41689a0a89765793612654312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 6656] treecertify1284_6656 (by decide +kernel)

private def treecertify1284_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa70a824a590465339674296788574a7861506389275561312012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1284, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1284, 7168] treecertify1284_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284 : Classical.choose (branch_form_goal 0 4 [524, 560, 1284]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1284] [2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3136, 3200, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1284] [2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3136, 3200, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2066])).mp certify1284_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2068])).mp certify1284_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2084])).mp certify1284_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2114])).mp certify1284_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2116])).mp certify1284_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2120])).mp certify1284_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2128])).mp certify1284_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2180])).mp certify1284_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2192])).mp certify1284_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2240])).mp certify1284_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2306])).mp certify1284_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2312])).mp certify1284_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2320])).mp certify1284_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2336])).mp certify1284_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2368])).mp certify1284_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2562])).mp certify1284_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2624])).mp certify1284_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2688])).mp certify1284_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 2816])).mp certify1284_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3074])).mp certify1284_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3080])).mp certify1284_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3088])).mp certify1284_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3104])).mp certify1284_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3136])).mp certify1284_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 3200])).mp certify1284_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6146])).mp certify1284_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6148])).mp certify1284_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6152])).mp certify1284_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6160])).mp certify1284_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6176])).mp certify1284_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6208])).mp certify1284_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6272])).mp certify1284_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6400])).mp certify1284_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 6656])).mp certify1284_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1284, 7168])).mp certify1284_7168 ht

private def tree2688 (α : Type) (reject color : Nat → α)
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
    color 0x85729a620a87a693197a23248694a396570375467001541641520,
    color 0x0575631546970384a9674298a3841814a509485a39212160a2570,
    color 0x487059632974685a9107839158a986a704537456a612123023410,
    color 0x5a30851526a39484678175439a79734a026672847901291461250,
    color 0x6457987483a6015608329794812105a897437456a921213034520,
    color 0x08758a5a7938a456283095932411692307a369a74961215012680,
    color 0x48015a6035847a69a583673796226745980567a19812321021430,
    color 0x038a1825360993525641a774a58872354a0479a3a961281071260,
    color 0x684876532a03949683794068179a52571a339265a301214517280,
    color 0xa940917265482a1468365a80357078341a98a7945821326063120,
    color 0x438427539856041a966571758a329736a586597aa701241012940,
    color 0x3140856a8529179706735a745635769801496a42a821382026130,
    color 0x675a29437a35a59819407827864385469729876383012610125a0,
    color 0x9521682836974953834710a268515749a86376457601423051920],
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
    color 0x032829a4579665a7476018897529a708578456395611324041320,
    color 0x853a269327901874a9a360746287a48a519674350910123456120,
    color 0x27053a6738241947985946a0645a9573894867a28a10312526310,
    color 0xa845903726897497a18361146a576508469378a55002123423710,
    color 0x49a327866280975476309529784314a6858936140710125453120,
    color 0x561437369a85965a709541871924076382a79643a302125427610,
    color 0x9a76a05762346a383821508249a45687921864970410341521630,
    color 0x188968971a057456206574a941807a638457623a5632315042310,
    color 0x69a826350a159454878930674795624789a783247510213413260,
    color 0x27a8609159361a4693875230a5469875a3a754890510213472610,
    share 0x68297392734a56149ba68137ba9487065a2514895601572012430 (packedPaletteRows 0 0x0),
    color 0x2702894694a61554684790869a33578615938672a710a32132540,
    color 0x42a458976932673931874a1896770851985a72165602354014230,
    color 0x46388120937a7359078654a56483065899875a615612421021340],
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
    color 0x63a4a8180679849593724558a256974a079246384001213532610,
    color 0x872540a9907a8264590631543a5470381a9347685912126863720,
    color 0x47092583a29675654838a1402a40498a757843169a16123063520,
    color 0x0a74596442a619978a50382873826704989743565613125023410,
    color 0x50206a439a743564a107983567948605284a29156812731912430,
    color 0x6519a673a7099748047385874a0541829359421a4821213053270,
    color 0xa40476908a34719a38615769557a8624026475198912321026430,
    color 0x4905892738a675a6096874695a873509131867955612324041320,
    color 0x45850a67905678748306194334a2761945aa4627a812328921530,
    color 0x3453476515260aa792846a7998486975226a59837801213013540,
    color 0x758a269432a406463995286351467895a2957416a501312017430,
    color 0x3a40a725851627955748a096a0683147964781937812325093120,
    color 0x5623a5184719a79474203648a8679452a35647299801213063510,
    color 0x179aa7856924672821876095a345687a948a61355603231031420],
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
    color 0x07794a345968a98260722368a8534106998465735611257031420,
    color 0x9a52693928560767a84183862a903876a59573467a10124341520,
    color 0x4a65703623879486a158707954a8351961798a639002142325140,
    color 0x96053a56274019a42879486454896735a32897a58a10312526310,
    color 0x29587686039714546a254639a3450786979a8264a710132432810,
    color 0x5484393636a42a96107596a5860415978a9187267802132521430,
    color 0x5a74682679048749416569853032a586731962a89810231531240,
    color 0x5607760315a912a9a8424a81798543670267458187391320245a0,
    color 0x4502382965297a378a7981a67589861705a574368910324164320,
    color 0xa813469332890a47697586289755a6789652784a5601431021430,
    color 0x3703a6588965272495a79449a981460a26a248134615213013850,
    color 0x574a308637165986a9542398a69a2405894257810510231412730,
    color 0x980715383687a5736950486a57054a96823496a75612412024310,
    color 0x788596a93624472a275063a983a46759818594765601231031420],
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
    color 0x6274a913a596455908248a5673871506a95372867001432632140,
    color 0x7a6487849078213545602a23a950891536795a635a12614034820,
    color 0x6493a7a5096a8354208167389647085648a465297412132021530,
    color 0xa7836564095a17593074564a22780946a95347824612813023810,
    color 0x27072486a178936596a094a82309a45784a593675613521014320,
    color 0x083176a683971545108a678a179a430869a458625623492024310,
    color 0x579a40460815a70895623186780a3495724798a36912312523410,
    color 0x04a574218906379458a78579a67a45380a8973525612312024310,
    color 0x5645679830942a89074361a438726a0583972a587812351016240,
    color 0x69472887728605a314596a289a145a36835a16975601327014320,
    color 0x870578455034266327469869a369471809416a75a812315019320,
    color 0x7625848a1a3507399648974a2486359a7a4587615601321014320,
    color 0x18243aa479689547506275981316975a868a57395602314014320,
    color 0x766494192a35374a9870a7598048a379683a95615621821014320],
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
    color 0x1279a49608785180165a69a51048a956235682475643293032410,
    color 0x452690a88375695a38a192972860a456987573467310241641520,
    color 0xa75368378905945a20174645a93716489189647a6902132421830,
    color 0x5838a092631879352a97546454369a780a4572980710162462310,
    color 0x069a65358734768471a05397a48a075961574268a921231082430,
    color 0x45063aa5678454378165782919a45826023987a48910123623a10,
    color 0x943596a714268472605851a76043865796849a238a10312523410,
    color 0x249a1758466a838097527561937a84056a6275349801312527310,
    color 0x8048253a2617756957309a627a8965784a147356a910423163420,
    color 0x2a590834634584a21783609857a36791a7361a844a01254917250,
    color 0x460a95718714a9725624a067920569a4735a48299713213035810,
    color 0x29325a7a869318379457a586243709a5867438515601421014320,
    color 0x9706355a469764301a48a9583687290a525847168a12321015730,
    color 0x1375a68615698a27548091a6748937a56754983a5602412024310],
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
    color 0x09a38349674925248a506578217a0853978569a15631274041320,
    color 0x807456418629679325798a362879a46708347536a910215315420,
    color 0x6547890836a2938135a0742769505a9687a54619a412123037120,
    color 0x256978812a39a9544798656543467508a9836a720510312426310,
    color 0x7904188047a9436295736578238574690a4936515621281031420,
    color 0x2791546790a86435a874a4752482391508a342560910326563170,
    color 0x8536780754a478053491496a36740a95812547869a21321026730,
    color 0xa37465209498a22138575786a89456370436718a0610261531420,
    color 0x2674499a502836a8073916a24175476a198675348910523134520,
    color 0xa435621456087a3929875a857a968a75458472369701312042310,
    color 0x56874a791538a7499a76203a408941a3525841633612312052870,
    color 0x867aa434a5082894651295327437659a8175496a5601231031420,
    color 0x3a79298a6754544682a192783572180696842a970410534162530,
    color 0x134523597aa37681a0567a682694a8357958a3145602421014320],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x61a4934270a355831456871792a8837569a0a283649900124526310 (packedPaletteRows 2 0x1b0103408),
    share 0xa28270358067589689439514a453a270a9345847536931126461720 (packedPaletteRows 1 0x15820),
    share 0x25656303619a3748471739850471a8a47261a827964900125425630 (packedPaletteRows 1 0x5808),
    share 0x028284959690a31917aa761856543480a75945367827a1342562310 (packedPaletteRows 1 0x1810),
    share 0x4297310365a7894a546687387352289450311984a65600126521470 (packedPaletteRows 0 0x0),
    share 0x879390a467a26184565a4302648502975468a354697501123823910 (packedPaletteRows 1 0x11802),
    share 0x97623a554570978598034a6a268404278a6936941274a1123063150 (packedPaletteRows 1 0x13808),
    share 0x4652580730a646a59074152892a530a76948a136489981231731620 (packedPaletteRows 1 0x9808),
    share 0x9460758489517257902164a16a83875460a97a64528a33132026510 (packedPaletteRows 2 0x270113802),
    share 0x566803a34281965a58903257479a234a976038734a9941215017620 (packedPaletteRows 0 0x0),
    share 0x178a9435325690474589a276863a2785716331956a4460214013520 (packedPaletteRows 0 0x0),
    share 0x38780466704a5282697a359466a79725a1405a14392451213013860 (packedPaletteRows 0 0x0),
    share 0x7865a371a34150949682158a359627468a59859427a910231042730 (packedPaletteRows 0 0x0),
    share 0x86727455304769a5668a091392a8a09385429514837431231012560 (packedPaletteRows 0 0x0),
    share 0x526241574978a45398760939a862197a846538a4761a60123031420 (packedPaletteRows 0 0x0),
    share 0x476373a18654776988152495a8939526804a29145a6a40231012730 (packedPaletteRows 0 0x0),
    share 0x7325654643509a879902a788794a0967a15425841764a1312082530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 0 4 [524, 560, 2688]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 2688] tree2688 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1156, 1284, 2688])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1156])).mp certify1156 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1284])).mp certify1284 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2688])).mp certify2688 ht
