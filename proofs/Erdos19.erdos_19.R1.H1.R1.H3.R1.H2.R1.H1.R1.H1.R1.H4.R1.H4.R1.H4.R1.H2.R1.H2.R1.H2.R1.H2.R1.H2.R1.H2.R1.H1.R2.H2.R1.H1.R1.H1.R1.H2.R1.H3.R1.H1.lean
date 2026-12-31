import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1096_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 13,
    shareMany (0x2a94a1b771587906b389048256a308b59982645a6554112024310, (packedPaletteRows 17 0x5820aa1044900e208f09038221b082d6014a80a52042808d240c908b4813a141d088e842)) [(0x2a9943657ba5074863ba0a4b45b180657b1587368723112012340, (packedPaletteRows 20 0x2c4016009a841540239804ca026481320258602c14258412c0265805aa0192110904a4284209210294812))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x28447a36b870a1938595665409b86796738541a103221974320, color 0x76805564463821349a957ba89410a88297a4620102523136450, exclude, exclude, exclude, exclude, color 0x32a67b51644378473925ba870598ba7b98a2659083112026310, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 21,
    shareMany (0xb568778966a92043739a40854694a130987a43284212125015360, (packedPaletteRows 22 0x178017a00bc805e202f0817820bc045e011ea0074205a0144a02a404f12078843c40aa0843024661052a02121148c0)) [(0xa94432768b567290836a40754668a1034785879a8912125015360, (packedPaletteRows 24 0xad0056202b00874209a082d00ae5009202288414409e181709018125b402d8416b0035401a902d281692074845a412d0896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25685974173630985498b754614aa346b93676b011227021350, exclude, exclude, color 0x4b8957b4a3612739179657046a9231582a6956a012124054370, color 0x67b3913069a781964597654b4a20843783b475701122542b360, exclude, exclude, exclude, color 0x48619248b86254036357075467a90b1853b6997312125018340, exclude, color 0x3b5974768ab4638269436455b2129087728b928013124017360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3892504796a8b1a8598a6712b6a754b951256a485602331012430, (packedPaletteRows 16 0x3c801e202f081724008a03c241e0a1704248123c0491a016c20960122c02d4048920)) [(0x6741b28579150349632ba491b2a5b5674b9624878702183035610, (packedPaletteRows 18 0x1b400d820ac041d08265001140288424242e0850d00a60152a0294812a02a4904242291806842)), (0x1733b04a98579847b694b4826a2a6b367a76283b5602118012340, (packedPaletteRows 16 0x2c040e009e8207280a901045026180909098284c11260846c205540128091210a8c0))] [exclude, exclude, color 0x42a13b94357026a4a9768376b67375949687256101552021430, exclude, exclude, color 0x80234170918a67573464952465785a25a7648b9306112528310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25b348469a706a54879378a32a1947969287665101352021430, color 0x1377689384909ab69a464257852a73a38275665205118012340, exclude, color 0x2356184784503296b7927a449a56747ab4589ab102183035210, color 0x546a83b47a501698459a8646ba2576823b651b9101223023540, exclude, exclude, exclude, exclude, color 0x129a87824045a35769784a6465a67893a628565305112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9431284a676820594a670b739867bb0a638972615a12143013240, (packedPaletteRows 17 0x13a009c04454022241110888823c302e088ad0056082b0095480a91044842a40951216850)) [(0x64712b486938205945b7096378a85807535972617a12143013240, (packedPaletteRows 21 0x179006c403602168407402b9804ca02e2817110a8845c412e204ac02b5405a902d4048908b4605a242d0a16842)), (0x0536492b815938a178a4479ab07a6a095b9815232612423035140, (packedPaletteRows 17 0x17802694034901a4053120788424242e0856d00760822a02d480e910248442302d1210850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02754482a899b6769395640657b0a8839652716121413035240, exclude, exclude, exclude, color 0x576104347485692a3905783a7bba068a3652163212143017240, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x768201478467a60b5362095b5a0576839b257ab312443532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x351667329b5b470327a0b785a905a97298416a9412634015230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3462b19377850854975b528036a548067496748bb411213023750, (packedPaletteRows 16 0xac044d081282052021884440925a00cc20a6084ac0295014920a4884a42292094890)) [(0x38a70a70b9b5085446711958366892467505ba37b511223623a80, (packedPaletteRows 13 0x7c002c0225081e501514048905441261814c2096083a42112096890)), (0x2b530139767508547a145b4a16a964607b9874b39413221623750, (packedPaletteRows 13 0x58048a014440820a1101286802b0821821092084881a42212090890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x5166240893987548796243a76a833728745299a015214013560, exclude, color 0x34795701368065469a4a89784aa268702678358113221023690, exclude, exclude, exclude, exclude, color 0x584430167b50754a97865186899276402684917313221023450, exclude, exclude, exclude, color 0x7945307982754ba544308565ba19b782a832928013214b13750, exclude, color 0x9174a85b6086476b1439015a5b8027962657868313221093740, exclude, exclude, exclude, color 0x03628a8a39854296ba78290b53140a833746556415219013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b3549750a972ab43274062ab545673a968a32978a06112916340, (packedPaletteRows 15 0x5f000700574200a085d0096500b20298904c420a1810c0285013a42212056890)) [(0x2a347b5987a68ba568b23450899b7065719753265612613013240, (packedPaletteRows 20 0x2d0055082a8203402498024a0124817110b8825c409e180709088214308118214a8095010244152108890)), (0x2a0469827b595a363a6404957b89b705617b36926b13412512340, (packedPaletteRows 19 0x16200f0415500aa080d009250131209882041416084f02486803b00a16006a0284904244212048890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x196637852a7853249807296456a175785432a5904311204a360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08568317516453a7b7284905a96749058236748a9a23112026310, (packedPaletteRows 15 0x5e082e840941038902c10ae048f014b6802b00ad6010a80b5015a422d2096902)) [(0x23a077809936b53a1675a62b45b5067488b12a956912831b12730, (packedPaletteRows 16 0x2c04049022404910878814c242e089501446805308118048b0045402280a12408902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x24668719a4546397583269ab058764a352497b7102813032510, exclude, color 0x2833872696b59b34b79a4527a8173619b53a765005112012340, exclude, color 0x96815a398763489267545a31506748412876974021532021630, exclude, color 0x187638594675975b330489a75068472498176b9021312426530, exclude, exclude, color 0x647502b44a976715928155a693ab46396b547b8102137032410, color 0x624030379078aa87616759518a96407196a4859421332821430, color 0x45390267835584b7145a7342a9b8a7357a89b9b10232101a840, exclude, exclude, color 0x35aba8614b3075783067594b709548289754a89423112026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59a47124a892039a346b0756a87630478b9563747b12125065310, (packedPaletteRows 16 0x6c021d08268217402198024a02e404312088601410ae024cc20a6013280892104902)) [(0x7b6452a01ab39084834707565b91047b868173a49413226861320, (packedPaletteRows 15 0x16401f0117500ba085d00aa5007240a680330829600aa4055015248292114904)), (0x2641693048a753a4a95b0856b784810673a197845013225761320, (packedPaletteRows 17 0x5900bc044d402a840d40289404c5026221310898823c30120488c20a6015a90194046920))] [exclude, exclude, exclude, exclude, color 0x5433961497a14769a08561792439578256734ba016228028310, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x473b6a9459205389726850b3950279b68b74965114631021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18236075498278647aa0697545659b0387895342ba34112029310, (packedPaletteRows 15 0xe40228415410994054242a0a0b024a80a5404898416c10b60132809d210e904)) [(0x0a5b278136537027ba5972b88494a5980936ab411613241045320, (packedPaletteRows 17 0x17a00aa084d009a501724099013c421e208f10268482c04a1a016c2096082b00a16010902)), (0x0a634815716250729ab9745658967395045386729b34112024310, (packedPaletteRows 16 0xae0045402a821540288a04448222211104b8485c141a0497014b8091308294054920))] [exclude, exclude, exclude, color 0x395a91b37485a5a2726574650796b46ba7239b1023112069350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x518a2446b4667ab249157ab5738a503672a5880012331532640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a40ab584672056997ba128057857784a56574896b11332921430, (packedPaletteRows 16 0x3c404e082a8215402b9805c50262417110b8845c411218050429812230809820ca80)) [(0x897493baa3b205696a27128057b650b9a565a6897511332021430, (packedPaletteRows 14 0x1340118808c10460223008d4205a0124c0125009240490154240a0848c20))] [color 0x806534843626964a9128057a9b9ba486b24897a011332921430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078543b7240697a5812805768aa97846426a956911332a21430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42ab38b9926350a478430654896951657519a6b2ab03112812340, (packedPaletteRows 19 0x26801f04098082a803d08028217280590144501e241110888811c10a9840cc1076013aa0154806a02)) [(0x19a286baa747439bb9430b7486458387a83697a25602116012340, (packedPaletteRows 12 0x2d000e00a6821140229803c901a2401050b81253080d804ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x14768b9a65034573587b548928564774326b989202113032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab2a394b87179b693686270484847029794b63a5613216024310, (packedPaletteRows 12 0xaa8055080e600520218605c2415840ac1056012aa015480aa02)) [(0x1b3907a6a9b458968a7324058b5380a566742b390622114542310, (packedPaletteRows 14 0x2f80038808a1035009e601528078a044481e220f104a8485aa001480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x287a6389870a5a39704a9164350987796453856114226024310, exclude, exclude, exclude, color 0x2b3907868784a39a72609a747ab0989386a2b56113642021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182a437b5b6063a47348268b4569a486569a8524b803112025310, (packedPaletteRows 13 0x38807c102ca026208710208223c09260284c2096013aa01d480ea02)) [(0x47653a54b76308748ba604856a818065721873969523112012340, (packedPaletteRows 14 0x1304098087a101500aa600b280590154502a2095102b8605c24258412a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x649388a8a45174645967a7b90278652376b91b7103221023840, exclude, exclude, color 0x4ab76517540892a390782197980475829547156331662021430, exclude, exclude, exclude, color 0x866a493a742095634868795872085613287ba5b013421721340, exclude, color 0x196439a7079b232b4546a4568675a9736a942ab203112056310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26498a3585106ab9451370a8b723085695a839247912124043610, (packedPaletteRows 11 0x5e021aa00d402a8845441160256c10a6015aa0194816a02)) [(0x21a7ba83b685069a4638501b95607b85983b97166913221053a20, (packedPaletteRows 14 0xb1009420a9803ca0164815104a8812c10920488c10460122a0114808a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x59789b37866b9451309a5a28307864ba376282b012125a53710, color 0x20797549866b7014615937453986b9504165ba0313221b23670, exclude, exclude, exclude, exclude, color 0x788959ba2664a09463ab13a71067589ba3486b6013224183920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32904583b759638a49620487456781b391638725a106112725340, (packedPaletteRows 15 0x5e2016a005420b9404c901620930c0b8484c109e0494c20b6084b00915016a02)) [(0x9b37415b3152398b6a029476456569738a7268456804112025310, (packedPaletteRows 15 0x4e802704138089c0145082e821540279805480aa0841014a80953040d8054a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa64582363542075646a913907878b07a984987a5b912123013a60, (packedPaletteRows 9 0x158806a0844c0122405042180a23402d8416c10)) [(0x29850a368344672564a8396ba0ab51098b4b47957512123013860, (packedPaletteRows 11 0x1602268417402894024502e0843024180a1c049d840ec10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x73948766345281a8594035782aa604915a96820012123513670, exclude, exclude, exclude, exclude, exclude, color 0x69556724437068a47a0315818904a26737496b7211523031450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a63754437ab6187279b650b188401ba2561a745622335014230, (packedPaletteRows 9 0x178089a800d082680550c088223c05218416c10)) [(0x139a98b4635034267542809ab4a5078467a2b1958571532021730, (packedPaletteRows 13 0x38101c04250426600d28098904c4226208d0c048095b40198414c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4b5038671074569ab3691a8b7a28594082349659516223023410, (packedPaletteRows 8 0x4e0056102b009580289011c242d8216c02)) [(0x58441b57709b2ab3a6a0695367a9a0647329647b2612123035410, (packedPaletteRows 15 0x470017010b8045c0145402284114103a01249006240311098125404ada006c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x05836ab47a3179886a1794257908ab9a4b76265212146042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x459b14819362749a8263b95027a0568477b34592a202113735410, (packedPaletteRows 8 0x8c40350422501724068484c091a0250c20)) [(0x249b3a5a990658a36907524a658180756812a6397643112012340, (packedPaletteRows 12 0x2c40250822804b280b9204480a6089502488095b081d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02679841a853547a7602b9abb890a484a763556133715042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x56048b9a2873a65493a6425790b64170856732b8a013712812340 (packedPaletteRows 10 0x17400b8809c102e0212820714088904442060893024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x08a4832a2b764057b21a7385b6935a4037a1665147251013420, color 0xa09538b5934b7389724589057a7108561b957b0423112712340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06359384246a1967b89a45807ab17085656182378923512a12340 (packedPaletteRows 12 0xd005e081a841311078844c412620550c0482854112a0857024) [reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x13609a7828b569b73789054609b75483b479565423112024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b7a39a886b5360a6510725947b056748a86571b9b12831012630 (packedPaletteRows 7 0x16800b01058023a803ca00e2115012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x20938a164395b7ab7540b652587b708496a5b3477543112826310 (packedPaletteRows 12 0x1c4016080b00554206a014cc026500d20288904444222055024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x38744528a655127327a689612a92a1a9857763456304003109421,
    color 0x2438a28496703a5489764057895a9075675a63826713112012340,
    color 0x654209382a9a85479687837650570a152341729a5714213013480,
    color 0x59a22569947786036387738447a16894581354263a02113015270,
    color 0x3a955378a94046985470916546a28076482476136711223023850,
    color 0x794810a6a1598397830a64856453590a7832a7695624112024310,
    color 0x49a70268670954368a28a7539546a985083521695412113032670,
    color 0x43927584a51639256867823aa8916403979136453a05217017420,
    color 0xa492372a440516765a38605a874056847639a5745911223083120,
    color 0x58472382aa3497394624859096a7108561a598676503112712340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1156 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 1156] treecertify1096_1156 (by decide +kernel)

private def treecertify1096_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x30882a70b57a10b966a1b5b6279682b659a704657912331512a30, (packedPaletteRows 20 0x3c801e2022501124049012410919008c20460222c0115008a4044a0224811210890444602221110888824)) [(0x29b058343948607a2a7895a07b14bba0719544657812332154930, (packedPaletteRows 21 0xd8402c102d041a2811110188444411a1817084682834112e048cc806610330125500c9206484324119108c824)), (0x3a85796425b88a109b47809a47697104576ab4657b12332012830, (packedPaletteRows 16 0x3c8016202a900340499804c482620850908822241086048ac80860252901924148c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa1827093759b34a7893ab3a20825058a9746556612651012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2aa319595b83098a7408645b6a842036974b26b513421021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35681056473968a9b7948983141b7274836a2b75ba01225025690, (packedPaletteRows 20 0x3d0026200f04078083c012d20268209280890104501a180d042a809332011840ea8015202280ad2110842)) [(0x749988a4b187056945b371a53836b6b357824537a301221021490, (packedPaletteRows 20 0x7e003e020b00494204a024ca002281110868825c302e120d08468124b20258414b008501525029240c908)), (0x256130598436a18373946674ab97b487b617ab45b801225025130, (packedPaletteRows 14 0xb004b480194054901e4041140884854111a0252c2045405280ad21028c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x38542a0867418743b9766581a779b5a22456756011236021430, exclude, exclude, exclude, exclude, exclude, color 0x173686482a305784a46741949358a7629a23637201251051840, color 0x4986207857971856a6248a056405624737496a9132351032780, exclude, exclude, exclude, exclude, color 0x75b98a172058946a9798ab6b252ab9784673183102156062750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0683745a134682167b2724a3909a87908a6a92575611384024130, (packedPaletteRows 19 0x35081e8097120988444108a0296c80b6082ac02d5016a4095015a5015220a908b4605a242d0a12842)) [(0x2b59007a587114b3976b89a430465a094853a857631122342a1b0, (packedPaletteRows 16 0xbe001600ae901141059404c80a2221508486404b041d6016a4074a032422d1208842)), (0x7356a9b82875a0971b6a139065864085467547384911223038a20, (packedPaletteRows 18 0xb100f8083a1034c01a405312098844c412a1815044a8215ac0295008a02b4a05a44192108842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x75a8538763812405a64046746b0754682b67a94111332028530, exclude, color 0x26a31048b56487935410865b5a92580a86524a9133124026310, exclude, exclude, exclude, exclude, exclude, color 0x759680582793b63681649304a708645794785b5213123019820, exclude, color 0x2040375b634a855b9639480456980ab58b76a78111223623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284169b075b8078459a7409126b7a3804a5b7a456a12332532890, (packedPaletteRows 14 0xf008f4808a104cc006501520298a02c48262115012461032c0195016910)) [(0x7689a510869b389523740928ab4561ba73056a65b023112526380, (packedPaletteRows 18 0x1f400f8807c08260202820724099010c21119010c2046082301296008a8044905a41111208884)), (0x257a4309789390b66938b6072a45681ba57491b80a32112812360, (packedPaletteRows 16 0xbc082d0816820f280a90124420e209709088223b08198216c04458022a0152100904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x7a236194418570a85670786546084376a59846a235112024310, exclude, exclude, color 0xa75638b42b75797650829545464190683718b2936311201b350, exclude, exclude, color 0x2164350b9a607846a494056586a074358979b97312312512a60, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07638291a9b9a084b83a96b24546816ba02487536a112042390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x893310b46459185aa58679a836ba926a894426755601225024130, (packedPaletteRows 17 0xf8108c0446009e82073003920044406180f090780a23200d840eb0015403a482d220e908)) [(0x1048372a27a6a453697496504845636958758762ba03112912340, (packedPaletteRows 22 0x70045480898044a016404f14078844c24260a1504238124c04ad9016c20b6085ac02d5016a02b4905a442d2116890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27954a538573184613903a6979a48745879a446101226025130, exclude, exclude, color 0x97325074198b957ab68068453546465b684a787122113034290, exclude, exclude, color 0x63871065b7805769583a519254ab897097b36ba122123038750, exclude, exclude, exclude, exclude, exclude, color 0x3a248b548b60827b764a087355160a8b7291665163413013240, exclude, color 0x1a360799b345b4a45430862b56ab356972a6569201912523740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3789b0466147a389896b139bb732a978b46425675601221021430, (packedPaletteRows 18 0xf10078207a1054901240551400882543012084ac8056102b0111600aa0254902a4215208a884)) [(0x1947a0583b64ab4563ba8371b83275ba946426755601221021430, (packedPaletteRows 19 0x4f002690134208a081ca01a2401104386044242a085101488093b01156012a8095012a4815210e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39a6b7899735a082763024ab56085746a276986111382029730, exclude, exclude, exclude, color 0x768940789420a81a624176ab439576803a894b1221331037820, color 0x2795b3816343a7597b56a456605a743b8a6b5a80112210b6320, exclude, exclude, exclude, exclude, exclude, color 0x158907495047383644361a65b278695067b829a351271021830, color 0x399ba7451b37a8468ab18378a940897642765b6201321021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075433855b98a764b927a2803916496b087278546411362021530, (packedPaletteRows 18 0x2f040f480aa084d010e2415110988244302a1205042a80a5404958414a40b5015250252410908)) [(0x37b8a489b4617409629390653256708654724768a911312028430, (packedPaletteRows 16 0x3d002e021e900f42089405c302e1213014980913082d8214b00a5202a80952210908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x853726a47667803298b904851a069472a49b61b31123b02a730, exclude, exclude, color 0x283a96b9640376b93782039379078645ba62414411512028630, color 0x5396637765a4103182440b5a7b290782a6ab997211534026130, color 0x35250a88a99b5a78620794816479504a98a2b64411332021530, exclude, color 0x6a9a2249308968437138057976078496756a958411223031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x940531282a43604b75690875b8684503ab6ab6846a13221b51320, (packedPaletteRows 16 0x9e004e8027080f8209c044e0127004942059015c4222108f024a8093b011d480ea02)) [(0x874491383a7523096ab70856a6420698437b56749712125068310, (packedPaletteRows 20 0x8c0446008e900330049405c80862415108586014212e085701246105ac02d4812a02b4a052482d2116904)), (0x36957203834a4897967808654b71854903775964ba1122a051320, (packedPaletteRows 10 0xb20078403c0135201a8095140a86054142a0856908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x45975242b613b08983707656b806745886374a7311221056320, exclude, color 0x546b749a83298757351769b5102b6395625a48a013124024370, exclude, exclude, exclude, color 0x0843457b7676a3a516b8056928a03b6772584ab113224024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a328104875678794a925630b570785492a3a6585619213023410, (packedPaletteRows 15 0x5e0213005548029010c4226120d044b6105b042d8096b00a5015a482d2216904)) [(0x649a7182974086b28930542785724a085795a6487b13213053610, (packedPaletteRows 14 0x1b800d8203c0836011284153009940549016405712018841c242e048ea02)), (0x4932810a869b6779b5a27630659075ba8293a59b5618213023410, (packedPaletteRows 14 0x138009a004c802608130089802aa085c900a4043108884854142d8416904))] [exclude, color 0x38a784aa76b5064582067895072648a59527a16211331052430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x714a904372087b59835466814289a5709ab488b213213053710, exclude, color 0x415823b3b759765b038676912a7948b5786b256014213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x178699b82940437a37a42a4876456a3698bb3a895602112012340, (packedPaletteRows 10 0x7004f404894034808e241310808285c10ad9016c20)) [(0x19a3729642b784a3a9b8026485456b87659836b75605112012340, (packedPaletteRows 13 0x38029a401cc022404f140082854092e0288c80b61053042d5010a40)), (0x2b4380773a6690585a28806452456a043699647a1713112524380, (packedPaletteRows 14 0x2f80058027a405d0822821740499013c241e109504458125aa0254816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a978354ba604b3ba347498456368a958367216015112025340, exclude, exclude, exclude, color 0x28464b1a5986b937a01386aa937945625ba4965301251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063388a258779561b473a2596054a109867976381612412042350, (packedPaletteRows 18 0x2f0417420aa081ca026404f140889054242a0a17024480a54048d9016c1036025aa0254816a02)) [(0x4a0b9106178783693ab795482052389ab678724b0623114542310, (packedPaletteRows 13 0x17a004c103520268205404b98034a01e480d09098095b0801808ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1a725373983ab9549864ba8b803b24a59846256025119042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28994a66a3505894b3784697784314b76a81673a5702112012390, (packedPaletteRows 15 0x16202f0411480ba1054c02a280f10838820411120254c80961052a02d4808a02)) [(0x28a6437a97b735485b38b52a45601953678173b99602112012340, (packedPaletteRows 12 0x8e005d041a500d202a8423c14020897014a6105301115010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x673517845602857ba3814b842546a987a743b4a102123036510, exclude, exclude, color 0x124937836b25956789876a7608b457917b68265401332021430, exclude, exclude, color 0x18973862b3860757a492749456b59486546b8a9002112512370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b45208195725674466895208a4307689249341ba612331038750, (packedPaletteRows 11 0x5f001f0043480ba105d0126404309068094304255016a40)) [(0x0577584138924a674669304592ab649205a3a697ab12123053810, (packedPaletteRows 15 0x5d011e600328088a04441061217084b8225c092e0290c8096083b0121480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x74b508567a8726330a68b2a482159047a3745b4112623035160, exclude, exclude, exclude, color 0x344b086ab389a61782750b6420a54398982b4a7113261024360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a378933ab52a9b95a0287454566495873a8793b5604112024310, (packedPaletteRows 14 0x710178206a023ca02e2413110988434211a0885042681204052d9004c10)) [(0x19763a438577542b6586b7a945609a8b6355a8b4b203112018370, (packedPaletteRows 17 0x98081c020e00a690054208a0854c01a500d202289054420e180101486402308118094a02))] [exclude, color 0x4365169787267a40b5834a572a954687734a9b81021230a3610, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x15287a46a7b2786a964589b8034b86a78467265303112024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6a859a6317a0375b842717609275320546a98465b921931021430 (packedPaletteRows 13 0xd8206c041d202a841541099802ca0222409042864023082d8216c04) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x51a934347b975b74a209861625a8b024574657b012339512430, exclude, exclude, color 0x78940a82670958364a321794aa57a6917017556332482012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197603a75a8a8b3ab98b3710b862045678a427565641221021430, (packedPaletteRows 9 0x13c009a404504268097108a821440495900ec20)) [(0x19760397968a633a8b8b3a10b8720b84967427565641221021430, (packedPaletteRows 11 0x4d0826820f0c0882854112a085101256402b0815820ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2488099aa4bb7366197807ab0b6a47933476556131228031420, color 0x056395381576247387420b487180a45687b394b291213068520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1549804ab68571b7322a9370739067a3954457363921218064520, (packedPaletteRows 12 0xbc100e0207008b48069204c80a22411110a8605c0929820cc04)) [(0x1a95078956894b34822379807a58046179545736b621213035420, (packedPaletteRows 12 0x1c200e022a9007420aa0855011a480920268605b080d8216c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8676a50598432a510942793a5403769a495387a211268491520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85673a236b036917480589172959b705a636358a4a12128075610, (packedPaletteRows 15 0x46202a9013404a9405c901e405714038901c422e1817050b8214c09118416c04)) [(0x034657b54289469687137890a968a902b4545736b212123035410, (packedPaletteRows 11 0x3e200e841312058843c3006120f084b64033081d8214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0387582727a9494a895a0a614a9013783196765124835031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a379248325609377a98286045156056837b981a5617412012340 (packedPaletteRows 10 0x1304178028a4034900e405311098844c411a0845012) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x2b96b445a7073a9a3b907211a39064757415856312662012430, color 0x3629a018975186245456730a917259688647907203413543210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07613841968479a3b3a980a69a6a597b06124a895621552021430 (packedPaletteRows 12 0xbc103d201e840730069015c480e2207108486024110a0851014) [reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a9a25772431748546b3506986939b4a05754b616b13221013420 (packedPaletteRows 8 0x8c043d202a821328059015c442e1217050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8743a262b907b535b90924a6615179063abba9175643a12012340 (packedPaletteRows 13 0x11a008c8046102304118108c04460123004f4201a0254c01248130c0) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x43a970835870634224956273988a9576149806549812112067530,
    color 0x95862371234473863176a94081549647583689a57a01221059620,
    color 0x40750813a69540679754637981529a7486082695a613223823410,
    color 0x5637854183964835914687a173a427960532a594a901221027580,
    color 0x0478a36463567458643a579059892807154259a88011223a23160,
    color 0x8763920a5247a3794526a495546316879a018a474a03112916350,
    color 0x355649867719638a731395406479241586728456a700220124831,
    color 0x65a9678341703a534781749546832a56980243869a01221826370,
    color 0x4790571566947886343582901a6036a419754736a821218035420,
    color 0x345101a25628932958879260456738a9564a67459803112647310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 1282] treecertify1096_1282 (by decide +kernel)

private def treecertify1096_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7635849a361b809b7a471085469a6258437b57831b10221425360, (packedPaletteRows 13 0xf9007c0416011a8417402394024421220550246540029025240a884)) [(0x5ab39975736a607191a5b08645b4a2814378943a4610226128350, (packedPaletteRows 19 0x2e201701058047a4055040e481120298904c4426211110268211b2001480e92044841a30211094824)), (0x2384a679965b13048a51307546b487ba568845a95010221617320, (packedPaletteRows 17 0x59002c401d202a8407402890134421a2053090784243081d6006a4074841a300d0892824))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x21435b6567b4a373840584768a872596a682b9b013221016340, exclude, exclude, exclude, exclude, exclude, color 0x25619a3b6a9734602b53976457b573814b37998012124017360, exclude, exclude, color 0x312a04639587a873875a0754678946386348559210421621370, color 0x485102745ab698a77b46654a893682179238b62010125715340, exclude, exclude, color 0x47398b2ab54075578934086a940598478b5346a111223073520, exclude, exclude, exclude, exclude, color 0x58b7478237a269b6a406547a86106438453a86a312125015370, exclude, exclude, exclude, color 0x24634572839406b538086459a2103b978759268715126017340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x178a304987526543b394823b69ba69487429b5785602115012430, (packedPaletteRows 16 0xbc040e009e8215300894034902a4041140984234111a0856c2035405a80a921168c0)) [(0x13a29847a863075a4754695326b396589428659a560211a012430, (packedPaletteRows 24 0xbc040e008e8413410898024808228111208888444226120f024b64053082d8048b0085405a902d4056940b4905a409d180e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x4381b207827335949713259a58657879b461856014662012430, exclude, exclude, color 0x9a7053124860758a644973676a5a87235964a68120213493510, color 0x43aa95683570759158739874376826892486a60110224124530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a459138369508646495058173977a9876a39a8164221021450, exclude, exclude, color 0xa647016353829464b5758612b3b75852a876b8510473102a430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b569382a37414a7946597a056729860b2a976515614335012430, (packedPaletteRows 19 0x5f002e90174202a010c90221091044880a1404a16016a80b5205a80a1281091084844240ad1808842)) [(0x0b238ab2934b49a862851590827a6650781654b35643561013420, (packedPaletteRows 23 0x3e022e8403410994024902a241511078845440a6108305026400b009d600ea8075203a809d2816910b4843a409d1802842)), (0x094b9287678a4b8a33561a70b68247208a361b725613146012340, (packedPaletteRows 20 0x9a404d0826821340229802430119014c1055802aa0154806a0254a02a4415210a90254602a24150a0a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x4380597169730764a68739a858a325842594656110226423170, exclude, exclude, exclude, color 0x82651398ba307649a910578956752662895344a130124725310, exclude, exclude, exclude, exclude, exclude, color 0x69784191527308748403569a87546739526480b220113635210, color 0x967574626343075858b834059b28074b853264a112123016790, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85a1770965830864461a9348a5b9424179039a57ab13226023180, (packedPaletteRows 13 0x118208c0416011a900b42019803c481e210d0909828330815500a884)) [(0x56a94b6a139207544759327086ab4705824245398911213073560, (packedPaletteRows 17 0xd4806a101d042e6013240b8a05c482e22051023640430829820cb0064901244192110890)), (0x798b530813a2076446b22a7485597a2689065a938b11213053670, (packedPaletteRows 16 0x7c4026082690094209a083500ae6017280b9203480aa088902428091b20198408910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x96825a68376075472ab3097861b9789a85932ba511213023560, exclude, color 0x68442375396707b191076859ab09768456849a8212331014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b692017ab85248768795a049345671a819385a78702113a352b0, (packedPaletteRows 18 0xf0409808ba102d04026013240286014109a048b01446402308198208c0225401280912216890)) [(0x0154834792a68b04278b6b4537b987560a3756285612613013240, (packedPaletteRows 21 0x158029a400d00a65015202a881443026120f084a8215404a9900ac20b6081b00a96004a8044905244112116890)), (0x15a0327a9246a843b9757608a545667493867b928403112916350, (packedPaletteRows 19 0x5e0807004b480ba1004c00a280512078285410ae0484c80a6105b04218056a8094903a422d2056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3a124768a451ba3589b02b874692a57b6398a65403518012340, color 0x1273584a9579673ba826b285468675736852a620031120153b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1729a07b3456a397b86a24594568ba65763974ba5603112024310, (packedPaletteRows 14 0x2740039001c403d08221091044880a1404898404c0245403a481d2108884)) [(0x128b2039846361724976798a9a2359a16a7365415604557013420, (packedPaletteRows 23 0xf002f40038082a1015042a805730089405c902a405510288603c24221087014b6404308218048a80b4901a422d204a884)), (0x12b43a08b46736b897a308796a978396b893a6745624112024310, (packedPaletteRows 18 0x720038802a101500ae5015140a888040515900ac2056012ac015500aa0254902a4215204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x27843a981a79b83ab1554b94094a27379a45265103285024310, exclude, color 0x3a20a746158576446983a2657892a549358a785100123923410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7802613345687ba679ba53b5a5692326389a789100217523610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a958137379850464a26701a89b496b9497618a20610332421530, (packedPaletteRows 19 0x16102f011548059802ca0164043108782844111a0296c20b6085b00ad6016a0254a05a482d2216902)) [(0x39ba8849ba7603b9156349713a7a625765246a7b0610224124530, (packedPaletteRows 18 0xf80078089a102d00ae500b20288a0444822220f1085881343012120ac207608029021404a920))] [exclude, color 0x8ab2305398406a595786954a8579601687932ba213114062350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x378094ba48a7b15634ba13087a257652ba68706610324124530, exclude, exclude, exclude, color 0x2a584373bab50a479250972641974ba751b9406110332421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x576a337b6b44081ab91a08651a492835728375648410226527310, (packedPaletteRows 15 0x5e0817010f480a9011c48261089044b8124c05198416b0005204a481d2110902)) [(0x846159046a32473853810765a283750987a38594b912126076310, (packedPaletteRows 16 0x4a402508266013110988414300a0856c2066015ac02d4814a02b4a05a482d2114902)), (0x6b59a248847184ab398707567b9539748a765b944010226165320, (packedPaletteRows 14 0xb200d8203a105d042a804314038902c21020a0304418215404a58408908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a5873534a09276582627489687a51962965a60110334124530, exclude, exclude, exclude, exclude, exclude, color 0x7a4b26495a094583107584571375968ab9314b9310228187320, color 0x51970656706b5b27a9b8a6a93478508354192a8212331031560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a64b395b7a08687ba20843574b68472912368479a11213023650, (packedPaletteRows 20 0x5e001e4017040b808aa08550082280f108b848342102088d02466101b00a56004a0274900244252112902)) [(0x536a09346ab086ba47189b757ba42976a27865438910223523610, (packedPaletteRows 23 0x2e081701098043a405d08068213300a9205480a6281312018884c4226204908408285c09120288c20760122c01d4050910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x974a34159ba07b71908a5156827ba92ba956760310223523410, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a3014666a78a5202984598a375861468593779210234134620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36228769a1759086b495107482479854729a85460610331421530, (packedPaletteRows 15 0x1e202f040d420aa014ca00a404f12058605410a20495012a6405b04295012a40)) [(0x498ba65a95375031137a30a78987952b6912b7a40610224124530, (packedPaletteRows 16 0x4e005e801310074109a0134c02e480d120688834421e181508478222c090d8412a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0429355491b67891667348036715687978b95a8210524734120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4739675692a47ba391095835b2a39b5774b5606210621531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a74078b32a95b6468b9824a905398a572a96b850640112512340, (packedPaletteRows 19 0x5e200700838026a1045041e601324078a03c480a2057090b8421c110e0486c8076103b008d5016a40)) [(0x0b9483ba51313658945a6a20b927b2034823a9b55616415042310, (packedPaletteRows 20 0x7c0255202e841140249014440aa180d09078423c111e048f01468093b201d840ec1076013aa01d4804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x986a38419634098b74a52a7520765878a24566a023114752310, exclude, exclude, exclude, exclude, color 0x276537a904683b319493071a60b9a557b462a9b112523057610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2047314915bb795839788b72456ab40595a287346803112a24310, (packedPaletteRows 17 0x58209a404504164057140a84254112e0855024880a2c0499900cc2066011aa019480ca02)) [(0x2679374365a0b528b8255b76456a1b76814a7832890311201a350, (packedPaletteRows 15 0x16202b008d40299804ca026481320278903c4202089501476102300995016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26074a6a35a01b84585b6786b57461317685459130223413a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x835a66323750a981469047867491b97535987a41b710228143520, (packedPaletteRows 12 0x2c404d040e80552800920344216204b04248124b0099500ca02)) [(0xa34705829868b9a746035614b6967a15818743699510223143720, (packedPaletteRows 15 0x57002b4005880ac0856022b004748059802c5016210b10208282409259000a40))] [exclude, exclude, exclude, exclude, color 0x01987554bab508146a4678ba267a5b325794867310223423510, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x23658768a4b3602a409b65874b509481b84a397112123035a60, exclude, exclude, exclude, exclude, exclude, color 0x9607784a7b256a958941062913875684596b7a0310824154320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x293687b1967a93b78a0a284b4563ba86984a39265604112024310, (packedPaletteRows 12 0x1c40160826840d24078883c421e2047024080a1b08215008a02)) [(0x19883547465273695706a825456ba96473726a94a20311201b350, (packedPaletteRows 15 0xe0107004f4809a0844a0224811202b8420405119010c20b6083b00ad5016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0484752aa83397567a0851279a6742835769456213615042310, color 0x16537462baab83985b892564560749ba468378a203112012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a853461a74b5703735890475a6750b94a84b9838911223021b50, (packedPaletteRows 13 0xd8082c024d042a8057240b8a05c30061213050781233200d840cc10)) [(0x6945057b2342863973a810846aab68a501b479b33712123014560, (packedPaletteRows 11 0x37001b04174809a104d042e500b240a88444210a084f024))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8b761364356a8a98b5a03717b52450696379b900112235276a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069a9243ba5407b47a2ab54685617685071268595633112012340, (packedPaletteRows 14 0x23010d42099803c80a6281312098843c408a121702478094320118410c10)) [(0x0a2b2857396472148a3970588799a8071651839a5614523013420, (packedPaletteRows 16 0xaa401d041a805730079405c808a210d10248602410a6048d01236405b082d8216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x047538669b4708a5377a645319582a64023849519611223021870 (packedPaletteRows 15 0x5e10129015420b9205c502a24170c078485c142e089704288122b08298216c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, color 0x0b977845b633a79615890245a3b9579835b7256122146042310, color 0x9b05212a7064861484873b93568761b5a7956a6130224573120, color 0x2554873776904a986a56394a60587217a29588b011243621740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b2823a92a49056537407a867890978b29764b355635116042310, (packedPaletteRows 16 0xbe000e202e9009410a92044809a240510828811c212a0895042480a4c04a99004c02)) [(0x19447826703a89387629804b674a0b697ba2897656b3112012340, (packedPaletteRows 12 0x1c020e00ae8049240288844212a04950145640230815820ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x066838b55796445415970b5772986329374189a130221413650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x294814367ba05b74793a80ab16536a68347b78a33a10221621450 (packedPaletteRows 8 0x2c024d201e841141009202480962111050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa9b7605348a059468357497a78a19576021768355623112012340 (packedPaletteRows 15 0x5e802b0415804ac014d20268413402b9801ca02e4817202688834420a2051024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a498769b282830739147b59ba2653b70738b5165614621014320 (packedPaletteRows 11 0x1610269015410aa0124a0124047120888844421a108d024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b48a463791b04638b2549867a8176850896523b5623512012340 (packedPaletteRows 10 0x2a6007280992054502a241511078845440a61813044) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6349273a28580714784506581935a543617764539a10228163420,
    color 0x18865472a43374a693a6427089a185176796a2856503512012340,
    color 0x46709242a3537814a3860853165658a17547689a8910223175420,
    color 0x725723a84693849796a557a6a981a507841986526504112012430,
    color 0xa6675a8938a450175430764a84972586129357680810223123540,
    color 0x82a331518694935497264a5745679453867384299a00112726310,
    share 0xa5509846702863467339854787a6a5981239671a7b10423125640 (packedPaletteRows 0 0x0),
    color 0x293584679820a39a53a0478654673a98568349720710112624310,
    color 0xa820932679157a739a8654901750a5687591a8326543412012340,
    color 0x45198a19330a6893870754696857a45688469a725623112024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 1284] treecertify1096_1284 (by decide +kernel)

private def treecertify1096_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x86a0952824731374ab683796456a037594835a989710221415320, (packedPaletteRows 26 0x2310178208c0435202e840d4046a012cc0024817120a88254092a0296c80a6105b012d6016a80b5205a502d2116904b4605a2101088c824)) [(0x4639789515b3208473b76546a2b0823694778ba3ba10521421350, (packedPaletteRows 16 0x6e00260206900d40299404c80a22411108788114109d6000a4064904a42191090824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x678308951597b6289367547a2442b3864b83927010521461350, color 0x13b635078a4994859873b456248973ba79846a7021251021350, color 0x590897348b7b4065627504241a65074824598ab171332621530, color 0x5a47127b92430a489a715b38083579464b8a76b120132532410, color 0x84b213685340757264068a499750b6826897459131253023710, exclude, exclude, exclude, exclude, color 0x8b645767283096193a5476a4034958769ab54a4310221715320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1933802987b4b47a66a7b758456a67395295683b5604112012340, (packedPaletteRows 16 0xbc200e00a29013420aa0215008e601724008a044212e0885012b6401b082d240a908)) [(0x7892502468a3416971a4892ab35367489a4796515603271013420, (packedPaletteRows 20 0x7c040d0822805520208a05c422a204d09096405b082d8056b0055405a902d405694024905a40ad1816842)), (0xa1781024235b4569774b8b689b5647a1539876a55603223013420, (packedPaletteRows 20 0xae0046802b2015820ac040d081a808340289400450121817050482134092e0250c0255200a80a12416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1398743724a08476957a4896a8a938a38295756205115012340, exclude, color 0x49159043ab682179742507b5028459a352649651636a3023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x674182b4923540937359a5b15980854678317659b710223618420, (packedPaletteRows 22 0x1b100d8106c044d201e84150909842541412085501488095320118054b0085400290294054940a4845240a91814842)) [(0x9b24773138ab80a41a4626791a90754686b198245410332827b30, (packedPaletteRows 20 0x9e004e202e84174046a013480aa240f10878812b2015804aa8005202a80a9211690254602a24150a0a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x1a5732044729289a87a9a35b979387384a5b156048125013420, exclude, exclude, exclude, color 0x3842a714b57065ab8076846956087bb57864268123213023510, exclude, color 0x298893745a660a483581675546b93aa7615987a012142012340, exclude, exclude, color 0x74984856217305a5436845a70864759531a67b0110223638120, exclude, color 0x5b3694b721502849737652a6065478695a134ab110423736120, color 0x5a2036a362a9549314178784879506695873207140152426310, color 0x4b972287a30691a3686947b406845763a478b9a110223837120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07443287b7859b04825b1a2865939b5a740a98455613291013420, (packedPaletteRows 18 0x2f100f4207a0114c02a404d108a8814c302e120708488125b010d5016920848442411d1212884)) [(0x93653a57b7a908647b5824674ab109325488b2436210216413570, (packedPaletteRows 23 0x4e402704138109c041d201e84034048a0154c0165001240590154502a2415104a8815c302e1217084764033080d5010920))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x4563989b50874ab852a36b3a109365486398478210217413520, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x485a29073728ba4b8652a5819b318a477a64b56013715013420, color 0x413a530b27b92a692468a6957a6954b3b967556012771013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3189704279586b7a42a82169b59a453788a936475603256013420, (packedPaletteRows 18 0xf010f4801a100d01068057108a8821424220855014b6405b082d8048b00a5015a48292056890)) [(0x42987025938a71a21a69b578618a76581381679a5603523013420, (packedPaletteRows 23 0x27001340099004c4026082f0209802aa024ca0261213084b8285c052e0256c80a6105b00ad6016a80b5015a48092116902)), (0x178b28596493a642275a03893ab93654a496a3855602118013420, (packedPaletteRows 20 0xbd000e009e900f4044a015ca02e4809202889054301a1213024464043082d804ab0045403a48152116890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39821074a93b6791ba4587156425a6b7974b93a25601263023410, (packedPaletteRows 19 0x5e082a90134207a0154a02e24011048848242112088d042880a4404a19010c2086024300ad500e908)) [(0x2756843784a9a2569a6837b96018957461734a955602113013420, (packedPaletteRows 23 0x16200b04058087a1054901a4049140b8840441221807090a8222320158416c04b6015ac02d5010a02b4905a412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x39a824bb17a4782a98776265074a8b698b46a65102331031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21a8337417518915685a970485a9266579a43564092a3023410, exclude, color 0x382b07a8a9648b572b9a251648b6a7967541865103213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30240a47b8a8a964267559609b8760548174892a6811332521430, (packedPaletteRows 15 0x1e40170217480b9400c80aa2415108a8825c3016120f044780a2c04952416908)) [(0x48aa22046989375438677920b5605984617498635611253031420, (packedPaletteRows 18 0x2f0107420a98034a02a480320228905c421e120f014a6103b00ad6016a40b5015a502d2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7b450262a70689b3864438189aa854b7574366a110223137520, exclude, exclude, exclude, color 0x83a2724b29b07a5b793a254807684579153ab40110913853720, exclude, exclude, exclude, exclude, color 0x3ab55047b608a948456265717b67a5b021768ab411332821430, color 0x35790466952048a9a758275a79a780182a79656411332021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a2807419b7b39861786456ab297350b638465270610124524310, (packedPaletteRows 19 0x5e1017040b8089a4055082a808740289405c900e404f14078845c142e0852c0435205a80a92112904)) [(0x892b0a587a313a693719456a12937508654863270610724524310, (packedPaletteRows 19 0x5e802308118089a015cc01e5003240b90154482a2095102b6105b0111805694054902a422d2088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2860a7b4348696947574a5957b30861736954b0310221981320, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xab3206486594731425a75a06714ba947a69319b120273136420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4832910b947a847a956230b5a07a85b2938b497a5617213023410, (packedPaletteRows 15 0x26082f01098048a4045082a480520218841c409a120d050680a3404ad8056b00)) [(0x375682949a5075ba8140b88b3a740369516b974a5416221083720, (packedPaletteRows 20 0x3e001e800b20078103c013d201e840340269405c482a2089090a8225c0906024ac2056014280a92412908)), (0xab71632426a076451a6b4898b80419567735b84a5410223873120, (packedPaletteRows 18 0x2b8013808ac025d202e841740409200c80a62111084881234049d8406c0295803280952412902))] [exclude, color 0x4b5961aa870566a48205778b59687437625488b213213043610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3189b74a4b525709b749091862540987b56876455612331031420, (packedPaletteRows 15 0x56200f0095480a9401490224057120688414302a121508486404308298094a40)) [(0x71583a9248b0b26998b430156254960583bb95485612361031420, (packedPaletteRows 20 0x7e003e801f100f8407c103e041f010f8044a0244c02a2815120a88454410e0248c8056105301115014a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a99713218a74803b34860594a6036a98325476a5652112042310, (packedPaletteRows 17 0x178208c044600aa841330099404c80ae240f0c078283c112e0492c8096013aa02d4816a02)) [(0x0796a583b648490a9723a852456b5836023857b61614112025340, (packedPaletteRows 14 0xb00474807a021ca01a4813120981254052a0252c8026101b00ad5006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x841397a372978a174586054a286037b29a65856152614042310, exclude, color 0x39679818367ab24835b72456859370a2b3598ba014112025340, exclude, exclude, exclude, exclude, color 0x0b674b26855409b9a7581973567a486b948a6a8120221971450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a7b16985431480a985a3097709387b4a4a96b585631225023410, (packedPaletteRows 18 0x2f40058042c0145202e500920268a034481a208910218601c04ad900ec2076010aa0114814a02)) [(0x265b846791410576847503b9a379054b89a43b855612312032410, (packedPaletteRows 16 0xbd0016200b004d4206a0235009e50172409901444826204f09038125300a15014a02))] [exclude, exclude, exclude, exclude, color 0x3b9a63a518194734769086a27820398237b6456412816042310, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x453a7926064a53174801bab7a04862284b53a65126153032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a97b5663ba0489246371ab5210478659965431b8a10723143620, (packedPaletteRows 13 0x5c00aa1055012a804b300794004901e404b140b8841b20218050a40)) [(0x8355728a2890649146735a94510467859697a351ba10223143820, (packedPaletteRows 13 0x118023a4004901a405508478283404ad9016c0496015aa0194816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1839a733876a8b6759b2a945604a893b629b4a685604112024310, (packedPaletteRows 12 0x1c405e041a840540279803c421e208f102282104050d8406c02)) [(0x253a438986bb5a8b1961594560a85463b19b67387604221014320, (packedPaletteRows 16 0x2c404d2016840b40239804ca02a4053084182104050d900ec2076024b009d5008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1879486a35723a5a49298705438a977296a5856306112024310, exclude, exclude, exclude, color 0x1438a593b47b682a30a524567ba3542b574a656607112024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26957a638249470b457b1078a780b8256a48b926b613123013570 (packedPaletteRows 14 0xf10058086a40250816600b24048904c30260a13044180a4b20158412c04) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x83552669a9504738907836a41047a8594786a94211243031520, exclude, color 0x36074647355273995a819baba96b91a047546a8210132426530, color 0x3954079684046a287a91a7978bb6a840a42b662213123013470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b794567932208a24838598ab136a47b0618a9575642115013420, (packedPaletteRows 10 0x2f8017480aa105d009e500910268211c04a5900ec20)) [(0x0716a8b438910bb4a9291a8a795b4a82037285465623553023410, (packedPaletteRows 11 0x5e0812900f4207a0234c0125003140a8814c11058416c04))] [color 0x09b384854970b2475697513747b93a80a3b4856122815013420, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0895ba79b2461718497580ab6627059b437245864613523023910, (packedPaletteRows 9 0x78021a1035012e6017140b88134211a0492c02)) [(0x01a57568b2b70364784761b2aa84b56103624185931352302a870, (packedPaletteRows 11 0x45201a840f10848485421120a05044a80a4b0821808cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x38b218ab70954964a671884609a38674a793b4b120231671920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25363a6b70945894781b9645678043b1ab16a7388702152912350, (packedPaletteRows 13 0x58802c012d202e4047120b8815430020a0f04498123c050d8410c04)) [(0x2879ab45110b8668ab05a93154a90375b79b46a35631226023410, (packedPaletteRows 18 0x2f10058042c0145201a84094048a014ca01e405510848823c40920889024780923201d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x53796a2935a1084682a92489b870798456a46537ab10251417620 (packedPaletteRows 8 0x6c802e020e840740479405c420a1203050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x0a9216b886b5a6347b529789376450985387a9a120312532610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x184aa0bb39532768982525a067908456974583b656b4112024310 (packedPaletteRows 13 0x39001c404e081e8047240a8a054482a211510478815c240e0885012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x0a523989b214b052537a26ab9478a0b8346a956418913013420, color 0x283305795871a96370459a164930577954a36651a2412042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x16b2a9337a9406b22505677368a30496b9b7a4535642115013420 (packedPaletteRows 15 0xe010700514046a015ca0124815140a8903c4222209108488224409220293012) [exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x13b2a92770ab8a889a146504a793b5971435b65534221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79836a9362078559841674b4708234975427a138ab10621421360 (packedPaletteRows 6 0x17040b4209a0144a0162417108) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3905a262654408715a4873a998164a97518674358710223136420,
    color 0x51283478a764950376381396a796a279592a451865028a1012430,
    color 0x8457634386a0287126797a565905174a845268a1a910332125430,
    color 0x832465a3765427989a47a579318a49053a1538695602116013420,
    color 0x47a67236329240186495473a9803679515987a630810524153620,
    color 0x87391a8913a608a867507a4650493675873246596524112024310,
    color 0x453687a755201429a3a869746906538716a289730310342126540,
    color 0x3897845938905726a372865460a746395a3647296010112524310,
    color 0xa7718139a056383469807a4969a30247668435795622115042310,
    color 0x95726a85207849496820616353a80465984a395756132a1013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 1296] treecertify1096_1296 (by decide +kernel)

private def treecertify1096_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7ba48a3689751078396085466542490653736a795b11221024380, (packedPaletteRows 17 0xf8207c0416012e9017410ba021d008e4055140a88854422a20830c0a64023010d6012a80)) [(0x52a98420b67aa037284085467ba130684973568b6713125415320, (packedPaletteRows 23 0x4e8017101748099804ca026481320248842440ae1217084a82854112a08430246640530121481294024844a300d1092824))] [exclude, color 0x6291b84973b85469950654847a342617b5673a2013125017380, exclude, exclude, color 0x6abb31498173708649086458492634a7746b95a017221921380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4921580737492a356687a58a923598717a64956013124014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x753643901b48019a5459a837a84285746b2957848a01223723b10, (packedPaletteRows 21 0xda007c103e0216821740269800ca01a480d20238810c242e084cc8036015aa005480c9406484324099180c842)) [(0x5a40a73b39619146b28890a5165b0a57947b29a36021263523410, (packedPaletteRows 19 0x2e081700474808a083cc002480f11078842440a21211050b812440491900ec02b5804aa01d40568c0))] [exclude, reject 93, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x1a4b8307235975ba459b57859874867b849238a022113013450, exclude, color 0x27146a8575303846943678a59189578a416756510322a021430, exclude, reject 94, exclude, color 0x1a66749329a504a7457564298575962a3576989032112013a40, exclude, exclude, color 0x37892968493156a72b45856b158b394b1859765003214014320, exclude, exclude, exclude, exclude, exclude, color 0x15b260a27697605454974b238b95b64a35796a9032117413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34bb270a89360486551a832b984658b90a561b292612143013540, (packedPaletteRows 23 0x3e400f0049480aa013cc01e280f11078843c411e2055042680a3b201d820ec0275403a9015404a90244603a241d0a0e842)) [(0x04315a78b98a32765598702164385970a7ab65842612a32014530, (packedPaletteRows 22 0x2f10094809a0825012e500320238605c242e109305098091b202d8056b0095405a902d281691044844a302d0a04842))] [exclude, exclude, exclude, reject 93, exclude, exclude, exclude, reject 93, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x08a9238a6538465951b59a0a966048739148646212143013250, exclude, exclude, exclude, reject 94, exclude, exclude, exclude, exclude, reject 94, exclude, color 0x0875398a4971a3148102972464780a9a3168756232669014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x783344b968ab085456906817b9725409673ab6341a11221023580, (packedPaletteRows 16 0x7e003e801f10058049a081ca02a4049108a8814c14260246c8056025a442d208a884)) [(0x0a48329637644578127810266539a785043b87455615291013420, (packedPaletteRows 20 0x3a40550426809540229805c80ae205308498225c04ad9016c10b6025ac02d5016910948452412d1214884))] [exclude, exclude, exclude, reject 93, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x53a9443878307648609787856240957327694a9111221023680, reject 94, exclude, color 0x5ab7980837108749a308a95b492056742943747114223523180, reject 94, color 0x9a328545a690764670b281477210859689527b63182130135a0, reject 94, exclude, color 0x08392a56b72089218b3a5a7b74583ab03ab7956414271013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2739837a56438b494509b827ba9185763a197b546402114013520, (packedPaletteRows 19 0x16800b010b480aa012ca00222071083881443022085501266405b040d804ca8085013a422d204c890)) [(0x039ab8a496b5b652452863a912675046b5389ba46412413013520, (packedPaletteRows 20 0xc081d201e809130088a044421e208f08478123c051d900ec1076013ac01d500ea0274883a421d204e890))] [reject 93, exclude, reject 93, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x3287a60989a18a7546453a14057469976435a45121923023710, exclude, reject 94, reject 94, exclude, exclude, reject 94, exclude, reject 94, color 0x8245016b76467315b7639a4428a148653b5283a107523028170, color 0x076834aa736784b93a01b61550846725479688a191223923410, exclude, exclude, exclude, exclude, color 0x170aa34425685079596a22655a796068479a570342113813420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x107984bab9833786267a65a5963407958842b7a95023112624310, (packedPaletteRows 18 0x72003880ac045d20028209300488824422e1817090b8421c10a59014b0045012a422d2094884)) [(0x8a9076349a7178964530851652b804597b2357a65011223623410, (packedPaletteRows 21 0x118804c104602230055410aa025d00a65001240b90134412e2047090b8215c04ad8088c02458052a02d2088884))] [exclude, reject 93, exclude, reject 93, exclude, exclude, exclude, reject 93, reject 93, reject 93, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 93, reject 93, reject 93, exclude, reject 93, reject 93, reject 93, exclude, exclude, exclude, exclude, reject 93, reject 93, reject 93, reject 93, exclude, exclude, exclude, reject 93, reject 93, reject 93, exclude, reject 93],
    shareMany (0x0148745ba84923066a3827bab315687402b76a417613552021430, (packedPaletteRows 18 0x270815480a940449022405314098601c24260a1304498214b04258052b0095014a4425210a902)) [(0x9a248b3a3890a56b2660914284756084715b69487b15332021530, (packedPaletteRows 18 0x2708138209c0455202a82154041a0124c006405711088845c411a1204c0285803a901d4048908))] [exclude, reject 93, reject 93, reject 93, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 94, reject 94, color 0x562173535a76b04a94098219a4087546b76a5b4211332062730, exclude, reject 94, reject 94, reject 94, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 93,
    reject 93,
    reject 93,
    shareMany (0x1266378389b927a4a7b4a9604568ba397597ab820a03112426310, (packedPaletteRows 17 0x3880bc084501168053240590124421620570505821440922028b01286403300ad5006a02)) [(0x0b78395346b29607a85a2794456695b7072593861614112025340, (packedPaletteRows 14 0x2f8007480ba085d00a2601128079014c420e180708468125304115006a40))] [exclude, exclude, exclude, reject 93, reject 93, reject 93, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 93, reject 93, reject 93, exclude, exclude, exclude, exclude, reject 93, reject 93, reject 93, reject 93, exclude, exclude, exclude, reject 93, reject 93, reject 93, exclude, reject 93],
    reject 93,
    reject 93,
    reject 93,
    shareMany (0x02951b67254a674945b74a806a834b018968a2b99817332032170, (packedPaletteRows 9 0x78042a08450096600b24018a054302e1215044)) [(0x39856272ba410683a60ab48985949506a81b65437413223015620, (packedPaletteRows 10 0x2690094049a012ca02e205704248123b201d820ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x260073a38b990a54a5791816589a457b04a9b853b711223823410, (packedPaletteRows 14 0xb00858023a4035041a8089402798024809e210f102482144092d900ac10)) [(0x428a026b978952651759408a7306a5798714586a5633124014320, (packedPaletteRows 14 0x132017880ba4054a01e40570c0b8481c2126084301496405b042d8096c02))] [exclude, exclude, exclude, reject 93, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 94, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a85107653964896074891ba58269704525946737313223025610 (packedPaletteRows 11 0x26022a9015410aa0255008621070c088123b042d8090c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, color 0x1693945a8724536085428a7084ab62827456aa4072113563710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x129683a69a4b3853928470456760a4985b8379260707112426310 (packedPaletteRows 15 0xe202f005740239405490222117102384254141e0895042b80953202d8216c04) [reject 93, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1a28736852b9445369a20a96849165941a3686b002813513420, reject 94, reject 94, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 93,
    reject 93,
    reject 93,
    reject 93,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x439a29732a476509a507685158460537849765438411221063a20,
    color 0x39945282186867a967487031a59637485134a6597a01221043620,
    color 0x645a72925974680a983018695078641a5895143aa313223015420,
    color 0x7638197814542a879a2396536a4306985278945a6505112023410,
    reject 93,
    reject 93,
    reject 93,
    reject 93,
    color 0x477348952028966a38907a265a508479694876515012153613420,
    reject 93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 1312] treecertify1096_1312 (by decide +kernel)

private def treecertify1096_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a537924bb825436077952376989a1869b5679855641182012430, (packedPaletteRows 19 0x57002f1015480aa1055042a808d40239801ca01248090c0b8482410ad6014a80a5201a502921068c0)) [(0x9358b2463b89aa0974689078564651a06895b6a37a31142012340, (packedPaletteRows 18 0xb20138082a801d2016404511028815c302e1217084a8282c1091a004c80b5803aa02d480e940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09514623a274338759a6b276056470867a692b9431152014350, exclude, color 0x324781a36461294255646509aa57a93889a5697021831081240, exclude, exclude, exclude, exclude, exclude, color 0x23419865879a75843a8942ab06a775989532656031172012340, color 0x93675719142a50b4945604872b6b05a9a9256ba221731031540, exclude, color 0x1638a8b43b89095a249a65b465790638a569857252112016340, color 0x614785928936042a68420599370564785794627321831015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9347a27a5a8b468374b5602865b591845a7876b95601132012430, (packedPaletteRows 13 0x7c009d0016402710138203a4004440a20550c0a8480c091d240e908)) [(0xb2345167a5916639ba79b065478a43407589ab347421521021360, (packedPaletteRows 15 0x5f00230105402990144420e1081050381243400d9006c20858042a019240c908)), (0x07a843245a83746a5695829760b7696047a18ab75613213013420, (packedPaletteRows 12 0xbc040d00a2481310428484c21120856c80561012c02d5004920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49385702428b73ba419851ba8b73a954a418956012532012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42089837319560b75475068569084b69a746997123123623410, color 0x7381364069a8478597065485b895321742593b4201126716380, exclude, exclude, color 0x823a147b51389b49860654796854073879534ab621521021360, color 0x618320293697455b7306548ba73568977a593a5801221916320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x845193b1a69b0469826755604aba47065489a48ba012332821930, (packedPaletteRows 17 0x79008c1046020a840124019013c4116120f044780a5b401d840eb0075203a502d240e908)) [(0xb80a723943484850916755267b95b0576486ab877921331612430, (packedPaletteRows 17 0x17c00ad0026102f0403420298054a02a480510828812c2412084101445805250292414908)), (0x09517836b3a579408267541a75684507648b491aa412332821930, (packedPaletteRows 13 0x1a009a804d200a8413404ba01444822204909078215b082d6012940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x368974025a9326a389a7038548595607572a97a121164015230, exclude, exclude, exclude, exclude, color 0x367ab2418450764a9702568b6a830457582b375121531032460, exclude, exclude, exclude, exclude, exclude, color 0x7436802928a5045a9110476a680657489a17884312132762530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016682537a497495374490ba34bb7a130659b5a68912512062740, (packedPaletteRows 10 0x2f00855001a0154a02e088f042b8125301216016908)) [(0x05798156379b467234a81960a48b68049536b5433912271028570, (packedPaletteRows 17 0x15808bc022d2012481320218905c4106205109048285c110a049701436105301292416908)), (0x087483596a5b59073429ab84b48163748906274b2921152016750, (packedPaletteRows 18 0x2f01114206a011cc02a500714038881c420e2053090a8420c092d840cc04a5805248152114904))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x216743b599a7796a08546a495a3260473758486031221415390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5697701817480663844359734b825396a239429021921531870, color 0x07987524283563836a0976414639501835184b9112952062370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2654694b5b398937a34a107546b8a12607879a62a731125025340, (packedPaletteRows 13 0x58086a1024901e4051140989004442621110c018424410ad9014c20)) [(0x4a5b6319837579a615a3b067459b52463786974b1801221024350, (packedPaletteRows 15 0x26801f0809808aa8045202a8215404aa011cc0225007102886004141d9006a80)), (0x4295668a8a3970452357405746982145968a6893b731127018320, (packedPaletteRows 14 0xb8009808aa012c8082220d10878603c10860481014a6404b08195016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69aa4840278598b63b1a05647587037876b9ab0151226715320, exclude, exclude, color 0x862177389b603597a68b7a64569a381b39b2a54201192012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x625b43455a73ab602739a0864791069834543a798721127015320, (packedPaletteRows 13 0xd8806c105cc02e5017202a8285411120843024a6404b08255008a40)) [(0x05413a8437252963896378a067b4865a01979a656521127014320, (packedPaletteRows 12 0x5a102d041e805514098901c21120288c80b6105b012d5012a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x980483703492a6977624560604658197a978457112332128430, color 0x98a0721467a58048b950637b30478659a53847b131221953820, color 0x8b154574596908632784048ab736a0845939aa91322310215b0, color 0xa158041739569308b6350684552014872896798371226721350, color 0x583684aa265104373917745b475839a67a35894061221016320, exclude, exclude, exclude, color 0x328a749a46358296354a0965170653a88763a69021124514320, exclude, exclude, exclude, color 0x89137b457292085aba83058479508316375a9ab421127014320, exclude, exclude, color 0x789505746260356328a04794804631953641851192712324670, color 0x706903a954839285a30784551345809693476a6241127817320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0375616aa3816b8344524b607a5b8102a67892479421234071830, (packedPaletteRows 14 0x174015480ba022ca016480b20218844440aa121708468215c09255012a40)) [(0xa2786b435ba168a739b1658045603584b67387a47412142025310, (packedPaletteRows 17 0x158080c0215080e805730059405c442e2101104b88134301a085302476401b01195012a40)), (0x51086359a87197a06462879464a0941285a79482ba21337241530, (packedPaletteRows 10 0x17400b8805c2055201a2101014b6405b012d5016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x310a8270642975b1457698a56858a7649a74889012332452130, color 0x530982547492ba75468ab83b1a208359a7586b7012437132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3276981581a5274574596a6910972a68967a484021335061230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5399aa8423b813ab619056487b5846059374a5366821421015320, (packedPaletteRows 13 0xf8082a404ca0264055120a8883c422a208105088123b201d840ea80)) [(0x593b8369a283147671a057488a4740253962465a4601221715380, (packedPaletteRows 18 0x27800ba005c044d20268213402b98054a02e4817202389044420e2055090a8425b200d8416c04)), (0x3185624862b99b54a5307548ab68537a4b6b64937901221016320, (packedPaletteRows 15 0x1e800f10098201a102c80aa211710288424c14260891024080a432021840ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x58437729235847983507648a94160893459534b602112612370, exclude, exclude, exclude, exclude, color 0x9763721425b6648553847a89034685798b93445101221073620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x84470658375aab5407648568203974653ab76ba131221621380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087a3456983449a652a29075b92714b509a1a9765623113013420, (packedPaletteRows 12 0xbc0445401a84114108a0245008a120f044482134092d900ec20)) [(0x0421786594aba9785b36845027b3950681ab36a55631124014320, (packedPaletteRows 18 0x1ea0134804a013cc026500f120788814421e208f10298481c211a0a17042268013202d8412c04))] [exclude, exclude, exclude, exclude, color 0x1a5620794738845b86a2567398483a657456a56023117013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa849792676506ba307548b2410983546438a956231127017320, exclude, exclude, exclude, exclude, exclude, color 0xb82a37857ab635460654878414093587697b346201126517320, color 0x01b4573682b807934638b56a787a5241806a556241376012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5986b43827079248921750b6465106753b93a598a231142065340, (packedPaletteRows 13 0x17900ba804d202e600d202b8a05c422e20450901842440911a010c04)) [(0x0257679853b843a9384a6079465397160a8846a71412152026350, (packedPaletteRows 12 0xbc2015082a8217240b8a02c302e0a17044b8215b402d8416c04))] [exclude, exclude, exclude, color 0x268a30a98979345174527a84563587699352a56041162012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5814359a960a85983226a39b947461581a86336024213014520, exclude, color 0x237b827a890a4b73499274561953786a8a95356041182012340, color 0x034a87bb9472069a269ab82596b47a20724a965113173023410, exclude, exclude, exclude, exclude, color 0x5793085254801979ba0a647ba98102a649645ab132317472830, color 0x586203a3996745745687960a3175a8244658ab9121239071530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06272797b638a94b34a8a027456195ba076a9b565641192012340, (packedPaletteRows 16 0xbc10350822820724079011c50222205102386044240e0887042181244052d9006c20)) [(0x2386a7592875b9493b88947a46514ab3670b67280701152412350, (packedPaletteRows 11 0x1d40169007402694054482a2115102181244052d8410c04)), (0x948b0227b8307a48b67176a564571a83b50a36b85632142012340, (packedPaletteRows 10 0x2780138809c204e082701138044a805480959014c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28797568a33a9235622a9a96104378a64368556041175014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3687249a48791047ab9150a82695ba06849742695621331012430, (packedPaletteRows 7 0x1e400f10178206a1044808a2115024)) [(0x9b482093a32b047b68b543687515675486b685a15612312012430, (packedPaletteRows 16 0x9d004e202708138209c0455202e805528049013c412a1815090a842041402088f024)), (0x3b78249b478510a8b69150a729956a09478874a55621331012430, (packedPaletteRows 12 0x3c801e2012900d420ba085d008a600f24028841440aa108d024))] [color 0x4683a08695ab1943637143b8a289547bb4a2856021551012430, exclude, color 0x879230a723849167a514658a0179026a972a556441335012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3567206895a18627445a498018a09817a657954bb421334031620, (packedPaletteRows 8 0x3c023d009a500d20228881442261811042)) [(0x0b1a398063142467b45a067576a8741a06b56b499821332721430, (packedPaletteRows 10 0x2ea0154105a012c80a2108505088221410a20491014)), (0x098b38baa2354a2676528960b5771a04895167455643113013420, (packedPaletteRows 12 0x7c024d200a820f4049a0144a0124811202288854241a048f014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58274a34175308796991536ba879468520564a8132241021730, color 0x50703b436819467b4586072a86a7406524b856b121332521430, exclude, exclude, color 0x0b24748a83b13a6298a40792456078ab8735b56321551014320, color 0x3154678a7615a245982567898a9143602a6486b021432031a70, exclude, exclude, exclude, color 0x380807b4824ba945b69a05a7079415686a4b8a6121332721430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069825a347174638349587a0741a63098743764ab912912082610, (packedPaletteRows 9 0x158042a80350816821320258482c142a048b014)) [(0x0678a586945730683741473834b263984504a539b912291021570, (packedPaletteRows 13 0x159006a1035041a8055300794054502a2403110a8845441161805024)), (0x039875a6a31628783192506a542b78350a9475b36921971015820, (packedPaletteRows 13 0x178043a085d0112805328049013c42122057084b8222410ae0497014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04825367a7a963a9a74809478610547959786b91215520126a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x548419b817a0b83697b087457ba279054363ba679a31221021380, (packedPaletteRows 12 0x5d002e081701058044a1025008e40550c0b8485c212a0a15044)) [(0x6935a9897b2843a743808647b74134720954a7b95b21126016380, (packedPaletteRows 11 0x362026821530039401c80aa2401110a88454410a0843024)), (0x71693a93654b35a587b08746b482a347095a5b988501221421360, (packedPaletteRows 12 0x6d003e101f01058041a4055009a600712038814c30261209042))] [color 0x271885376990674a9832a584563a98516972356041142012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a5698753389143606847957794360853945668401221715320, exclude, color 0x81ab3369808aa934086477b92340796546ba394671221021380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x8749320853694527a8a937592645616473812a396a07112014350,
    color 0xa8374187696186094359a065474792407582a5385931221021360,
    color 0x037a4286796a5a937518971a80835692048755644512431012630,
    color 0xa3253671418a906a3957806547769450738497358921421021360,
    color 0x15789a03432a58a764a928699650468791a746956523173013420,
    color 0x824a330697960258a9a7475a395619874604a7566511382021430,
    color 0x83197598a3424083926746057a604528a97a95176512231071430,
    color 0x279943817a36085865a460276190542967858264a713213043510,
    color 0x02381675a58998403579a4681a3946a5947104657412132026530,
    color 0x693857a0a87330a91748505647598205438269354a11226126370,
    color 0x347a060465988a397586a087459923510462a9367411227521380,
    color 0x68093a50597218a4372139a645634a98067a35890721241615320,
    color 0x0178a39662473854a95987504657560398aa39875421241016320,
    color 0x479a36843718069853a06748589924063752a9376a11221024380,
    color 0x49382089a7237a53986a435a80596014768597566512172012430,
    color 0x732308642495a286573a4960897408a39159a8535611526014320,
    color 0x87430a2723a018665139a6752751964837038697564192a014320,
    color 0x31947a9837509617681065486a44250639724597a581221024380,
    color 0x39502a79a6236180497684038984508a697456457512312412a30,
    color 0x63971a98381a8203945a708546a964065375634a7021421521380,
    color 0xa73408622936901577293a5215483174650657935641889014320,
    color 0x8aa9961713585038a430854675432906457236a94761221021380,
    color 0x73a63478974091585a60854668992508347293a85a11221027360,
    color 0x837674657330891596808547a4642908536245369a11221024370,
    color 0x931542a9387669734a745260588a78695177248a5601132012430,
    color 0x593a47167435807a196a30489652360a987a78936512214024310,
    color 0x508a38272379694016498a454560749a8517961aa412332152730,
    color 0x8367247948254a9759635067a28194576a8968355601123013420,
    share 0x465b8a36b925497972578ba0a3769705b8435746b412112023610 (packedPaletteRows 0 0x0),
    color 0xa73a282839597466389167484658196a3409413a7402152012350,
    color 0xa72436394878402856908769928609a7145417565613523013420,
    color 0x591648981a803a5a46708546479259064376a4397a31221021380]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2066] treecertify1096_2066 (by decide +kernel)

private def treecertify1096_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x86994278636a80754425bb3a58a39143269573427510215013680, (packedPaletteRows 18 0x2304118086a105d0406808d40229804ca026481320208a05c242e0a1701296405aa01d240e908)) [(0x395b2498657a907548a6227ab676b1436896ba75ab10215013820, (packedPaletteRows 21 0x7c003d0026400f10118203c044d0406809340249805c900228091204888244212204509086802b08095012908)), (0x0799a4b27a3842186b71636ab06298409ba1b6395641a23013420, (packedPaletteRows 15 0x3d200e820f4047a014c901224050c088122b400d900ac2055802aa015240a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x21479072838a43699a348936aa396a7867a5256410812012430, exclude, color 0x58a64761a8590754476b394a6938438923895a9110225023170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3894004199385a7284a7a850156a05487b6723496a12213523410, (packedPaletteRows 15 0x5e00a28057202b8813c2426108b042b8095b4025840cc02b5803280ad2416908)) [(0x47a9213b46980758b6a358b6a87b49a82258b64a5610215023410, (packedPaletteRows 22 0x1f8013a004c100d401e900f4203a083d011e804d28099204c80822803108384834212e088501236801ac00d2106902)), (0x8371673804a5075b56191a866492546875298643a910223423510, (packedPaletteRows 17 0x118208c041d202e841712078883c421e204909098285c092da00ec02b5805280ad2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23869b4887610437595b6713b6a39175984497b8561022b021430, (packedPaletteRows 10 0x2b01074803a102480822815108a6402b08295008a40)) [(0x43865b748b91073a49a4375936a361a87962685a561022b021430, (packedPaletteRows 14 0x2704175001a0234a0022817120b888443022120f0129640430815500ea40)), (0x43b67b8973510834a957a867b5a93145978298ba561022b021430, (packedPaletteRows 15 0x2680131009820ac041d080e8203404698034a01a480d20208a05c48221216c20))] [exclude, exclude, exclude, exclude, reject 0, color 0x41732a4889640379bb37793189868b766b94256210261021430, color 0x481590532b746895a394326977589a7648465b8120312012430, color 0x4123a068837b857665ba9531aab58ba77a6b856210321021430, color 0x432680a9831b7a349a47b87a9b194a8b784ba56210632021430, color 0x8244ba733670294879b6319b76759b64986b256110382021430, exclude, exclude, color 0x627493a341813297a894587607a8a981867a49b012436026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a81360b32907a964698284717ba6b7a81645a8120332712630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13887b6364a203547ab7925786592a38675468ba4620114052310, (packedPaletteRows 19 0xe202b04175003a104d010e805730008a05c442e209308498221404a59010c2096014aa0254812a02)) [(0x1349aba7752303298a7842564a586597369753484620114015320, (packedPaletteRows 18 0x70057500b9803480822817120b88844412e204f090682154092d9010c20960152a02d4814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x7231934a6895b68aa489b545850b9395a3b4846021124015320, exclude, exclude, color 0x26a7948389b049a4b707b6838407a2973a6b256113216023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2758063839aa74a914948165639587348659a46110224025310, color 0x86537ab4307965467939578a21364892b683159110225021470, exclude, exclude, exclude, color 0x18890533b76a4b62973b98757b8a366397a8b46220114015320, exclude, color 0x897497835256044283a5b68636a79b57b3612b6110312027980, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26739957589403586b2184794568431757431a25a610162024390, (packedPaletteRows 12 0xba1035011a804728008a04c42220494c80b60142a0294816a02)) [(0x2399767a7a4b03685ba124694655b3976a4539278510152024310, (packedPaletteRows 12 0x6a801d200e840114068810c242a085501286404300a15008a02)), (0x21a78b8393410b46846a396187a394a7564ba7985610226023410, (packedPaletteRows 14 0x271005802b9803ca0022817110b8845c412a0a0ac8056012aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x83295076a9814786451653a73a4376679345856210128023410, exclude, color 0x75a1609796b2045aab624794564a79827913a98331152026350, exclude, color 0x3049878173a5604b51a8781b26458762a7543ab160223523610, exclude, exclude, exclude, exclude, exclude, color 0x024a53419a6a5967456795096a7804262974a87313125023410, color 0x829a0ab635449a4ba13987289468ba3b8942656110623023410, exclude, exclude, exclude, exclude, color 0x2387a8675490945145738983394826642397556110625023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x231b8a5487a369419470795875b4689b5948a3515603221013420, (packedPaletteRows 18 0x2f40058809a015ca01a4817202a89054442a2115104686034141a0854c8096105b009d5014a02)) [(0x84214258396567297b403675a3b79a8b5b57a3185601826013420, (packedPaletteRows 18 0x230415808bc01252012808940239405c80a6240510878821c211a0857012a6405308115008a02)), (0x1325404927837b69576b9854465867953a8562976930112012340, (packedPaletteRows 17 0x3802ba081d009e4815202b88854408a1211044a82144092a0254c80a6105b00915010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x287423a679845648794564566a58791836752a9030112512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a212847973a3945684736504a45679a506b69725631192012340, (packedPaletteRows 11 0x5700228415402b8811c112e0851024b8094340099016c20)) [(0x4988a3276ab40169739547a835176b1524a24b895650319012430, (packedPaletteRows 15 0x35201e8215300894004502a2115102684834212e089702428091340219010c20)), (0xa7496352398401697471a1b82582b2a7b49b24895650331012430, (packedPaletteRows 15 0x56202b08118086a803d041e8041140689034441a210d10468815c10860250c80))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x485a207438467962192539a72a693784968a756031185013420, exclude, exclude, color 0xa05b34193749809b4a238b55164875b28b54968120213a23410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3610598274a47948737a28589a92b5a1a548156120397012430, exclude, exclude, exclude, color 0x1740b937839a3b6494873b2a869a8b9a8a47956220117012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x263407a6a9b8b879814173658a57894ab349ab685610223013420, (packedPaletteRows 12 0x2c8016201a840d40408a054242e0a0f02418091b20158408c02)) [(0xa84702562734b9865981736593b41756b39654785610228013420, (packedPaletteRows 17 0x11c00ac8056202b0415808ac011c808228170c0b82824112e084902418095b20118416c02))] [exclude, exclude, exclude, color 0x07a384397856b76263027289957a0415a469856421153013420, reject 0, exclude, exclude, exclude, exclude, color 0x4376018a8a4a6b89437b9389b79b472a1b47656130228021430, exclude, exclude, color 0x0378a49419776895a36103aa35257a0628a9756149221021430, color 0x4276394a58287939659a8351a247a87859a4156012375012430, color 0x431970b5967691237a7864a5895376b84635906102214524310, color 0x137992572682a565a4b96ab7456ab98a4631556043921013420, color 0x247a38b651807449865b939a93478b78a46b356110226023410, exclude, exclude, color 0x6350165349a758b32876387bb74582742385aa912014a026510, color 0x46375984a065a2148932a7591a86793987a4156210253013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032b2895a749375835b740ba65498a3b717ba3855641192012340, (packedPaletteRows 9 0x1840aa400c808a220d10828814c21298404c02)) [(0x298607253ab0a48135b84ab5456ab357879618325641172012340, (packedPaletteRows 14 0x2f08135003a404d082682134047a013490022201104b82154091da006c20)), (0x248b07a58230ab9a3989b254654739a85197835a5641172012340, (packedPaletteRows 13 0x158202c0125080e4803202088834420220870c088483c211e0894d00))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x42738047b55ab91385a9879a932a87a89137256021145012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2438a94a706958459875a3867a3426592a84365110125023410, color 0x132b978854a765937a695485a426989765a3856030117042310, exclude, exclude, color 0x13a852707a94a963742966479ba657829763a56430112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1829ba274303b76396869284456739b8aa8763915640172012340, (packedPaletteRows 14 0x70415802ba804ca02a4041140b8905c442e2117102a8215404ad8404c02)) [(0x182903b75a637a439482a98b45679b385a8b52975640112012340, (packedPaletteRows 15 0x5e2007004f4049940349002280f104686014241a0a0d04468213c09099016c02)), (0x732809954a407b819b6a8729645b7836a2869a3b5631142012340, (packedPaletteRows 14 0x1f100f8207c043e008e841541048a0044402208510298425414159016c20))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45690583706954798689317a38274683287343a110225421690, exclude, exclude, exclude, color 0x2a7474a053b9573985a6736590674a6b943a1a9103221621450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74b918a06b830685434798931795623479654736a310221621480, (packedPaletteRows 6 0x1f400f808b9805c9016404b012)) [(0x7989432b3a650149715a767825a8628a469b65895640337012430, (packedPaletteRows 8 0x9a400d0822500114048905c10860497012)), (0x3267028aa87484195154b9b526b977a46b8486a75610335012430, (packedPaletteRows 11 0x1e400f10178089a08150102281309088283c11060493012))] [reject 0, exclude, exclude, exclude, exclude, color 0x27490748437a8b398b953b1a55395b7495a476511022a021430, exclude, color 0x65243198946750a2869a48648b76a58987542ba130213023510, color 0x658138035a7079562b64417827a9a76b85645b9120332421630, color 0x29a38a017b9068548937b81373467a9b7b93a6a410221421980, color 0x0727653391a6187453844a8605a3085686a379814221402a310, color 0xa594562763a68739234985a3781748068674949012215015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb1903a78b0865446a73681974a20167b8a6346391a228421b90, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a4503b2874ab4872962893669a7689a138764515620173013420, (packedPaletteRows 10 0x74017840aa081d00ae4801140b8605c142e0897042)) [(0x1b4804a2635b25a78768732697ba687b139875415620153013420, (packedPaletteRows 8 0x1d005d040e804928008a04c422a1095024)), (0x142804766734859a2b93b297a3b9a3b67796354a5620115013420, (packedPaletteRows 10 0x2b01038024a023c808228110c068484414220891042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a72794461394b3756350a6ba5248507965a765131296021430, color 0x1739a48973240b2a692a7b8a8b689a84ba37956023117013420, exclude, color 0x792b2368423184a5478b2a5b6547083a478b6560137a1013420, color 0x9831450479a085962a657a686738155a1972875120442623140, exclude, exclude, exclude, exclude, color 0x06424273b89706455978b1b6a7841676b594195313229013420, exclude, exclude, exclude, color 0x9326b783581904ba539674a1293758768a53ba7150216026810, color 0x0452924538760978a97616b594b75619b764556313221013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95b4183546059737a646ab5887a286743a2489613610221021450, (packedPaletteRows 9 0x17a009c104e02168417280b9205480822815042)) [(0x845a765037059846ba396157a3b2746381284a6bb410221321850, (packedPaletteRows 10 0x23400f9004a1025041e241311078843c408e1213012)), (0xb6431850360659497365ba787ab28753485ab371a910221721360, (packedPaletteRows 8 0x4d005e102f04134206a0824c0124053024))] [reject 0, exclude, exclude, color 0x742b9834355814a975580671679a748457b93ba012213023410, color 0x8529608b343a95a64761795447a6b31b96384b4012251021350, color 0x752105646a358b684147a569638b45843b2713a120137072860, exclude, color 0x863a2054668771485714094a0895464517698a9123321035620, exclude, color 0x456a368a58945b964b37460b5a89a528391651b012213023840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93a82a4b503958a4b745b265163a76283691a65160412012340, exclude, exclude, color 0x4538469067532a8317048856357894b73214979912261021360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69135938a527046792307a48456857934a437295b201162415360, (packedPaletteRows 9 0x158029a084501064051104286014142a0851024)) [(0x4898073924b3547a76524ba85b8759ba812ba39765a0112012340, (packedPaletteRows 11 0x26081301038023a403d01228047280b92004500a2207084)), (0x1a64b8372502a78956a58249465794a63284763a8930112014350, (packedPaletteRows 13 0x38025a083d012e600728008a04c482e2217108b8825c40960a0f024))] [reject 0, exclude, exclude, color 0x486507a7343a9b38742b89679b968b916b35756120412012340, exclude, exclude, color 0x459104593a871636186758a9246839728a59469130225024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x278a9348609162a51689a652897a46971a48556430723013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x0798a342523a95140765791a86a76685918429a56542331012430,
    color 0x784a331a765310854287909486968560971952674a12254023180,
    color 0x2148940836724a169a56739a85932a538783a9465601726013420,
    color 0x3128a2034594779a29456683a6747985a78a15496501823013420,
    color 0x02673598429a4a836943a8a740a76507618762596531152012340,
    color 0x0394a81467639385a567aa70289a2097372593686514125024310,
    color 0x67304401879a597294a3098a5168a54079a82345a812213523410,
    color 0x08438a37471953a48a67595037798296a082a4986511225021430,
    color 0x132897957a4304a38985648a27564a563a3728566520117012340,
    color 0x0398384a6a17a190826794a796598637a74623585712214024310,
    color 0x2789472a8a4350637a934a2446536958713578a96501152012340,
    color 0x236a837579410194845816356a94985765784a699510223023710,
    color 0x1a3258647a9849267453296792a8174a9497a3685600813013420,
    color 0x142608937964a4758931737a215a6852a967a4686520351012430,
    color 0x129803497a6225897a287639a6758a976345a8616540153013420,
    color 0x125a0289739364a394786a276457a3681a8976515640152012340,
    color 0x123728397a0a574a896749866459a36878563a925640112012340,
    color 0x46a7027383499148a78955896735663a2549643a2a10221016470,
    color 0x194802677483a39859a3535a67563496887a5942652011a012430,
    share 0x133405797285a8b43895b3679b6648b5747b82655620112012430 (packedPaletteRows 3 0x56102f0103802),
    share 0x25b30648987a876a14538759419a31b567a653b15910227023b80 (packedPaletteRows 3 0x5e801b2005802),
    color 0xa826036445607a357498917539595864a41a87967512231021430,
    color 0x17392a93560475a7a36a98268576a379528619375640142012340,
    share 0x7b928724568b04392b35a2369835b4a5368463576910117017420 (packedPaletteRows 0 0x0),
    color 0x9369084737a4458a28429a6297617569a7a513685620153013420,
    color 0x734602172593948a154863a7678a89756384a5615910221063420,
    color 0x138a2753624754a948636a87a5847038578a19655601226013420,
    share 0x956b84193576804a36b5ba633962437584273591ba10221021460 (packedPaletteRows 0 0x0),
    color 0x3813679a26698458479248704657534a65794236a501152012380,
    color 0x830a28786397a546493254a84563a7961a2769315610172012340,
    color 0x190245647890473a5688962a273729a844852a675631136012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2068] treecertify1096_2068 (by decide +kernel)

private def treecertify1096_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa3679279665a30854b7440582684a140873584399812215013760, (packedPaletteRows 18 0xf8015a00ac085d0806808530079403c80ae2405102b6805b202d8216b0035405a442d2116890)) [(0x87694053739aba8b6156270145b386841094b2985012235124630, (packedPaletteRows 18 0x2310178087a403d081e808940209804c902a28070c0a8285411259014b00b540524429210e890)), (0x045a32897372b7269b6389a0456451b4507975ab5612319014230, (packedPaletteRows 17 0x15a008a080d01128055280a9205c480a204709088284405220250d00a60842c02d5010908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x49b6830122650754ba923849689b4a805396ba6115213083520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0739a42a3a542840716825936853976a0b71569a5614271013420, (packedPaletteRows 17 0x13a00bc015d00a65011240b9012440a2181104488215c04ada016c8036015ac02d5016908)) [(0x4ba856729a3572a3898b174672a068975394b5685601124014320, (packedPaletteRows 22 0x2f8011a004c405d20268417410ba021d009a6007202689034420220850c0a8485421060246c8096011aa02d404e902)), (0x2397b872a4ab89652a8b1736b8606478563a19785601123013420, (packedPaletteRows 13 0x98802c041d201250132400882243026088ac8046012aa011404e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9766813898472034549a0576a75320978b2356945415124028310, (packedPaletteRows 19 0x4e022f004f4207a010cc01a501720218905c408e1097042b8095b40298056b00a5204280ad2816908)) [(0x35870867a49ba72166ab96042940b9758142859bb512331428730, (packedPaletteRows 18 0xf20158405a402d081682014041a013c80a221150c0484254140208950426580029019210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5628978b7533079ba912768465b65918a632b9b013152026370, exclude, color 0x137982438276047aa95a5456768591268593759043162012340, exclude, color 0x3277068a59b8244596b09b9490785484195b205112331427830, exclude, color 0x8343401aab99579a6097b75bb7953a275b3a456112254024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3856797657a344851698b822583043941a2570021139219a60, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b5a410467390859ab2783a663949a870397b8455612215023410, (packedPaletteRows 15 0x5f002b40118081a805d202e8217404794054900e404310848421404ad404e910)) [(0x246591a933540759b7701ba68b4630784b376849a415221063520, (packedPaletteRows 15 0x16401f02118084a102c8086240310238485c10a9a010c10760152c0292110902)), (0x4187b2970a4308586a503196b7460387436a98479a15221563820, (packedPaletteRows 15 0x26800b20078021a100d009e501710858485421160252d0036085ac0194052908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x3904926755676485917308575aa8946841379a4021123813620, color 0x01884934aa967845767b33a17308bab7236a865212619023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0248739a931578964a75195062b67564708482576512331021430, (packedPaletteRows 11 0x5e022a841130089402480ae2113084a64053042d5016a40)) [(0x0b4873641359286949855910a7a6849a708725a66512331021430, (packedPaletteRows 15 0x5f002b0117500ba405d082e82174047a0144a00a481120228282c052d5016a40)), (0x3472953a185404683a94801792769b80a759285a6512a31021430, (packedPaletteRows 15 0x1e0212808940259802c48162117104b8425c1126085701476405b042d5012a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x024539687893840679b9372b65854b904a2b865112761021430, color 0x796a13a5459086819037165597280374637494a185226023810, exclude, exclude, color 0x287b8343469703b86b96279456198a649462ba9013112024370, exclude, color 0x4137945387b7345b7206319a6889b5a7982b565012281021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a37b375b71a1a6939b4259b6058605b76952a484612214025310, (packedPaletteRows 17 0x15420aa0845010e600f24079011c480e208710288424411119008c10360142a0214812a02)) [(0x6a31847bb4252ba899b5079683584960b75693413921123016420, (packedPaletteRows 19 0x57001b4001810aa8055202a84154108a02550092600f202489004441e0846c80560122a0294810a02)), (0x4769a357b5242864a89a193860508697563a1957a721123013420, (packedPaletteRows 16 0x4e005e2013004f4807a105ca0264801104b8605c242e1096c10b6012aa0214816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62b89541b235973a43aba986456053687736b8211a01142095340, (packedPaletteRows 17 0xda004c0415400a84054107a013c809620570c0a8485c21020893042a80a54049d4812a02)) [(0x25a399ba6b910573ab3716724658763947326148a701152026350, (packedPaletteRows 14 0x13010b4808a024c4812211110498814421020888c80a60122a0214812a02)), (0x784b32a795385846aa23167246507863432964786b01152019350, (packedPaletteRows 14 0x27100f8088a105cc0265017240b9014c2426108104418092320258054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x397426572869462774b2ba590b8596193845756801153013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27aa845951b3073b7b8a45ba058467473198584101223935120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16294238784aa3259a86049745608769a37a6952b903112716340, (packedPaletteRows 10 0x7004b42028904414220256c80b6085300a95016a02)) [(0x1ba65a1b973a5917952340568690564784b62739394221302a710, (packedPaletteRows 19 0xe022e900f420ba085d011a5009202a88844422a20951029842041116084ec80a60843009d500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x06b4889354b3a92152a05a977546089a3562456113862024310, color 0x2497881465a95a9072536316a63759938672a65104712023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a3b279521674ba356b89671056487ba9753176101223035a20, exclude, color 0x320ab87ab765a6718736a4569582b05632a8b6b021153813270, color 0x0aa9543743687597b236a10356490a67627a967112251023450, exclude, exclude, exclude, exclude, color 0x588ab9156692ba739067a4790684757692ab8ab202113738210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a89193771b332b095942a4687465b7864062a898743112026310, (packedPaletteRows 9 0x154805a1055011a805710438215c0515900ac10)) [(0x023b34787582695231658b5940a869406b149a865612137014230, (packedPaletteRows 14 0x1f10158082a015cc02e500d24038843c301e1213084880a3b40299014c10)), (0x842109b42a5630754b98a4629875697a8606a7915631152012340, (packedPaletteRows 8 0x8e003e02128407140386054140e0896d00))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95884a7369501958b164078a26a9260179465ab125334024130, exclude, exclude, color 0x2841524486930b876377924a96753b9897b5156031152012340, color 0x541946736857089452930768b5073b5869815a8132246023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x076438538a772a949525a60896a609571976356241183013420, exclude, exclude, color 0x45904697a025933651a974687a7435a0a867556231126014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b47283a32898959ab4957a06751907a8a5784315613224014320, (packedPaletteRows 10 0x2f8015802ba405d0406809740239403442121208c80)) [(0x0248387aa237625b9519506747676980495a64185631825014320, (packedPaletteRows 15 0x56202e840341099011c480e2087102a86054242a1093042b68023202d8214c02)), (0x0149285a4237369687a96085b748a960475943a15613225014320, (packedPaletteRows 14 0x2b02178081a100d011e8057108a84844111e084f012b6805b202d8216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x81462035426bb77969785a7935798b95b746156031224014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348b6b738a07a452651a509894872a39ba5312b75621145013240, (packedPaletteRows 14 0x308078103c0425201a600d140688834421a208d1027842041125a010c02)) [(0x24bb082587678493561967b094a7396b8a581b325631142012340, (packedPaletteRows 11 0x6402b0049480aa0134902a404712008823410aa0252c10))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x346518368b57266aba759ab7720a482451ab397021843043260, exclude, color 0x436608455978b489707235a6b2a608238b1567912114303ab40, color 0x45129746768069a8032b5791083476356b849b8132215053410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x847b02249a7a64b3651087656b99b873aa23768b5631142012340, (packedPaletteRows 12 0x8c4046022a8041140088254408a1213044980a0c0495900ac02)) [(0x028b948579495b379612b867645367b85ab312695631142012340, (packedPaletteRows 16 0xc2006042b0045480aa0144a02a405310898825440921815042a8092b20298210c02)), (0x136a2a895792846b7953b74045660b27a78295360704113435210, (packedPaletteRows 15 0xe20229007420a94054902a404512088484421260a13044580a4b202d8210c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0327815a649ba3ab5857087b94085b647538956213142042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5730564183a9081464324789337a489b70827b5b912215025630, (packedPaletteRows 7 0x56102b020b48079404c90061093042)) [(0x8a3a649b2b671940894750b293b6808547672a544512281016a30, (packedPaletteRows 11 0x1e802a90154205a0855010e600728068812c24060a0f012)), (0xa387934ab8292540315740985156b0854677529a6912731018230, (packedPaletteRows 15 0x56202b0809810ac045d202e500524089014c48262113104b8605c242e1089012))] [reject 0, reject 0, exclude, color 0x3674b04995387b8aab71983464869a678651a56021553013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09674289287a85104a56156a7933a7590b143a785634228013420, (packedPaletteRows 12 0xbc014d20268413402498034901a405710238425c10860297012)) [(0x39140732894a608522747a39b58a8974048596a15621153013420, (packedPaletteRows 11 0x5e020f0053420aa0234902e210d0c0884834141a088f012)), (0x39644732297870b56869b038a580864971859a465621153013420, (packedPaletteRows 12 0xac041e0092a00f240190124482e22050c0b8483c10ae0283012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x891726324756307aa895a89465a947392845175001162412360, exclude, exclude, exclude, color 0x041286924379b56baa28087575098bb59346756313254014320, exclude, exclude, color 0x439071a3678b6498b2351a198547066a42897b6102243723810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4650ab043707815875165349ba8287640724a6389813221326750, (packedPaletteRows 8 0x5d0026022aa015140a89054442a2083012)) [(0x0a287541b34760563b568a43948863a1013546923912275028170, (packedPaletteRows 9 0xf500aa105500ae500f108b8605c24221089044)), (0x0a48857325167433596792809415807937362a54b912216068510, (packedPaletteRows 6 0xe8415410aa0224a0222111102))] [reject 0, reject 0, color 0x54243175786704956a0986589a0149877869368132213023450, exclude, color 0x0737a561b8640a4a785b36481b3780538241a89212365025160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x635734647109839518970565ab0856727695ba821423102b430, color 0x52860b284749738964170b43069a83439672839112557056210, exclude, color 0x7565847605b3396183754934273680826317bab014221421650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb965a438592908a4b61340657a90854678631b495021123a13820, (packedPaletteRows 14 0x2f4017880bc205e041f01134200a024480aa2415110788454412a20450c0)) [(0xa67b49b516235199b634982018a08546786342b55902413238610, (packedPaletteRows 13 0xfa00ac4056102b0203808ac013cc01e500f240790124482e1217084)), (0x1a4697679234918b687345b058b076458853b4692902213837610, (packedPaletteRows 11 0xe20070115480aa1055042a809540298904c4226208f012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x63a0389715719075448a7590369842036842546aa411225623170,
    color 0x214984053692a31253a8756a49a7679388a957615601824014320,
    color 0x7346aa27425870893496350656806547898153a48911223015720,
    color 0x2059719a4a9158037637807269465806a73286a1a431152682350,
    color 0x064568139a9732a4647a5870295720586a7536949813124025310,
    color 0x83521739468708541607419694aa6057252798436a19253023810,
    color 0x0a45989a43163210587576248a973256a89a82956511634024130,
    color 0x1798563237462a48546550a98798a8a96a3297646402117013250,
    color 0x059238a76a1941863374a749805830796948a372761221402a310,
    color 0x62a1835987935078674a96244563745989284731a401152012360,
    color 0x6287349a827950624519605a4560a53849a31872a731182019360,
    color 0x54367604728540189730a869189065487a9581349a21723136520,
    color 0x2037167048598459156470453669aa93708518799a31224823160,
    color 0x8309a268265aa51749139487647570486958713a4701223136520,
    color 0xa63845937a96a0382a028754546308479295718a7011162425360,
    color 0x830427276a965414561589307a55934766349187a901228183420,
    color 0x2398804a4683a16576720a6798356753a02729435914251013480,
    color 0x0914a67248237380525392157a8a48694574a9186531665014320,
    color 0x0865a324496892705796782a2a515978081497655634113013420,
    color 0x4a922067598a783925162a40a7809365783714a96531184014320,
    color 0x68a40937785394a94820715635675a40841625898a12231021430,
    share 0x53aba96275804b1964369085798085467b85163a471122303a120 (packedPaletteRows 2 0xb100b808),
    color 0x248a38a5a362064257164057819745704868697a651233101a230,
    color 0x8275293897a460942a95381065a06751a43516a75614723013420,
    color 0x45a7837298647284a296293569a18056731a65985604113013420,
    color 0x629349382786a2935a157048a85897a5674a56395601124014320,
    color 0x35a86041679752349a06784a743587a0923a49858912136056210,
    color 0x97688556237293a85a2a497545616748031a7268a903112014350,
    color 0x942068a5794953663a08a52787478930612567a95631142012340,
    color 0x95205372a468749a8939678087a03865a43786155614221013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2084] treecertify1096_2084 (by decide +kernel)

private def treecertify1096_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2079a1036543a47934b96ba4724657680a9827a5b913112526340, (packedPaletteRows 14 0xb04014108a01448086204b0c068481c091a024ec20860802c001220a908)) [(0x9a4800392685b743167525184038a507846724694a21531612730, (packedPaletteRows 21 0x13a009c104e022a9015420aa0855012a805724089015c501a1817050b8221b401d8416c10b5805a482d2216908)), (0xa380983915a79a0b26751024866ba706845b18794512532621730, (packedPaletteRows 15 0x56082b0207480ba012ca02e405112088845c40a6180f044b8093b08112206908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x974863923656958451b182740b78547628b455a021331012930, exclude, color 0x8952732a3a670651675b18aba8507846a65b269021331812530, exclude, exclude, exclude, exclude, exclude, color 0x85640b4762875a3266785301b401865474b29b5321317014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x056b8457a749970aa3828a3414827198340394b569212150157a0, (packedPaletteRows 13 0x17a00ac102d200e8057280b9201c80a20a1101266801b08198094b00)) [(0x097b8753164a5793132428a0346865094a3ab4864912152026710, (packedPaletteRows 20 0xbd0035202684134109a015cc01a501724078903c411e204b0c08842441122048ec2066025a48152116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x016a8583579679b839793604372068ba7a618b92125210a1750, color 0x8744963058a07546a5798179a01426853a28695231213613470, exclude, color 0x4863020929a5475a305789865a74398661854a9113221486320, exclude, exclude, exclude, exclude, exclude, color 0x0778351965385b7a38696405426093781367b49212921081350, exclude, exclude, exclude, color 0x08a759165680a93a65387841361a89707963a49221512072650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138538242957b693a5730247a54659a47b87b8a96704112012350, (packedPaletteRows 13 0x158203a021d00ae4811140889044422e180105098124320218412a80)) [(0x5186a4753657086482a927389579aa927649623ab401213013650, (packedPaletteRows 19 0x1e2017040b8084a800d0112601320248901444122109102a84204142a089102486405b080d8214a80)), (0xa4b9469335160754196853018686b2378547a849b801221523760, (packedPaletteRows 14 0x2b4015880ac1056042b01094207a014ca002480f10258095b201d8416c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3577884a4ab053646355068ab19834172637469101226127350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb647531aa32b940787b4207816509874b654926b1621331052430, (packedPaletteRows 15 0x562023040d48099203c80a628130c0a8485421260a05014a6105304218090a80)) [(0x0a27826a647915083a89875426595381740b147949134120523a0, (packedPaletteRows 17 0xd880aa40550426809740269405c808e240510268424c11220256c80b6105b042d8096a80)), (0xa72468633719150869a490572650439678a297a4b813412052310, (packedPaletteRows 14 0x2b40158808a803d0822600928088881440a60a16c80b6102b042d8096a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a23439b96805645b8a4ab52871537401924695283116012380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57b901063968075467144978b8724381690a839b8631225423170, (packedPaletteRows 15 0x2f0017100b8202c025500866013240a9015c422a2049012a6405308298094a80)) [(0x473673a45ab90864b56795371b920186594a925b8921213013670, (packedPaletteRows 17 0x9c006d00260813010f4805940348082281712038811421020a05024a809432019840ea80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x1273673489b585462899462456b98345a571858003112027360, exclude, exclude, color 0xa3695217b46034853b857b768473a596698b448101221056320, color 0x496613849537585765a767a923174098a4819b7102325024160, exclude, color 0x48653a6295a0754ba141986689506894ab9839b301221413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0389584ab671a854461950362a67429805a596386b12123023410, (packedPaletteRows 15 0x1f001f009748099404c9022210f104a8605c242e108f04478123c051d900aa80)) [(0x835a40796387964b4650432716b271890567986ab921213013840, (packedPaletteRows 13 0x15a003a0154c02a501524058882c24160a0b01256405b04298088a80)), (0x4875875939620a4719201359b6893a08547a47686521261013420, (packedPaletteRows 14 0x134009880bc041d2022840728059013c422a2055012b6405b040d8096a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x256648517ab34b4891a6745630795a847ba45a8031221025360, exclude, exclude, exclude, exclude, exclude, color 0x032495a3689650746587329756974850a974687121213013420, exclude, exclude, exclude, color 0x67854138257064620584aa4b0816a457746a39a321213053620, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b842537548ba3a32637106494816a4705b756ba6921683017280, (packedPaletteRows 16 0xbe0056082e90174207a0124808a28131082882144096180b09018121c049d8214c04)) [(0x03641597857904a3122784a594bb843167067b895921265068120, (packedPaletteRows 19 0x56082f0087480aa101d042e808740219802480aa240f0c0b8425c112a0497014a6805b082d8214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x480a6375349a716a8912697428905673538977a021241613840, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0354617a49803136b87967485793148068b4389221256057120, exclude, exclude, exclude, color 0x429756b3537a7b251804298413086b498739b60026165415720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08753815b09634746983294117396450359b7a9221618048520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb74a3529350864186945081767a93b18576589438601224173920, (packedPaletteRows 15 0x16202f0417810bc044d011e8055280a92054808e210104496402308298214c04)) [(0x3591a187630854b678458697683243716907a6439b01225423180, (packedPaletteRows 11 0x160116900b4205a013c80aa2815120a88854422a2097024)), (0x81393a578608744256a06b3576129401687b72986a51213023950, (packedPaletteRows 15 0x260823011740299404c902e4049120388154242a0a05014a8095b202d8408c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x9a76383650a7976252b90a64a9056847517a4b4112332021530, exclude, color 0x56990174575382624876071940589673a7649b6132312024510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07642835a3974906b549398647874175a8096ba55621513013240, (packedPaletteRows 13 0x15880bc1055201e840f402298054a00a2805120288154242e0487012)) [(0x61a0b3619756085445a734098679a20179553b878a81223723160, (packedPaletteRows 17 0x179006c1036022ea0134801a104ca02a480b202b8a024482e2217108b8824c300e1209024)), (0xa754b0822937085487ba3294864871967409463a6b51213013520, (packedPaletteRows 15 0x56802b1007810ac043d041e805730059402c80ae2817110b8845c412e2051024))] [reject 0, reject 0, reject 0, exclude, color 0x897230a423765ba65429375a7945b79615a6b56014213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0927853bb97aa9427812173063a3480579a4b3985621551013420, (packedPaletteRows 9 0x178804a0144c012405114068845c302e1217084)) [(0x24b7049368a59a848915167ba5b305796a87b9a55631221013420, (packedPaletteRows 13 0x17a002c8016202b010d4804a10250112804d28008a004440e1093050)), (0x092775a369744968a8621830b3934805796836b75621551013420, (packedPaletteRows 10 0x2b04178089a0114a00a481120248a03c481e2115024))] [reject 0, reject 0, reject 0, color 0x09b345828936862271a1940a4b84059a6a43856321551014320, exclude, exclude, exclude, exclude, color 0x0236b5883694b05658394b8ba9587649a0456a9112321021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08275289b640719589265a5b34795b607b9a856431271013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x816a204956970852974751a679aa36847503a469b521331034820, (packedPaletteRows 9 0x118804c080d200a600b280288814422a0893024)) [(0x8b4720496b85085217a4517676a3506478b57a899a21331634820, (packedPaletteRows 12 0x3c025d402a82174022980049012404511028845424020a15014)), (0x95a4309b4ab308528623648776a15a896b0b85296b21312014530, (packedPaletteRows 10 0x27400f8084a400d012a481520238903c42121097012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x437a0784b7856ba506b37a85239150488513465112426023170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa74b1048b639a8972b28694069704b396a78936b5632112024310, (packedPaletteRows 7 0x5680072015810ac043d009240570c0)) [(0x853940621526797319a781609ba0a73b56964853b6213b108a520, (packedPaletteRows 16 0x4c8046082301118045a10550412600728048a02448122209108488254240a0a15012)), (0x05386584a69b75139a476180b492670984384ab97921351036250, (packedPaletteRows 13 0x178081a104c900e404d10828823440aa1809090a84224140a0885024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79032582366835a679598b4745631ba9086b671a1b04112472350, (packedPaletteRows 12 0x8c4056081f010f804aa102d04268057202288824420a2047024)) [(0x092336873b49067219186297b57a97b45606b7535641251013420, (packedPaletteRows 14 0x2f01158048a40550126804528049201c420e20910c0884254112a0495014)), (0x2b6a9484a34706a71b10687a357087ab5437456b5631221013420, (packedPaletteRows 11 0x162022901330089404c5026241311098844c412620510c0))] [reject 0, reject 0, reject 0, exclude, color 0x9247037ba6ab23198a574829a076395b61ba956143621014320, exclude, color 0x5049252869073749867086713069741585764a8131228145320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x2873960187695754a4691304a698aa43879534784501221a23760,
    color 0x47325a086972374a124981258933a9546876a97356015a1013420,
    color 0x7360a23812a85704481a8049366954068979764aa511223973120,
    color 0x4a659314a37893047a89056727805279a38837546812124025310,
    color 0x3674a78565a870568904139689a20947538a49179112321024560,
    color 0x02695397671aa40584a53176984a8598a46705647812321021530,
    color 0x657823a4391507647a85243085459046829a69879811213023650,
    color 0x074a853489a642a71a2792183033790584a683975621551013420,
    color 0x75a4527a2638076414650158a8463809574943878931221013620,
    color 0x67a01309a83597644639541025840279856596a78712123423a10,
    color 0x891a603774a859238509246a5794a763098349876512612024310,
    color 0x87423069675896541398a9123025a0a2497568755641371012430,
    color 0x2589164873655464a93507a687a4a90875197a38a001223123960,
    color 0x3674a9376958048a4540513775802145698285699811223023a70,
    color 0x7584398a750874456aa2309569510a42697347869621213013450,
    color 0x7a65102391340792a264297864465384a567086a8453112075390,
    color 0x7334285962a55704a6171043864965a384986a479a01221813520,
    color 0x743a62792835580445a80367a9403859674957a88611221013520,
    color 0x2338879a49720745a670a2896539450a873a84565611251013420,
    color 0x6005a75436381748738a364054921805497941857912623a25160,
    color 0x231875395aa9047a19907386658048a75618976a5641223013420,
    color 0x823475364a7567a928a99760285649865341482aa903112014370,
    color 0x48853679732a67049714106895504528967594a2a921331012430,
    color 0x73492486a25357041865136886a35a78694648979a01221013520,
    color 0x4889a0319375547a547469102750a28496539a686512123023a10,
    share 0x23a88a634975b664b505a9b8b975b80a39235746961211602a310 (packedPaletteRows 0 0x0),
    color 0x6375928629a46757a832754929a1487a2609463a4801513013650,
    color 0x840a7928a667359268791240a7510543a764356856312a8014320,
    color 0x65106a813904863497a9854256498435a60758964723112025310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2114] treecertify1096_2114 (by decide +kernel)

private def treecertify1096_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x47997134a583358a85b90567a67ba09782a3b5946b12124024310, (packedPaletteRows 11 0x46081e900540219800c482e208b08408285c051d4046920)) [(0x45b631604847319bba87065879a23896792783a4a710225924310, (packedPaletteRows 20 0x5e00260206a00b4805a102d009a500d24069010c480621070c0b8124c04ada010c20b601428099210c902)), (0x5973b764a8a5a4194319065712b6234582956834b410827026310, (packedPaletteRows 16 0x5c044d04268087280789004441e204d084a82814108d840ec02a5804a80992110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x694892315a462138a06582ab328697b853694ab410125095310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a82345a3142a08675a159867b879867204275a5614331021430, (packedPaletteRows 12 0xbc04350822405710898824c210a0a13024b6405b08258212a80)) [(0x23465b93781a81a997560a74b3a351675a84a7655610224024130, (packedPaletteRows 18 0x2704175003a401d082e600d280892044502e2401110b8845c411e1811042181223202d8410a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb319a26429886344385650757a7493a8673a4a4180221071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa67993067a8532938750498274561473a664582210112546390, color 0x2734a89659771388a560934a698754784685756110226024130, color 0x28630a48451793b95b87568a9616ba494975b56310228021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3157406927ba98a6498580a457b6789b2a8267595621415012340, (packedPaletteRows 17 0x7c003d001e200f04078021a0114a0022801104884834091a0296c8096105304115016a02)) [(0x42995b6a7856379aa73802759658a319463b421a1610412042350, (packedPaletteRows 17 0x98202a4045012e600724099015c502e2401110b8821c301e109101486404b00a15006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x214956a48b73891a9b37986478b42a38627ab56013216024310, exclude, exclude, exclude, color 0x56907083615a96b98548175a342478692867b74130221321650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3bb909847862a6b4568a437a827961927138b7a110423023940, exclude, color 0x83a4b321518679b67075962567543875863a446210412085310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x172b425a8743a68536949a64456067a5868359725903112012340, (packedPaletteRows 19 0x5e800700514807a103d042e6011280b9205c808e241309098285410a60284c80b61043009d5010a02)) [(0x813a296745a906476482278539a748693b7945865601215013420, (packedPaletteRows 17 0x11a008c045e00868055240a9014c500e211710228485c109e049701236405b080d8044a80)), (0x2139b352a7b3047865948625b8974b58349758615601276013420, (packedPaletteRows 17 0x158802c102600aa90034208a084ca026480d12038841c40aa1815090a84253080d8054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x254967aa135045937a48642456975a68239a579103112026340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0291398aab395b044587b51a38b743860ba784936512125023410, (packedPaletteRows 15 0x55200a805311098843c4116180f08488282c109e048cc806608330099500ca02)) [(0x37958639178aa179450b1a3894b24856782a75b9ba10223023510, (packedPaletteRows 15 0x2e800f004d5007a1034c016480d140088834421a204cc806608330099500ca02)), (0x3169a09668a3817945b57816a932847637238a595710225023410, (packedPaletteRows 13 0x178104a105d041e4041110b8485c142e029701246402300915008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72b630a34a9b7480a3985625894ab795a472b59110123723410, exclude, exclude, color 0x39940a5a86156894516893a726456b6578b248a210123023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1286043887697b65a592b3794839594a265457965620117014230, (packedPaletteRows 13 0x15820bc0855082e8201110b84844212e0297012b6805320218414c10)) [(0x4379638b2b571643789a012965a278a59b7b62785650b31012430, (packedPaletteRows 15 0x2700131009820ac0414a026480d120088834421a208508418215c04a58402c10)), (0x148a02b987537b42b5a86327a529393ab483758b5640115013420, (packedPaletteRows 15 0x5e0812900d4109a0244a01e480111068484c211a0a13024680a3404ada014c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x59bb038a94876a879371ba57458a17b9237464a110223023850, exclude, exclude, exclude, exclude, exclude, color 0x4328567a746a8289a70149669217856a9a37856013554014320, exclude, exclude, color 0x0954228a6a867798b47395063786032a17ab656321415013240, color 0x53b068aa759371b896728796a9a37a512b4656b120236025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6452786ba4718397a03295678b1b47588b1453791205130324a0, (packedPaletteRows 17 0xdc00ac0856021a90074206a023500a24041110288414410a20490c0b8480c21118406c10)) [(0x4897153935b6a7976b031648ab4247685567b8396810223025710, (packedPaletteRows 15 0x26082b01098028a402c8086280312008880c422e181705098125308298214c02))] [exclude, exclude, exclude, color 0x73506186729b92748a963a48294a8593645a785120513034210, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x871243698b66a95096a47ab74a873b37489a156130229014320, color 0x13a9475497aa5760b952664b8236919261a375623014a012340, exclude, exclude, color 0xb3594103474b5a9875361178265748425ba978a010223723910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x019273378667a24b2983a049ba6962a87a2798b65641413013240, (packedPaletteRows 11 0x460406805520278903c4226109105056402b0815820ac02)) [(0x128ab46a979824847609153a32773859645a69175630521013420, (packedPaletteRows 16 0x1c105d400a901324049015c502e2401110b8845c412e204d0c086403b08218210c02)), (0x1a273987356a842985b407a945605a94898734525603112427310, (packedPaletteRows 20 0xae000e202f0215420ba085500a2500d24099011c482e220d0c0b84834141a0857014b8095b202d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x873a243699b8775860259b661575b829b631756140412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb539456717349b85834a04718a6a3289675a8b767810221021940, (packedPaletteRows 12 0xbc405e082f020d8085a101c900e404914008882442261813042)) [(0x956501633a97749228a7b7824a4658ba19518b69ab30112085370, (packedPaletteRows 12 0x9d00160813010b4802a1034a002220910838605c240e1097050)), (0x1ab4076828b53694624a859462465953a8b5928a7930112015340, (packedPaletteRows 10 0x2f40054808a085cc00e481720208881c3026108d024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3a95b5059b77861286401986264ab89a1765486120332129530, exclude, exclude, exclude, color 0x820b053458165a9463178a09aba043595a984b9132128423510, exclude, exclude, exclude, exclude, exclude, color 0x97320764a350837a764845926615a6303981756125412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x126907943268a7549b48765bb8a4837618473b695630125013420, (packedPaletteRows 11 0xe800704038022a8054900222150c0a8284410a60491012)) [(0x7824406863a9a6929542b35019b09a4b6381b54a5621513013420, (packedPaletteRows 13 0xfa007c803e201f040f8087c0145202284114043a0154902e1217050)), (0x48a72b357259184668b90785b3a946b53359b8765610221013420, (packedPaletteRows 14 0x1340098804c1026009e900d4208a0254a02a480720208883c21060853014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14783ab28b59b6872902a469695a1635894857ab5630214014320, (packedPaletteRows 12 0x7d000e020700494809a011cc02e480714008881c40aa1095024)) [(0x1464036227588b73ab9578b2794b3a48638a75645620115014320, (packedPaletteRows 10 0x70053410ba0234a00e404111098484c14260293012)), (0x18490b6a6547389a25ba2795a48793ba497a34b65630116014320, (packedPaletteRows 9 0x38028a4045041e8091402289004440e180f024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x37245299ba817b6a840967869784ba876b49156012331014230, color 0x2393784a95178938a01968a44a5792587236465160276024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a4283956b72152b40a8a7998b63149b163556325164014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a4718b5799a75ba63098a4b6b4349a7584936275630112024310, (packedPaletteRows 8 0x1c8016080b021540289010444220857024)) [(0x16a923a0b75b6934570598674658795b497354a27a20112412360, (packedPaletteRows 8 0x1c013508028211404a9405c24221087024)), (0x6784034a35a9864961150947b75256783528673a9810221325640, (packedPaletteRows 8 0xbc043d08026011280b8845430060a03012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x39870794b71b569282b5460a560b57184856756112334024130, color 0x45975723468478a49126850a93895a7836159260132310a1740, exclude, exclude, color 0x8469563947a854503798657423a764328174aa6110228023190, color 0x698787536b71a43735a41ab4486570256419854012321028630, exclude, color 0x6a3540b3687795608734582a12758945b7162b7210314824630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13b79a786397a9508a6b269895a4372468b7956430112024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12670539b47a38b89a9278a64568a976ba3687245640112024310, (packedPaletteRows 12 0x1c405e082b00474802a1045010e501712008881c21260a13012)) [(0x9a63b9178a75838a2302579a45637ab5828375945640112024310, (packedPaletteRows 14 0x710138209c045500ae600d28069203480ae281712008885c422e2045042)), (0x284a157139936ab368079a626593b7495a9263545640112024310, (packedPaletteRows 9 0x58207a40450422809140279405c4802220f0c0))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2469388679a535ba75807b6a7345868375614a7110221096320, exclude, exclude, color 0x1b8475826934a7248a095724568356367925829037112016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4187220655a43837973869a2a9735986783764956501214014320,
    color 0x792340a85378a69248522647956546398593718a8110112067340,
    color 0x47987314a6a9059865380567a8756037823865a49a12124024310,
    color 0x43a72017574a64a89629836556a86954a93548a76510213023410,
    color 0x0597343a476189039a173846a7a69278960286a96511224024130,
    color 0x12387a597896457365a40942a69488597a2736855630112012340,
    color 0x25743698a86981353a1701a549494a387793a4686510226024310,
    color 0x3a964143178a57838a29254945697a53828395a67600112024310,
    color 0x346978735a36785945091a86a1928476382946a76510225023410,
    color 0x74263a9498658a26350978245461873a581a7256a530112017340,
    color 0x147803a7823529565682a924789a6768a35459a66530114014320,
    color 0x12760349748a598237a952689a64683975897a646530115014320,
    color 0x8975034693471a3415716a83a692587a452a47896a10223029510,
    color 0x2a463739271a285a8601586797a83547a78159436540621013420,
    color 0x46a2715998a46387894a53901a356234657753420a10261721490,
    color 0x7392086424a78695a9574a8397615a62535782165610413013240,
    color 0x7a38243a92648605564905a9a380563a749817a66511229013420,
    color 0x859a06a84237542a4563798127378456a3146785a910621013420,
    color 0x29950658373675673151a3488a478a649486a917a410221029650,
    color 0x8a351813979a78a28607294564573a598297436a5640112024310,
    color 0x86349a20a815295657a6039874497751346463756510328748120,
    color 0x2983087242a537689485a56479a7139a2675a9185610416012340,
    color 0x741a25636289487a98543a59a9839047883179565601226013420,
    color 0x72470369a6916874549a318585a285764394a8265810123023710,
    share 0x8a63549b4749769628275038a93b765a47b68a293810112025610 (packedPaletteRows 0 0x0),
    color 0x6a53243756789a948709462546583a967289736aa510112082340,
    color 0x19034a4859a783376280752975663975494837565621218014320,
    color 0x98013519a48a76a38974685245664a859375649a5620112024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2116] treecertify1096_2116 (by decide +kernel)

private def treecertify1096_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9136a3840b8784932765091445a507648742165aa012732521630, (packedPaletteRows 21 0xda009c104e02270057480694044900e21170c0b848441096028f012b68033082d8050b00b501424821210c902)) [(0x0499683b1384650a27651a47a575067487b28a96ba12332721930, (packedPaletteRows 17 0x9c000d00464006820b4044a014cc0265011140889044421a180b01418094b40258410a02)), (0x854953a187860b642765a975b9467054816b79844b12332021630, (packedPaletteRows 20 0x3c804608230105420aa082d00a6501324019015c421e1815090a80a0c04a9a014b0055015248292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b94386a7432ab962398201b97189460ba4a8795613672021430, (packedPaletteRows 9 0x158801a021c4222120504256402b0815808aa80)) [(0x078973a4a531280b6a578156b281b2675804b67a561362a021430, (packedPaletteRows 17 0x13a007a0825008e601328099204c808e2407108a86044240a08510124640230811808aa80)), (0x23b790a39841648ba45681b6b391584a7b94689a5610226021430, (packedPaletteRows 12 0x7d0056080b00874803a101d041e600f280790104411d900ec20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x234857898b70a356725910a534056847a9b254911b732021830, exclude, exclude, exclude, exclude, color 0x324876218757b96698b59a574098b5769b68756012331031420, exclude, color 0x314a7b4783b652987b56165a8095a4b7425ba56012732021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09672842175069a3721a7a2518765a4036a4556413883031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x127a434b9352098b75826978b958ba795483795a5602113013420, (packedPaletteRows 15 0x56802f01038026a0854c02a4807110684824109a028d01276405308115010a02)) [(0x328ba6949b430836715857184651357a484a1759a502162024360, (packedPaletteRows 14 0x2710078203c0135400a8405402b9804ca02e481720298600c212d900ea80)), (0x12ba49466a37083573a186b14653547695873264b502152084310, (packedPaletteRows 19 0xe801f04135002a401508228213300a9205480a6280f12098844c40a20292c8096103b009d5012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2418a08669a197a4a42739181b834569a75639825630552023410, (packedPaletteRows 18 0x2f008f802ba022500a6480110438485c212e0897024b80a3c049d9002c2076025b00a55014a02)) [(0x1246a784859ba852b9569ba63086b49a14ba19685620125013420, (packedPaletteRows 16 0x1c103d401e600f14078903c4402208f102a86024108d9008c2036021b008d5006a02)), (0x4b23797aa514193829368a476034897a578965a25610512024310, (packedPaletteRows 16 0xbe005620130057500ba405d08228217404ba011ca00e405311008824300955010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21364b4779a185a6459738a780596478a3a689455610223023410, (packedPaletteRows 15 0x16010b00575001a085cc02e2817110b88404412e2046c80b6025b00a55010a02)) [(0x21b657498374a1854a9631b76095a64b2349256a5610273023410, (packedPaletteRows 17 0x118808a401d00a2501524078a05c4202208f102a8604424221086c8086024300a95010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05843b5a3977602b792784988714b5905a98b26121332014530, exclude, exclude, exclude, exclude, color 0x0398685a6517a0b461b435297a46503a46b2884215123023610, exclude, color 0x794606828378ab6b79494a30849756ab497386a131221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138a03a24a59286bb92589b26597b6489a19b8535640163013420, (packedPaletteRows 14 0x7040f8043a403d012a480110448603c211e088f024780a3b401d9004c20)) [(0x43b80357784215ab92a82863659b714985aa6b7556102b3013420, (packedPaletteRows 9 0x98207a404d080e804511008823c2429840ec04)), (0x138b0ab24376275a9748826565779a48b61a638756401a3013420, (packedPaletteRows 9 0x38209a101d042e5013120088214302da012c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb31949063515b34896a2768a8b4a05982146506120236821430, exclude, color 0x481667a3948a9315798264550359682793568b8120214024310, exclude, exclude, color 0x7b448353976742581196863996571840824975a012132026430, exclude, exclude, color 0x128a77249375aa43989255980753896a9a6b765430112012340, exclude, exclude, exclude, exclude, exclude, color 0x138523a962a8592867532a87091a84566a91856440613013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x473a6718342397569b18568ba09235684926b487b810527024310, (packedPaletteRows 12 0x5c1026021e840d300a9204c809a210110498091b08298086c02)) [(0x83490397a565277b2a1b59256b1a469574961ba35620163013420, (packedPaletteRows 17 0x11c008c803e082301118048c011d201e8409202088254242e10970444821230829808ec02)), (0x573a9726351b574b98284668b091a4653b1653a78420417013520, (packedPaletteRows 12 0x6c043d082e805330098a04c4426210110498815c04a9840cc02))] [exclude, exclude, exclude, color 0x1708b9a3a98b793ab454655437b0a92549ab868032112524310, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa214659b5a49b8a8a26b983870491553681b974120336035120, exclude, exclude, exclude, exclude, color 0x0b2887435479a46795857329407853938b65a65116126023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb83a04342694872567673a7a917968a4549a75185620513013420, (packedPaletteRows 13 0x11c00bc405e082f0103804bc01450806809324008824c301a0246c02)) [(0x4399b823671479684a873ba760b1948767ab84695620213013420, (packedPaletteRows 11 0x1d00ae2817120b88404410a120304256402b0805808ac02)), (0x72a835a38b53841b79b67145669b17034963a4780102152426350, (packedPaletteRows 13 0x98082a101500a64057110586054241a109304298094320298412c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03168986b4805a5b38971796275946802459656143221021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2640b6279458735978b4561b97834559873b4a8310162092360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6582186497353ba8ba4378564b7037915242ab49a910216026380, (packedPaletteRows 12 0x4c044d2016841328039200c5006210110498601c10ae0485012)) [(0x70632a908239183649a697b4a45b687543a374565b10221417320, (packedPaletteRows 9 0xf8807c040501221217084b8225c09260293012)), (0xb92386a542391835a589672859b08576439364757410241016320, (packedPaletteRows 10 0x2f4017880ac105e0112900d41088840441222055024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x257536887399315364582a891072689342769690142140475a0, color 0x36a943841b6759a7a85732659870526a57a49b5120123023410, exclude, color 0x397023575264b9868b4817b29ba186479585656140623013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18b7325424ba78b9491a9a83657098a7ba8936415630221013420, (packedPaletteRows 9 0x17a00ac0125082e404710808823c301e0849024)) [(0x24693a7493b2ba57a59276ba87608647514579635610213013420, (packedPaletteRows 12 0x8c041d40129009420b920044126181309098425c11060855024)), (0x2b478079753805a46814985a396a39750135ab975641221013420, (packedPaletteRows 11 0x16400b10174806a104d041240511408884444122204d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1827965739446a89a2b56a5238a057687345956042119013420, color 0x67593608a312456453a4798a084765a54678947120123823610, exclude, exclude, exclude, color 0x96a8619347406a485073558a2475684538796b7101223523410, color 0x1873b32797b5a98522978a590a597b6a31845564401a8013420, color 0x4170345289a9275a279752389668745959a8156310a83013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2489043598b41b93a778a66abb396a8543b7a8615610221014320, (packedPaletteRows 8 0x2c80162012804720208823c242e048f014)) [(0x2378094b6b85a4794ab9678a597a846b3147938a5610221013420, (packedPaletteRows 11 0x16400b1007480ba0834a02a4801104a8600c10a60483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x904a31698a5864765217974a670948579182aa5120332821630, exclude, exclude, color 0x035a78b461774039a8a5ba362874ab50b26a765142531021430, exclude, color 0x24b90a793868357397b4a407384ab9a874b9556151225024310, color 0x218949b3764768aa7a96ba4a7380b6984a63756031221014320, color 0x03a7386681442b782ab297b2705a86756b48356141553023410, color 0x239a9a1ab65614669b376510b89a54835b49a58015223023160, exclude, exclude, exclude, color 0x17b5437b465824a9678a9304965ab3835794b56220118013420, exclude, color 0x23b0a75742a14256b8a63a5893b6a7935647156410b21013420, exclude, exclude, color 0x23597a7b98a639316a5648035b67a47a3451b56410221014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x687443583529179527a49618b079645835963a42ba10312026510, (packedPaletteRows 10 0x1b400d8088a0845009e4049120488404412a1215014)) [(0x568917a0379456a8262745b430698475373469284b10812523610, (packedPaletteRows 9 0x158205c042e0082808728018a00c42261815024)), (0xb686758035291643295b4717a089645739253b78a910312728610, (packedPaletteRows 9 0x17a004c105e022f00894200a023500a25013012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x80b461486a12556ba26743a53a0b85451a9389b120832534160, exclude, exclude, color 0x095962742845724783805a79785460913489765112663031420, exclude, exclude, color 0x25893627b3719674986985407836b9ab3475116014231048720, exclude, exclude, exclude, color 0x65a13ab366798244905a982b0948a3843259a70012415825610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa74926b2383a89971a19b6687038946ba816b3745640221014320, (packedPaletteRows 10 0x2b1015808ac013d201e820f404392004412e1811012)) [(0x2849abb8467305951619576a9045839763175468563b221014320, (packedPaletteRows 13 0x58800c025d2022841530079203c502a2415110a8825440ae1081014)), (0x29630b39b8ba95a8357a844568053a6b91784a365641221014320, (packedPaletteRows 12 0x2c40560826840f4101a0134a0022801110784844112e084f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa348521875b79836975865071638496b7931496120412042350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x091a73674349608a782540a68a956074824a61955912332821730,
    color 0x73491087365a26175916a54a9a26493788324a576510825024310,
    color 0x4325908177a46a2a947635915a3569478864395a6510812023410,
    color 0x031768a94a73840594865971a75295487a0245986513221021430,
    color 0x378427492a5885a9a468923765219475a19375485600113013420,
    color 0x296530498751386aa8154a764098a47357a348596511226024310,
    color 0x17a269348327497598655aa72304a967854938a76502115013420,
    color 0x0234684a8a135906459a6537972934a60a9675286511825023410,
    color 0x21a7438a89315497413597a874075a286652847a5601923023410,
    color 0x69250156796437284a788345289578a146934796a410123035720,
    color 0x71a8037934576a49626258a28814a6579953647a5620913013420,
    color 0x4859610a34385757a99146a83029856372a657937610224324510,
    color 0x12a7489541749aa89183676350957364a4276a595630152023410,
    color 0xa96802a957833a62914385792654568a973374567410721018a20,
    color 0x96840392a27547582a4773895167a469538594166510213013420,
    color 0x38870923724624895a746596aa4358769419576a6510521013420,
    color 0x23390854654246987a7a299a7a486759381953765610281013420,
    color 0x943867a03726157a358296514059843674269385a610712529310,
    color 0xa7362829349a37189581765460389a6757159a846540221014320,
    color 0x9829046762a33a57a7184328839567a4839453677510261014a20,
    color 0x6978275a32a946051a848397a5673689594158765601221013420,
    color 0x3a780325678a4692a56497857145a987681496535620113013420,
    color 0x065a789137a829545493a682645209867a4863756910123723410,
    share 0xb694750a4623b532a953674a307983654692547aab10112724910 (packedPaletteRows 0 0x0),
    color 0x859793294a4658742a6a73a82316470981a346795602115013420,
    color 0x120749783482a5a9529a822534086a97564985735631661013420,
    color 0x79039637424a78a472865a6581a8459679154a635620113013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2128] treecertify1096_2128 (by decide +kernel)

private def treecertify1096_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa438b269b8a0548994ba3905415841507866a5387012223136a40, (packedPaletteRows 10 0x2b081342009203480ae181709018121b081d8216a40)) [(0x4a3b998a8670857137952506935621506877b89a6012443132840, (packedPaletteRows 16 0xae005e802a90154202a0855011e8057300b940049026211310418120c050a024ec20)), (0x406875497b515479ba96297860a823508719826b6012336132540, (packedPaletteRows 11 0x26081302098082a0844a016241510818605c09298416a40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x395186ab8742470a4987a025b87048ba7b76a4515621335031420, (packedPaletteRows 16 0xac081e00a6a0134809a084d01268043300292034501a240d11068821430158410a02)) [(0x0396818a4a9b73587a6ba5b720527065886423a99b23114062310, (packedPaletteRows 12 0x3a1015012e48090c048485c112e085501496102b0411804ea40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x94325675747085637946a5023b0284674a698ab121113032450, exclude, exclude, exclude, exclude, color 0x089631792428547a3596538a054a0967746a97a121623051420, exclude, color 0x47650379803a13852a2497651865a06a1947597213214054320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9644812383b3508973562a64b790756485286479a601112972530, (packedPaletteRows 13 0x13820bc04050112500b202b8840c408a1207050b6105b00954814a02)) [(0xa4b3483528708ba596a7529675b1067586158237b903112612340, (packedPaletteRows 14 0x2b400f808ac0125401290094204a08049022241110898125b082d8048a40)), (0x4398a217a590865473891763956b68a4567a14985601223031420, (packedPaletteRows 14 0x138009a00ba021d00a25017104a84804111e0497014b6105b00ad4816a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0315476956570b6a2247849aa7b68087b254668132213043510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5676438a8a90272a64295b47058647a8351b61b231113053820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa39250174689018bb883b425645746a501654a395821263034120, (packedPaletteRows 16 0xae0056802b02158083a103d0126481314098603c111e048f01488093b041d8056a02)) [(0x8b615a244789b2067330591a64509b85423476585912163034210, (packedPaletteRows 19 0x4700230115500ba405d082e8217402a9804c902a2115104a8814c300e0a1304278125300ad480ea02)), (0x83a1524746890285b9a3509764508965479246a85612163034210, (packedPaletteRows 14 0x23010f8023a101d00865013240a88854242e0495014b6085b00ad480aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x359507aa4140b27821b345664578b9407b63996212173035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a773158b4a2439ab30284574565076493425a868b08112625310, (packedPaletteRows 13 0xd8209a1055042a808740279403c80a624170c0b8483b081d8052a02)) [(0x9320a68989b46a276515407bb61507846781549aab31532721830, (packedPaletteRows 14 0x340138209c084e020e901128009205c421a20490c078211304098050a02)), (0x6b21884038b764276540a15294b506847a5147b80931532721630, (packedPaletteRows 15 0x5f001b0047480ba105d042e8095202889044422a204f0c0a821530409804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037865294b6a6b47539a28479094b7a09b6b61831921113032540, (packedPaletteRows 17 0x158405a1044c0125015240689034422a1805090a8285410960485014b8092b401d8410c10)) [(0x194670b826939a5b4539082a54876ba2069a538b5623115012340, (packedPaletteRows 12 0x7a804d009e600724078a024481e220f10478815c0911a010c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b9306b6a874a9b87340a427848a80aba873656223116012340, color 0x4713956b450871325a8047953a7905ba917b5ab821234024130, exclude, color 0x049b52762951487a93674506185608394567878132314036210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x094838576891952361497036b7a726b98a5b64725621354024130, (packedPaletteRows 13 0x17808ac014d008e6011202b884242406084f024a8095308298216c02)) [(0xb13a9a8149b637276572a05934b50784685b94210901532721830, (packedPaletteRows 18 0x2f04178108c0125200a8409280890134502624131089882243012120d04278094340198404c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8947a593a46082316a063974980845727289456121356024130, exclude, exclude, color 0x892a31b3b96752765b582b5950684716758b979001332821630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7362097843a89b524485360395b579918562756142718013240, color 0xa4793746584638725289538a560847268517409101932b21630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b4939a2880b65478a79a0646850679b2257683b5623114042310, (packedPaletteRows 12 0xbe001d402e901328099011c482a180f09078284411298208c02)) [(0x04316a8973895a7258291057973b8704aa5721485641235021430, (packedPaletteRows 19 0x56009aa009480ba0244a02a404d140689034441a210d10468811c302e0897024280a5b082d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a289b8995a634a98b12017235049a451ab8356241358031420, exclude, color 0x0348bb8556974a5732b61703846508b37653474121287061520, exclude, color 0x023874972895693a69057672a49078758614356141325031420, color 0x357935784697a45810ab5ab8084167b74128928102223613450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x490836a7654705b88a49250894574180657ba596a923112612340, (packedPaletteRows 12 0x3a804d010e601720238a01c480a2207102786014241e0857012)) [(0x7359469765808b348b4a240895a5b180657b35769023112612340, (packedPaletteRows 9 0xf8207c041d08126001240288824420a1217012)), (0x308749a198574b0a68452617b8156b58670a4b955021332621430, (packedPaletteRows 12 0x3c804d202e8093280890124411e181309028283c10ae0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56a34a084b0749a265b0752986708b4645168ab121332821430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085a35486b424708b87a1756ab696b54047561987621332021430, (packedPaletteRows 6 0xf201140498821410a60493014)) [(0x91ba63483845890b2675a17274a0576488b219a44701332621930, (packedPaletteRows 12 0x5c2016082e600b240688834421a204b0c0a8482c14160855014)), (0x798a43a135708964267517656b8560748a5b6924b421332021930, (packedPaletteRows 14 0x3080f8087c0125402690134209a0224c0225011202488404142a0843012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x753529727646905468531938036857684b379a9101224143620, color 0x521649a735706b96741a263b07584692b7645ab301532421730, exclude, exclude, exclude, exclude, color 0x29401b346775648634a581a36583605b9a736a810a221591420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85a43ab1b47209866515609476408654747159a29b21332021830, (packedPaletteRows 8 0x8d001e4023004b480a9403c422e1817090)) [(0x7589a31434725b06659067b4b490867451b768924621332021830, (packedPaletteRows 20 0x8d0056401f01155005a404d0416805530089404490064055140a89054442a2115104a8814c24260283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9871360a9b56a874534b28078b9b676b8974520025114543610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032396b5a79804a2981872636758a754045871a95641259031420, (packedPaletteRows 11 0x56082e90074201a081d010e8045280490154481e1817090)) [(0x02a371694396088263183972976485790b5198465641552021430, (packedPaletteRows 13 0x15a00bc0115009e6015280a92054809e240f10238605c10920497012)), (0x785a43957054863479604529b971607582198637a823112012340, (packedPaletteRows 7 0x36042f01114803a104ca0164049108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1ba487634a568387560a2b78798b45254b73856032116042310, exclude, color 0x9a6592ba47b39589b43707640675483b415a6ba101223761520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7964932788a0a364513904a86451a0589a8214958523162012360,
    color 0x2a548079665a958943902a875647380a6638a1241431112026350,
    color 0x839654a898320a67a2530347694a957086a764527611112024530,
    color 0x1267304a834a893747a6097864542803a3a987626592116012340,
    color 0x7432987469590a643a65021a735a8054984a19755611283031420,
    color 0x5466030532492785a879497087405764879a12462a11332861530,
    color 0x28713417546904589a0a2637a687506484598a216831352021430,
    color 0x738a034949846326751928a56515078468217a949a01a32521730,
    color 0x782a03163684098769a428759a95aa49680497565611332021430,
    color 0x213938a7498a638725905164654560847a4869527601732421830,
    color 0x12639042709a83573a78a694845a537903a957626542116012340,
    color 0x372a8469840657a9562780a985906a84594157265611332021430,
    color 0x48a310646599768a7a4332198085709548a98a565621352021430,
    color 0x097413a638a275899a54682950a57068782795415641332021430,
    color 0x4819736a3469078a86252154a5957064827a84566a01332521730,
    color 0x90177314369a40686502487958a6807454a769218521332a21630,
    color 0x259709a846a5377865402798546a74036834612a1631112024350,
    color 0x9587393a520a497295a820414670865475a418796411332028530,
    color 0x9428038535a704a9496767a981a528746a0296855612331012430,
    color 0x577804324898546aa96730a961569a01793418722612253013450,
    color 0x801643783570946867251a457495607489a45127a521332921630,
    color 0x9538608154647529a97634108430756482367a89a912129073510,
    color 0x24431735a58684698275a0295648793563267a589a01112067340,
    color 0x68a5394265470a89a630479296a07564873941861a21113083520,
    color 0x6920a883903a7435747829569a6a53860128759a5647112012340,
    color 0x341370967258945924684a20465a3678987962357201112586340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2180] treecertify1096_2180 (by decide +kernel)

private def treecertify1096_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01493428694a9258278a7b03b593857a04983b4a5612751031420, (packedPaletteRows 12 0xac205e0206900341069405490264057108686034210e048f012)) [(0x013244b6b89893753762a79065878906b539576b5612281031420, (packedPaletteRows 16 0x4a800d2006821728048a024482a220910478425414220855014a8095308298088a40)), (0xb482605a61553b47859217609a8a03946b8367a57912231031420, (packedPaletteRows 9 0x9c00bc0425082a8089402a8422c112a0495014))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04875615539a88a941760968a93076583687575212231031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8296316893a0b73837a9b72646578b41aa4b17985a01142042360, (packedPaletteRows 16 0x2e0046082301054802a0134a02e2215102784204142a084702456102300954806a02)) [(0x69587179a84b46833814065779b247068523b6944a31225025310, (packedPaletteRows 18 0x2f080d8089a404d08268213404198054a022404314008880c422a1815084b8285c112d840ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7164b472789431a590586b89839547638157459301226068320, exclude, exclude, color 0x8234415a4798635b776b0b26975364678ba2556101528024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a345a83409676b30785b768537a66a3751445101221678320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5673145b3480a3648790867967a0243535968242421128075310, (packedPaletteRows 15 0x56082b004b48019805ca01e404312088605c211a048cc20b6024b00a54816a02)) [(0x3788b5a9b2429046a4b6950a10a41983b45938166021325135420, (packedPaletteRows 13 0xfc007a803d201e840f4100a023d00a250170c0861033011d480ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02574686a55860237944379b964573b038b458b121721031620, color 0x572494b89738a04ba8506856b3a2472351a94a4171125027380, color 0x4139528a8470a9138a4636294ab865879254b56012513032410, exclude, color 0xb486a718944ba13ba068753024796592a7364a5291128068310, exclude, color 0x4759586a6b7498a91920a103ba864738a491560221335135420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x329a81a75868049a4664029a407384659741563ab621731031820, (packedPaletteRows 9 0x78082a402c3022084f012b6024b00ad480aa02)) [(0xa7360b1985a56809462a4797a3807645914956380521231431620, (packedPaletteRows 19 0x5610270115804ac015d401e900f4207a015cc0162817110b8845c412e204b05086024b00ad4816a02)), (0x03459286b719a378761a0446568b3a047a3279658712182042310, (packedPaletteRows 16 0x5d001d200e840b28059205480aa20530c068424c1426088d01456022300a94816a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8135b24396874564590768b95478139a53591864a601226071320, (packedPaletteRows 11 0x460823011328079205c42121087042080a1b08298054a02)) [(0x9a87613524934b435a0768b57602439758b639545421128086310, (packedPaletteRows 20 0x9e003e80270413808aa4055042a809540219803ca01e480f202189004442e210d084082843082d8054a02)), (0xba57a21387b4633497065897463084ab716389745901221461320, (packedPaletteRows 13 0x17c00bc045e00aaa011480aa1055042a804d02456102b01158050a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x326857145674ba2538aba5018642796872b34a4102413038750, color 0x987486b75a029a6282a065a2304567983968765141351031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b9324688a908a34173960b5465a380b95192ab87012142512340, (packedPaletteRows 11 0x5f002b0097420394004901a0a15024680a340491a00ec20)) [(0x7953602986503ab4a9381b4846558a3b910b4a252412162015360, (packedPaletteRows 12 0x7e003e401f080f8207c043e012290134109a011ca01a2810c04)), (0x09872439a4337ba9b9576b804561360b8a782b695612142012340, (packedPaletteRows 8 0xbc10552026808f28038210c09060290c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x94125467560483a918a09a59072a4683682a176132351032450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b4768a1835ab9951748501292950683737284565631624024310, (packedPaletteRows 17 0x17c00ba404d082e8217404ba0134c01e500d120388154302a0a05044a821534025808ec02)) [(0x247a70b1b5818985139a5069404397ba8389ba545631225024310, (packedPaletteRows 14 0xb00858024a4045081e601528078a03c481e220d10878815b401d840ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26410ba9ab856b5710549a9672506848359b656331124024310, exclude, exclude, exclude, exclude, color 0x0a41879437905632a894a7562953a7807658256321154024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a524257a037b4908676858097a435937a184b5391221081320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3915678b0a833a8772064560843b56a87639245641152024310, (packedPaletteRows 16 0xbc2016082aa015480aa0134a026481714018903c142e084f01488094b08258096c02)) [(0x532a6a976297481a897680465b803a54984597320701152426310, (packedPaletteRows 16 0x3e005e010e9007420ba02549022404312068823440ae1097044b8123c05098416c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7612947568048b2596735b043195688b56743a9132217083420, exclude, exclude, color 0xb9344ab6601393416058772a8034965263b8476191225025310, color 0x36aa783b4b73518ba48976208b6a37742386b56021164042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02b1973838a09a587b687529a8b73094b7a2856431124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3875495968650a13584361942278a49606a349b912771012850, (packedPaletteRows 8 0xaa1055040a808728039203c40a21811042)) [(0x0a1835bab645706a6378809394126109b5a4b7957921827521680, (packedPaletteRows 11 0x1d402a840730019011c420e208710258601411120849012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xb50246383718574a57b8073a67a05934465373a216218416520, color 0x20708a3a7186a4b56b57094b37b0514a4b57659113226463120, color 0x01985ab59672aa362639b746267039baba16839821551071250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb378264614809a543087556a405ba376651749a731221056320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b9b149347523a09573a0576a5836a59869a85747a21124024310, (packedPaletteRows 14 0x2308118206c015d40129017420ba08350086600d20218901c210a0841014)) [(0x5a6a98304637384a164a0756b9627913832971548701225129360, (packedPaletteRows 11 0x2e082f0115410aa014cc0125013110b8843c30121081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04239743a578604975aa635658857a4048a2756121381021430, color 0x8673041a3bb4a27195807655b940a826857344a321126056310, exclude, exclude, exclude, color 0x73b98a49b8073468b0756ab960749853967848a221125065310, exclude, color 0x493183678909a657aa50727507658939a742856821124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6090a89184b3280a164ab65a7298367507b2a498b731124624310, (packedPaletteRows 12 0x5c0436009e805328039203c80aa240b108a8821c300e084f012)) [(0x84350461b7670b951ba57692827b5936069a73245631124024310, (packedPaletteRows 10 0x2340118408c024600929005404394054442a0a15014)), (0x71a93a676520658a45b8028b950428769257819a9821331041730, (packedPaletteRows 7 0x1e402e820d280b8885c14160297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6762454b84a079ab70856179a051634738a56b44531228081320, (packedPaletteRows 10 0x270417808bc0235080e405510458605421260495014)) [(0x9b472979a348168543087568a137480965a36894a601225157320, (packedPaletteRows 11 0x4e022e9017420ba085d01168049280392034420e1803024)), (0x5743169a734978876a0856b892a9860476958324a621125045310, (packedPaletteRows 9 0x178087a010cc0062401110b8841c300a1087044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x39478526023597839a607296805746b36794865141821031420, exclude, exclude, exclude, exclude, color 0x67154a48072483508762488310947557a31849a321526061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a775408156849146a93608270a254698569823a6921123035410,
    color 0x04779a28a6234a6782949802237583940a76a4956511531031420,
    color 0x67358a412844230a14980576a95025968876a2549531127067310,
    color 0x543847893a670149a6130568892608a472a735646911225025310,
    color 0x1387a3749585962464294845680957a3627a9835a602112017340,
    color 0x08493a74398287066a769a528a9237480473a6986511126023410,
    color 0xa49632602a407354130758854370a5496763a9549811221576320,
    color 0x0234986184519637a5177a4062a4a806235795865631529024310,
    color 0x82343015a49a7575a86790426096472359756a84561192a024310,
    color 0x069718a5574836a38692054a93542709a82397a65621146042310,
    color 0x7a9503453249a883490876965382690a5527a8346a11127027310,
    color 0x3675a24329a908654879085754187304a56968346a11229071320,
    color 0x7339148a4975083a85790567625a0593898a5724a621124024310,
    color 0x7a8304316851067a9816a8a29257893a6396a5275641524024310,
    color 0x033418594672980a5789a79267a249380678a35456a1125024310,
    color 0x50849210679a856a570a62a84376540981385a674621331731520,
    color 0x36604a7585930a4a730876958a209348528315748711227421360,
    color 0xa9436a283678690425839345745084753915a927571216201a860,
    color 0x1685923a2893748a68475706496a439587396154a401221051320,
    color 0xa385274a453397065679098a59086a1357a193546812214014320,
    color 0x83946927a71706a46405184853a408956259a8345612132032a10,
    color 0x457698a158343a19360758a47832079463a682746721125045310,
    color 0x97468a35784536a31653477a92567408962495181801221029630,
    color 0x4317a832780936a95696077590a75943264932a85621146042310,
    color 0x679234278359148496580676a436890a71953784a801225157320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2192] treecertify1096_2192 (by decide +kernel)

private def treecertify1096_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x097384526411762b87742890b595310789b8b953a912354034120, (packedPaletteRows 9 0xd48069405c421a120b0847809330819820cc04)) [(0x063a47251a9b1885793984b027b4890571a94b355612523034120, (packedPaletteRows 16 0xad00354006900d4206a0835011a804f300a92054809e2209084b8224c108d8416c04)), (0x023147a5b16ab99568389b408724980561a649355612523034120, (packedPaletteRows 13 0xf500ba403cc006480f14078903c44122097084a82134048d8416c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0549883b165740692726947845637b980a283965b713112025340, (packedPaletteRows 16 0xac012d4016809540299403c902a4051108a88114141e0847024a8092308298216c02)) [(0x0a47897686554039282754984656379501289376b513112026340, (packedPaletteRows 15 0x570026a015480aa1055042a8095402988444210a0a0b04246105b042d8054a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa784b183ba05694a7035717a647829529734889251213043610, color 0x3678b19b9506885203475165ab8769958734659721213063810, color 0x16b538aa3b682a70a2564456754b682648ba798307112025310, exclude, exclude, exclude, color 0xa85b45ba086b87520693534a1a8724673214846731216023750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x925a63a7819150ba75048976560384795726348a4813412062310, (packedPaletteRows 16 0x9e005e081f00455002a405d080a8211280a9201c481a048ec20b6085b01158056a02)) [(0x078952b83161308a634726585643587b0a354769b612412045310, (packedPaletteRows 16 0x9d003d201e841540299804ca026481520228901440aa085501296104b01218056a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7269b73b17156345a69ab205534867a2964754a013412052310, color 0x93845577a3a60821407635046a58722a48675671312a1025430, exclude, color 0x712866569b73a89205b7959b3745684973286a5013412082310, exclude, exclude, exclude, exclude, exclude, color 0x03281a7685a4b3974756823b76a850842657a56421513032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa34791948ab08656b8b8474ba286795a0627ab499731213023610, (packedPaletteRows 17 0xb8201a801d201684074027940348082280b12018845c140a048501446102301158044a02)) [(0xa473521bb3408558b418677b989035674635974b9401221683520, (packedPaletteRows 11 0x57002b4015820ac0456011b004124068815c21060252c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8a3561447a086629738951a99567a4976234a74201213053610, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78b0124a086b89540575349a30b5481579843a4321217573920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7280a978847150abb462a74ba3504968163a4b895012332134870, (packedPaletteRows 17 0xf8086c014d400a840540299803480a6281310868815c242e0a03042a8125c0519820ac04)) [(0xa2786547b6a3b01548069265103895761743985a9021934134720, (packedPaletteRows 14 0x2b8015808ac02152016601128089202c44121217084b6085b012d804ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5399714a460877a6380251480576948a6234942261213053710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa8934ba7a5580b534798b16258b73a89475a160012324134520, color 0xa32954697a670b5476547136894ba11564a3970021235134a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85a6320a235085b914104796769958647a3a61484731221983520, (packedPaletteRows 15 0x460823010b4205a0134a0024817120388404112a0857024a8095b40118216c04)) [(0x0984a5266732a353a78760ab74b1639b0253b189b921518086270, (packedPaletteRows 12 0xac804d20268403404498024a0124815108a88254408e0250c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03795a454a67013b7857474946132a90b913aa9221265065170, exclude, color 0x83b55267547ba9749a18627910849a57a789b94012123038520, exclude, exclude, exclude, exclude, exclude, color 0x08785149a536a53967340a471640392563948492215180286a0, exclude, exclude, color 0x14a674893b82563875930b9a60347a929726478032118254610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa84963b63085587120a4573b91350a6b876158434521267073120, (packedPaletteRows 13 0x15820ac043e00a2901328099204c809a210509046104b04118092c02)) [(0xa8b57146708626949043a518a645097a235a694bb921213053610, (packedPaletteRows 17 0x78027a8045202284114108a021d0092500f12078883c421e205305076103b042d808ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x28a46a4608756b9390485b3889364a6b5a34174101225153620, exclude, exclude, exclude, color 0x7155a34a72b67603285861427856a9a3b6547ba041213063410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x195308746b7369a283705298465b7a6809428b768945112014350, (packedPaletteRows 8 0xac100e011a901512038221410ae0497014)) [(0x5789a103185308b4296892474650764398527b4a9032112475310, (packedPaletteRows 16 0xac805e082aa00f420a9804480aa2815120688854422a208d09068285c0902028d012)), (0x5a892193185308b47a7820494650754368b97b456032112475310, (packedPaletteRows 9 0x17820aa405d082a8201404890114480a204f050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52830868734639717b94694a0642958342b98a9712351051270, color 0x04523a4958087257958a6a89948167a0376426a112332071450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x234a0498b47705581aa37198156875a4b67a93459b01223523410, (packedPaletteRows 10 0xb00474806a015ca01a4041110a84844211a084d012)) [(0x7853b120178a6839ba0294574656735482ba73969a04112462310, (packedPaletteRows 15 0x2e801f040f8083a104500ae601524059015c502e2217108b88204142a088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08714a945a54098363a1568a732816a0268a965193225021430, exclude, exclude, exclude, color 0x39b92a824a860460634ba4b9678451a8b43595a101223163820, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7408b36898549b560ab6351294a85426859356131226023410, exclude, exclude, color 0x4270576ba89698b02b385857984027385467a56131216023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b18857b463976a914719063a3490587627869435621552023410 (packedPaletteRows 14 0x2b0409480aa101d012e80492809920444822221110838823c240a0855024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x089726a296639a874378a7a843a078699387656114221031420, exclude, exclude, exclude, exclude, color 0x243498a965b1853a689b5770954a6b673941556013221014320, color 0x60b3418b8a547826aa95015648b06a52a458b70231213523410, exclude, exclude, color 0xa5248364457261971901569805a642874639560031283923410, exclude, exclude, exclude, exclude, color 0x28a469a36b0b5690758398a083b92648b95a256131215023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5134738964a085ba2960874b180a456739a56b24a721312024510, (packedPaletteRows 11 0x2e8023008f5009a013cc00e500720278843c40a60851024)) [(0x61973a7646b0855120a496a8984b0a765b59a8277921332024130, (packedPaletteRows 14 0xf200d8086c01252006808340249404c902e2051084b8214409220297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x293b7a684119ba94a619074893682b68b43a25601328a024310, exclude, exclude, color 0x08464656515872940869737839405b35b7821a1123132024560, color 0x45a838994277a2561a96ab39745680861b7a417021331064820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x742b04ba89a8865a3a9b60156680945b2a2b95685031213623410, (packedPaletteRows 12 0x7d003e081f020f8087c023e0092840940209800c420e1207012)) [(0x365219a94085ba4670348694a2ba06759895b3424671213023510, (packedPaletteRows 11 0x2e802300574206a012ca02e240310888813c240a048f012)), (0x34592486308696a7a7b1956a9b483a75675168431801221753420, (packedPaletteRows 13 0x7808bc022520128401240a8885c4122121708408280411260495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x21856a94a3928074a68641907483a548a756256731512024310, color 0x76615a39087b2893b902595b50ba7648953468a241213063710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x08a9746a2457803215a8927359746598a70374956511263034120,
    color 0x63958014a4207692a843897514aa5684075693428721213053610,
    color 0x24368754987a907a963079a85096a548284a23765611213023410,
    color 0x76584243489075961a0738a39389026742a368455911225073610,
    color 0x8263a74597106945693054a38508a3761719835a4512124063720,
    color 0x1846597a759732a5a028469864a93658727384a55603112024310,
    color 0x05744389398970761aa2317815689475a208a5496a21253023410,
    color 0x71a8039568a89476805139a27294a708635294a75641623023410,
    color 0x537a13966085a98780423648a6450872926a98479271213043510,
    color 0x79342a24608645695a8037a87601475a936758418911223053420,
    color 0x30052a8646158169a7873490a697190a486473659812723453120,
    color 0x3a700489a64587981a86719015625897a279a3456941223523410,
    color 0x7aa21365849047948a807965940986572297846a5631213023410,
    color 0x64290317a849847a38756a15642a857608a359627051213623410,
    color 0x354790626a84641712985059a0685479a8a451967821331035420,
    color 0x3a428564809a94872730958597094562aa9763485611213023410,
    color 0x854826753476309463502a687a807945a833a947a312112015460,
    color 0x7a681342459075926730892689a9078a42635847a751213063510,
    color 0x9568037438aa7849a687125055069748a7425a162612332015430,
    color 0x65261748a395704a86796894a0295867489a53427831213023510,
    color 0x30a823a67596086405973a9a54780695156419788912123713420,
    color 0x96143084908569a7370456a59401837597a531485821226763120,
    color 0x390489874567481a73a16915660459a78a7583429a21253023410,
    color 0x8210753a476a9864659380a98078965a2235a6475641213023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2240] treecertify1096_2240 (by decide +kernel)

private def treecertify1096_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0189346a3682976725897015b5772584096497825641331021430, (packedPaletteRows 12 0xac405e022a9013280b88454302a1215084b6404308298214c04)) [(0x094173a85a9201b269a9b436376481569a0624a85631552024130, (packedPaletteRows 19 0x5e082b020f5008a404d009e601128069013c501e240f11078824430121085050b81223202d8210c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x071486b4157a698a759a0693a26095b12ba8756331227021430, color 0x74ab63387b605370b28a7854408519262b68456121357024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x798852b140a947b5a720796839aa4308b914ba356b21537031420, (packedPaletteRows 11 0x1e020690134025980248096209508428285405198406c04)) [(0x8645b28489b4a626a5107692a790314759839b857921336031420, (packedPaletteRows 12 0x8c1046022ea00d40299205c482e221710808820c24020888c20)), (0x8245059687a84546a8107692952371a4058a6795b921336031420, (packedPaletteRows 11 0x46020f0085420a9013c501a1803090a8095b082d8216c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x349a2071854762a85107692568745a6846a9568021331531420, color 0x590a2445965072a4b0682b89340568976ba458b121331631420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7245a651838674b3681973a08762075a8984a25641251021430, (packedPaletteRows 11 0x5e082e841340239203c809224070c068483421260845024)) [(0x0142356756a687039384b9381a87a278560a78465641251021430, (packedPaletteRows 14 0x2f0213420ba0855008e600928098905c440e210f090b82814090a0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x12b4697546a973b3794605724485a5699736a56032112012340, exclude, exclude, exclude, color 0x3a1267b51976a68ba908542794287b1649b5756041335024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x063798544876b928b296013873158067a725856341259021430, color 0x0376981524853693813607aa538a40757546856421721021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a347688519986434793107ab29297540a868a795631551021430, (packedPaletteRows 11 0x5e022aa0154804a1015011e600f108282214090a028d012)) [(0x039849317a4742a36948b78023685b0692aa86b95621551021430, (packedPaletteRows 10 0x6900742099403c902a405711048820c241e088f042)), (0x08943a7a51848293b798107b62b297540a872ba95631551021430, (packedPaletteRows 13 0x15880bc105d08228047300994024500e2407108a84824108a0485014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a78954b3463790868467b5254a85631490293681921112025370, (packedPaletteRows 13 0x17880aa40550422809540279803ca01a241311098845c302e1089012)) [(0x379a4636457108598a09b732a592b90165aba2745621364024130, (packedPaletteRows 7 0x25401e8083240990144482e0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07976353963540769a6584284a8319a024a6719421112028350, exclude, exclude, exclude, color 0x013754a3658975345a091649864720939824679221381086250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a47048b96402786951957682567a894530975a35021321631420, (packedPaletteRows 13 0x7a008c1005402a8403410b9402480ae1803090b84234111a084f024)) [(0x3a470b9b8642578a721807692567684503b94b835021351631420, (packedPaletteRows 11 0x1e802aa003410aa024d0082600928088905c3006120d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x126ab59430945763884076a4568a3745a47825b073112812360, color 0x519687a4043676394706518b374052894759389221521031460, color 0x4798a7146702aa68931782563098647a84b96b9021321631420, exclude, color 0x7434856b987a89413798525686b79430957b650021321631420, exclude, color 0x61546a570869785049287b87837041653485679221339034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4326549139790238a8768a1567297784652768495601531021430,
    color 0x318956854a602378a63440951677a20948364a988921521031a50,
    color 0x384975a18a540297697821957562a974856a24685601331021430,
    color 0x95634781249702563987105a6540a26847948793a821361031250,
    color 0x3746785186921585a7902647a944a597618294855601332024130,
    color 0x5028379a317790859a4614809286440958a275466721331a21530,
    color 0x063849784a6759a95375483a3a6921a786028a695611224024130,
    color 0x36299877970a2485342a7058a86041586794a5935611563031420,
    color 0x3729817a680a729a42251096a85046a89736954a5641381031420,
    color 0x4558397731a07468a94512706986a60a452786549a21331021530,
    color 0x0867a54941373a0539781593a88a62789502a5475641221021430,
    color 0x07789a5345a83479a93453806a842807a59249575611221021430,
    color 0x0867a9484a195837a57348503974270618a259a65611225024130,
    color 0x3a6524897904a87259876025a87047563894397a5611231031420,
    color 0x2984a1a2570328938637109aa58083749a66a9485641621031420,
    color 0x1294436738a3829487a56a7015298576a48a48725601631021430,
    color 0x569478a47920835a83296a3082310a4395734765a521116067420,
    color 0x278a34713a4729066458158a956486975a2a85475601331021430,
    color 0x674694319a85028687a52037832043a7968357467821115053420,
    color 0x648a3a413757649827721968a9827859a604562a5601331021430,
    color 0x947305a2438975876420389aa59497680356a5475612112032410,
    color 0x82657139509847a56330786227978a04521942655641396021430,
    color 0x728341379306a895a66810a9a970a896542298475641231021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2306] treecertify1096_2306 (by decide +kernel)

private def treecertify1096_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x36a8287729407b43a4b31b4a89456b3681797ba25610162012340, (packedPaletteRows 7 0x15401a8053102b84204142a0484c80)) [(0x1436327985b8749aa9b5058426b4629638776b595620115012340, (packedPaletteRows 17 0x15820bc04252012840f40239804ca022481114038901c40820a11042a8121b200d8414c10)), (0x843925b792307a96b49312b6a4654a7b369367b55610172012340, (packedPaletteRows 14 0x2380118808c2046082302118084a4055010a2041050a8120c05298416c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x18355bb847a69454796642790597283a3a97879220114012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062a38993572a6b87459478045679a83687365921641112025340, (packedPaletteRows 13 0x178206a101cc0224047140b8903c112e048b014b6401308298214c02)) [(0x083b24962955b838b7a9604746572b095975a6231541113036240, (packedPaletteRows 18 0x2b02115008a083d0122804530069405c808a2415110a84834212a0a13042a80a532029840ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x19772a82a3307b564a0b5989086a72283695756643115012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58963b47286a74906573983542538132b5148b9110726025470, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1386728ab03ab8974ab264794568937ba29753685640112012340, (packedPaletteRows 12 0xbc080e00aa900742079804c481e210105088125c04a18414c02)) [(0x132928bba807a564b7075984a9646738a784a3b25635112042310, (packedPaletteRows 11 0x56020e840f40289204c80822217090b84204052d840ec10)), (0x187624393b37a5a86502a78445675a839392a8655640112012340, (packedPaletteRows 15 0x5e102b04038029a405c902e28130c0784204142e089704278123b0829820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17388a7273bb3a49698b0492a84569b87a6a936b5620112012340, (packedPaletteRows 6 0x2f080d4207a084442222041050)) [(0x143a965275665874b83a027489a487a9b65872a65690112012340, (packedPaletteRows 12 0x3d005e080a900942039801ca00e480720298904c42020a0f024)), (0x1938a57b76403548694b24a8974567b59a68a3655620112012340, (packedPaletteRows 11 0x5e2026a00f404394054500a2215108b8601424020a0f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176834287b403ba99a17b961a9848276a249a6875620631012430, (packedPaletteRows 10 0x70047500b8881c42221201050482224092e0297012)) [(0xb37828543a904a37917a8759654a98531175398a5620142012340, (packedPaletteRows 11 0x5e802f10178409c105e022f0049480190134420a2041050)), (0x30b58b927a4740a35893a75946513957b91532b469201127123a0, (packedPaletteRows 9 0x17a008a8044c02e50111408888244222204f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x478994514ab25875a0b8926595ba473827a45a7130123023410, exclude, exclude, color 0x17935a684547945b2063ba7989756193614a556220173013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8a61a77168079254524069835893a465589436a6a20112543710, (packedPaletteRows 13 0x17a00bc405e102f0207808bc013d2022808124028483c21260485012)) [(0xba378769864605a74559403173b03a96816593872512221013640, (packedPaletteRows 14 0x2f4017880bc205e042f00515009a4055042a80513004890444216120b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5394b5638b1087546861979187965ba75694326012223043510, exclude, color 0x8b5a81a59b78145104a399373075682b5934769012224743510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b55644704683a67918475969a25678092831568a13221021340, (packedPaletteRows 14 0x2f40018407c043e008e8413402b9805ca02e481320208a02c48162115024)) [(0x59033b94789603ab45183657b6727658072681496014221521430, (packedPaletteRows 11 0x560817010b8029a104d0112501114038901c42221815024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2534a8b70936a3779a56445637968096873a210041112625340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1573aa748290369a9684a2967458367a579423586420114052310,
    color 0x932019327a846573758a8790546a46835635729a8a10142642310,
    color 0x173982a25918234a7606a1795466437a84a87962a930142085310,
    color 0x342687397a49a5856a20548654673689a1a89527a601112027340,
    color 0x37a5246529401736a76948153996a85741a937866410223015720,
    color 0x419827662a71a895630a8497a758539a6734a8615630221014320,
    color 0x12a873427046933958a746984659867a58397a526550112012340,
    color 0x12497826a0a683675478a954456a379869385a725630112012340,
    color 0x536749329517086498750148a5861a8693749a363a12224071950,
    color 0xa8493652536617a4834702748974978a5972a8365610512012340,
    color 0x17782348923059a43a682976645a5679893a67855640112012340,
    color 0x088794645735947645613a80a383598677a653192612221013540,
    color 0x6847893457095395a45130863a60768392368147a912221071450,
    color 0x164988a73076357359a495285869364a732457966520112042310,
    color 0x8a2493a352807524a6547268a9586491875475636910113073420,
    color 0x64977835632435a78594085649517863231a6287a920114012350,
    color 0x738a389174596403246754924565967386923587a801112025340,
    color 0x98896273571465a945035147a29532869746a3282710124083610,
    color 0x295a38996a43a783457460524566734a9123679aa701112026350,
    color 0x695aa743634085765303a14985924768592176a84710221821630,
    color 0x492633a56a45789378078a296548376a172a89365610142012340,
    color 0xa49a36527136743748027489496719a6521395865680512012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2308] treecertify1096_2308 (by decide +kernel)

private def treecertify1096_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x138a679792b20654956483906a5470859a1ba3870642123513420, (packedPaletteRows 16 0x1c101d20128097402a9803ca01a208d102786044242e0857012864043082d8216c04)) [(0x06b59a726348960ab583a874b371a4692704287937121230146b0, (packedPaletteRows 15 0x4d401a840d40259802ca016481312088604411060483014a8091b20158408c04)), (0x764508683941573bb634a8b96442b15a97097b633921213028740, (packedPaletteRows 15 0x3e202b02154106a022ca0022815110186044212a0a03042281214052a0254c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01434a89837691792b85704aa2387b0a9b79a3825621514024310, (packedPaletteRows 13 0x17802ba014ca02e404d140488134301a0a0d04468215c04ad8208c02)) [(0x0677b3484252ab39a84150a89154730b9a8b1657563212a014320, (packedPaletteRows 14 0x2b004d4806a1035041a809730079405c4422108302448093b201d8410c02))] [exclude, color 0xb7489032876a497652a46585176589a126b9706034112512340, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x28540b597897464719836a37641850683791404103229163520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x877a9a36408a297208619609685a43352896756113552023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287b74943057a819a5a0517963490a278982ab435613125023410, (packedPaletteRows 9 0x158108a8045082e480f102a6105b042d808ec02)) [(0x3a094b6b1158967948826a3052780546b68325b90641213523410, (packedPaletteRows 11 0x57002a900f420aa0255009e24091028848140925840ec04)), (0x325704981146876975a06759b9782604348936525621315032410, (packedPaletteRows 14 0xf0415810aa082480aa2211090984254142a0295012a6105b04298094c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x364597a796178a220359441684579a87143a695021213063720, exclude, exclude, color 0x067872986053945215793b43968a70853794656142185032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19a02b687644a753b38a68472053b705869783650624112512340, (packedPaletteRows 7 0xe0126a0134809a101d012a5015202)) [(0x437ba95b869053b1935620b8565691038ba863941621412042350, (packedPaletteRows 13 0x9a004c1026012aa00f30079403c901e4055140a89014442a2045090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93829083746097a7563a6285173a6590a653706424112512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x492803437861375a79a6605849b8a9032a5239675612415012340, (packedPaletteRows 12 0x4c1056009e840d410294054809e241104418213c091a0295012)) [(0x1b9362ba83675084478a82407b537ba65297853a0604112512340, (packedPaletteRows 15 0x562007004d500aa405d082e805330099403c901a280d110388234408e0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0182397b57a48b5197ab209a6795a4028a4b98755631213023410, (packedPaletteRows 10 0x2f101580289402490122807102b8485c211e0285012)) [(0x0864971459879a51174ba830b2830a49732b94855613225023410, (packedPaletteRows 9 0x11420698034a01a480720298883c301e0855012)), (0x07a1495b5262946a976a1098838a74016645b87a5632129013420, (packedPaletteRows 10 0x2b40178804a803d20122407104b8605c240e1083012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3017868a755789298454a13ab95130a7573466b102624341520, color 0x27a475935b85107a893194b57b895a64a983709301224824310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3787b4aa91b0a4684568907251087496a24a98719b21332021430, (packedPaletteRows 11 0x1e201b02175006a085c502e2417110b8825c409a120d012)) [(0x638928794b25064846079562a186079537b53914b523714013820, (packedPaletteRows 7 0xe011b00474801a022c9022404b0c0)), (0x0b6b2a7923a890b7461809b5a3790865456798137a13221813620, (packedPaletteRows 7 0x2e00ae808b40269402c8092240b102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x735568795481a46a09816129a73054826a4939a013226423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014985ba7b63216b239260ba534ba607527a56947a31412045310, (packedPaletteRows 12 0x8a804d0422601528088a0444822221110488814c242e0853014)) [(0x3a98072b614397476370965a8654b3082293b5645621517042310, (packedPaletteRows 8 0xaa8055082a809540299400c302e120f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x036267844a591b7856310b8a58b46017b583a79121723036520, color 0x37996a84046642817802554805a976a54617906212331531420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32567a974389a482a94118a758064157948917631602153053420,
    color 0x950617824657305878463019a0526749838974258a12123436710,
    color 0x2859a6717a336848357028655647351a93615274a901412042380,
    color 0x79250a76384a96414618305678528495071a35248411723023960,
    color 0x265934a739580a8a7904168749087453aa7348695611226024310,
    color 0x08762072aa30456a957539165146a8970394167a9841223531420,
    color 0x26459a97848a3193a71738565768549108a564793001223165420,
    color 0x0553786673996854824aa46380328701a959a4324a11214027960,
    color 0x2a64079378189364a843709462435a0789538a715611552021340,
    color 0x253906464318357a78a50a7949a785034a7483655611226024310,
    color 0x3892047a573106a8a3275649474a96320893457a5661215024310,
    color 0x4958054568097373a9614a753927386402a37149a716221021850,
    color 0x05876a913139a89a7364802543895604a72358495621612042310,
    color 0x35689a32385864077496406795a074813522759a5912119042360,
    color 0x73a43a828960539449676045a79207a3887596125612815012340,
    color 0x6a8945a781513409a438896752597486a92473a53601223025410,
    color 0x56780356342256977a902784a3784a061849163a4912139018620,
    color 0x1936a57923496184794820755736458a92a853766701412082310,
    color 0x3465064282918683977059a3a9815706447891565612723034120,
    color 0x210968465497826745183790a9074368575a43165632521013420,
    color 0x3475213780a7866593486059a8039254797856325621416042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2312] treecertify1096_2312 (by decide +kernel)

private def treecertify1096_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x248976a39a5b4738a735172965403987a158295a5610142012340, (packedPaletteRows 16 0xbc205608129007280b9205c501e210f102b8605c1402089704288095320218416c04)) [(0x104b36795a87204b2a395749465a951637b6b8528730112926340, (packedPaletteRows 12 0x1c401508028097300a8823c302a088f042a80a3404918410c04)), (0x728635884750a349b36aa9674561039a6589ab855612142012340, (packedPaletteRows 14 0x1f040f8087c0215202e840540208a01c40820a03024180a2320218416c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x243857791a015a6873a58658a72684599832756140923023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26497383a5bba64816178585107a49853ab835765610226023410, (packedPaletteRows 15 0x1e200b008580279804c80ae280f12078840c242e0a01044a8092320258408c02)) [(0x94aa6897524046b76527853821457a8938195a765620116013420, (packedPaletteRows 15 0x4e202f04078084a1025009e5011202b8901c42020897024364053082d8086c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32791577a0583ba9388b97426b48936726893b455610145042310, (packedPaletteRows 14 0x2b04178042a8015200a805324069010c48221201044a812340491808ec02)) [(0x729b8b753a39463a81168745606439875987a52b6410142025310, (packedPaletteRows 15 0x17001f010b4802a101504226017240a8a044422620550c0a8280411260252c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb856a836830144a1b157995423578424b3568a9010226425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25391749b36675848649481bb56046329757b236a310221051980, (packedPaletteRows 7 0x460826900b42079015c42020889012)) [(0x789bab8196508754b379657935424078653546384610221321b90, (packedPaletteRows 13 0xf8082c025540228415300092054502a2407108a8825440861217024)), (0x872308734981a547693aa469b699563a078465375712214018320, (packedPaletteRows 7 0x46022a820528068905c42060895012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb342868935059379864492661530685a7891556127412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16543989723b2675a872748946506489525894368930112014370, (packedPaletteRows 14 0x2f08158201c0135201a8417240b8a01c482e181705008225c10aa0485012)) [(0x183405b6895a0943954a7a46476b9a560296a3855632112012340, (packedPaletteRows 14 0x2b08038028a8045081e820540269403c242e108f050b8225c091e028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4b6257a234035178b4367b458a7469a876b8a3a110223086120, exclude, exclude, color 0x0782a284845b337b44ab0b98105789215b79856935112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x537926a1253041864567859378a417963a684379b710225043120, (packedPaletteRows 8 0x8c022e00aa805310808225410a20495012)) [(0xa847235b263306b79817856870b495836735861b5614221014320, (packedPaletteRows 11 0x56802b1015840ac0456012b005748049402480822081014)), (0x1758831398b97346ab291b45606ba7835b36a5286420172025310, (packedPaletteRows 10 0x2f004f5007a012ca026481314088904442020893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x977963b5054a14636478a42438795aa243b6856110226023910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8642a84a07963397b15785849a078564a59714b7610221b91a20, (packedPaletteRows 14 0x2f0807820bc045e010e8411402694004901a4047120588454108e0493014)) [(0x947aa62240895332946a57b385403a6791b867438610281391420, (packedPaletteRows 14 0x1f40138085c024e0096808f280092054502a241510818811424160483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x28b4b50897394361786a6549016573675184953310228691420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x832a179968509643a625175467543a89663975284710142025310,
    color 0x15a694887346a9a327982545604936857326597a7820112054310,
    color 0x8675247329401635438593847a6541879a665987a910223017520,
    color 0x27194a58356469a86938755670a984751974a3866510223013420,
    color 0x192a257748903a78a968954560378564a5638a72a430112612390,
    color 0x302a771649708368492a964568693a57454362a8a910152852310,
    color 0x7428a5786935049749a860a335692304a67a94820311251621450,
    color 0x145a28792580934a4793864776a89756aa3795826530112012340,
    color 0x0697354a382796a52137605464a90736868a39148512251014320,
    color 0x6583a7138a5019544698177a82703985652379644910224623510,
    color 0x432809794a7536765868a0356904578a282764955a11231021430,
    color 0x79a375a34046573648261a45682a3697491724386810251021350,
    color 0x874a61232597589694632374a840697418547536531021308a920,
    color 0x281339062587458389a757a04654679589537a62a701142642310,
    color 0x4896378751467519a4592638502948a758a326495910213023410,
    color 0x0447238a2757509165398468a89576a4153891679610223143520,
    color 0x379a2a8a2967348349687a456086739a476134895410221016320,
    share 0x768541a476403552a73b67a8b07853962235b681ba10241321540 (packedPaletteRows 0 0x0),
    color 0x9a307194862395872627a846554387a10a3814757801192624390,
    color 0x796539785028461a678935a59382a475023748965641126023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2320] treecertify1096_2320 (by decide +kernel)

private def treecertify1096_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x084796a632bb8537a51590824655938a0b737b9a2712162014360, (packedPaletteRows 12 0xbc20450822804f30048843430161097050180a2320118208c04)) [(0x137a7b489259085bb65490624560843769a689a72632112014350, (packedPaletteRows 12 0x1c021d200e840b410798054a026480f140788444242e0494c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8717453a6702865459380146580a47655a396a6241123023710, exclude, exclude, exclude, color 0x095726b47860347a5469293b176954a06549bb4312132015730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428b34aa368975571708ba6257ba0486585b49230a01123523410, (packedPaletteRows 13 0xd8083a8015012e600d10898600c241e109305098221b20258212c04)) [(0x423b304a681965541a6b3862575b842608b56a490801123923410, (packedPaletteRows 17 0xf804aa403d010a805528089014c501e208710298603c211e088f024780a3b201d8206c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74a40613a5896569875625265794b095b43260b301123723410, color 0x02674b4569ba329a01697138b5a094a49362b56113552024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x957b48a81038657924b091ab76039475838a95b71621231034520, (packedPaletteRows 14 0x1780138409c0425401a80893002888244212204d08468123405118214c02)) [(0x1538795a6903a5ba0624874563840961a698a3212742192014350, (packedPaletteRows 14 0x1ea00b4205a083cc022480d20278843c411e204708438125b042d8096c02)), (0x3487a7859059689a2460a1ba460394758891a5371621231034520, (packedPaletteRows 12 0x3c042d2012805514028885c422a208d08468125b042d8096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a884753962549137476a8bb4696b57a4061b797921852026180, (packedPaletteRows 12 0xad0006102f010b4803a100d012a5015202484814140e0489012)) [(0x057897663851730bab36981484525437a9049b85b921621025760, (packedPaletteRows 9 0x154203a082480a6281310848811411060847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0b8369934b7414aa69b8054a8510a3921a86569221836025140, exclude, color 0x088b635445b0ab7176423a4726a5894052a89799122510168b0, exclude, exclude, exclude, exclude, color 0x85099546627a8463956b17621798205aa8b972b031b23173860, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x589737b7a3120a494519a08b689084567b398574a421123023510, (packedPaletteRows 9 0xba005c4036022f0049420ba011c441a2105042)) [(0x51a763934980617b4689b01a9b52864577286493b801223423610, (packedPaletteRows 11 0x2e800f100b8405c082e009e8055300a94004902a4051050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x13549828495a646a356798a794a258798634267002113253410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x081a348b8a6264b74ba6106255b604a78972ba857931123023410, (packedPaletteRows 12 0x5c02450816809340299011c40ae120b08428224c10960493012)) [(0x48a03981b4779b4656b68062526b058499724b5a0a31123523410, (packedPaletteRows 11 0x45082280553001940549026404f14038810c241e0a05044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8699704705863785169465329b574821438b7a7103221521360, color 0x258a796363401930789456307958a616a9375a7841221045320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x926a0795880549467b812aa75389647501347869b412331031620, (packedPaletteRows 5 0xda009c0434a02a210b090)) [(0x4a7926a81950b4541a90b66353b046895b6349a80821132532410, (packedPaletteRows 12 0x7d0055082a809740279803ca01e480f20228881440a61807044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a4846926a5763a91822786375a490145378689012351031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4109b4a5386ab7a5287635873064ba2a4b75656021132732410, exclude, color 0x1378b924b375879458045690b7583aa8749528b032112549310, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x234759aa6188954513867a8975078346997a63146a01221043520,
    color 0x0197974583a8560445a3659176324a87960246786a31225023410,
    color 0x72a8309a3515a8841986706255068497a943a7250641123723410,
    color 0x21a6a874708451458360a767990348a6559483617531221063420,
    color 0x32957178a469a393a2659854668a957408a563247001172425310,
    color 0x2a6797835910495846835076a967083615a85a745611224043120,
    color 0x243a987a954160584665307a7837a145883a54715001226163420,
    color 0x5a10367a34887a494998156252489506a9834a267601123523410,
    color 0x088939a9731147867315a0a562a70495862547a95641223023410,
    color 0x759063a9602587461370845a2840716593687495a821123453620,
    color 0x2579a672394521463a4580a638037965113a86795801824143720,
    color 0x30784505384263899a871a60a4965432a89926540912751614270,
    color 0x3665298827a197a6455486907a417486a98a1357a701229053120,
    color 0x90384a054720793a632587649864531a0731486aa912217518320,
    color 0x2368389945152a03a7a5894568967a4311a934627601142028350,
    color 0x791793a6a18649465380718472608475932a9684a801223423610,
    color 0x97750185a209a4468a4726a453984675063a49815812331031920,
    color 0xa2348736109675891076a267928504a699582a435641153023410,
    color 0x1a34683742670948579a1862594286570a5697437801123523410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2336] treecertify1096_2336 (by decide +kernel)

private def treecertify1096_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x19483842b3a7b457a908725a4566a05783bb2756a630112512340, (packedPaletteRows 16 0x9e0016200700934809a08350126805128079205c409a108d04468125b20118408c10)) [(0x46752b61ba43727538ba8475a6708215ab6849b39120113034270, (packedPaletteRows 14 0x1301098046a4035081a804b3002890544222084101496401b08258212c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45572a84367a37208359491467a9518279a8689120213035740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a41487886b6b19b963a1a2b08ba6247943b7a85610723023410, (packedPaletteRows 11 0x150092481320268900c4226084101456102b0415808ac02)) [(0x138979a47a8bb52862b4a729604a369788746b59563011b024310, (packedPaletteRows 12 0xbc101d081a820740279803c421a0a15042080a2b082d8214c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x395436841797489061ab8925a864b968a4b23ab210623023410, exclude, exclude, color 0x2a68497a6a863510679365478a95b3953714a09140221521460, color 0x495a173762b597a0452b85053748a992a435ba7830112b24310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b3529462a7a63976a8a279b4650973b456786945b301120123a0, (packedPaletteRows 13 0x118104c040e012ea0174208a085490222205102884844141e0841014)) [(0x2978173316a867698a04a852456b7498a36a54975630112024310, (packedPaletteRows 12 0x2c105e01269013410ba025c410e1817084b8224410ae0481014)), (0x46835a227451a3b6390276849a775b368a937465a810214017320, (packedPaletteRows 9 0x98209c042d4022601120258902c42060881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19873b479a62abb869028a464566785a9a32987b5640112024310, (packedPaletteRows 12 0x1c405e082b00475007a401cc022480712038823c242e0481014)) [(0xb534175a1b7263786302a4688566847a546289579a30112024310, (packedPaletteRows 12 0xbd003e082f0217808bc012d20168409402a9401c80aa1801014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b8569a7354278a76403653921a37945891a3b675620116013420, (packedPaletteRows 12 0x8d0026009e9017420ba0244c00a481120228604c10820293012)) [(0xa74b239b2878539758179b695039457b831b86955640221014320, (packedPaletteRows 11 0x56802b1015820ac0456012b004f40249401c80860a01014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267493aa921b6746137b5a86107826954359b7265b10423043910, (packedPaletteRows 11 0x56200b011548099804c482221170c0a8420c142e0881014)) [(0x29481a7718a8b9b805264a69b3ab46798a75632b5630112024310, (packedPaletteRows 11 0x268026a00f4809a084d0092404f09038421c11220841014)), (0x9385269524674945140376b38079435686853719a610221713520, (packedPaletteRows 4 0x9c0444a0224817108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2174967a4298363048296a87986a718369a17563102a4014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb2a85b436137436a6589429a10436589a82a536b7610412025310, (packedPaletteRows 11 0x5e802f0413808bc022d400a8415280a9202c42222041014)) [(0xa5187863a8b5974b0573644b5246ab18962374a8b910223023150, (packedPaletteRows 13 0x15820ac0856021b004b42019800c80a6240f108788244301a0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8795426923427657633145896a90487519a3a846a610523018720,
    color 0x14897986a35725a6a26485975035a489784763295630112024310,
    color 0x37452862597869a78134764a90715a489586413aa610223031520,
    color 0x1a98547852a962398027645469a043785357986a7603112425310,
    color 0xa4822a345693485789067825916683471a9365747910215016320,
    color 0x937a173318458a864a02946745645937827a6945a860112029310,
    color 0x1984936a379378758a846a6a707a84569426a5975620112024310,
    color 0x7639257927886a466a034145a03946758a1859475810221413920,
    color 0x84a90a4764782a976078913567269408a96821a55113231026430,
    color 0x15904a6437a83829276a90546693574a882a67944a03112826310,
    color 0x6849a752a1783457a605913634976345a98563749310221081720,
    color 0x5264163219778a98a40789544657a49568a45762a530112082310,
    color 0x73548a72658367659302864559864317a4913287a710412012350,
    color 0x2771384859a46798a56935a961a50486763487915602123013420,
    color 0x47a82845263678567913453590635794883957469410221013a20,
    color 0x978935a4664756274389527a80864359a24a5687a510112023610,
    color 0x2a15931467a8857a026879986a3879645679842a5640112023410,
    color 0x69137a1489a7837a7468924560794386a38a49655620112024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2368] treecertify1096_2368 (by decide +kernel)

private def treecertify1096_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4289237a87b109a365ab079458798309b82b857a5613415012340, (packedPaletteRows 12 0x4c4026080a900d4202a0154a01a2413102a8420c108e0497012)) [(0x093478568a4849a77963237650152b02689a59185612317012430, (packedPaletteRows 13 0x95009a4015040e501124048902441122057084b8225c092e0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a04956a07684785661892519745719081a9756224338012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa362058b2a44596887497360987097a3168164755613225013420, (packedPaletteRows 11 0x5e20130815820ac045d20228417280b8603c242e1089044)) [(0x06494a7285a37854b9738630a3b15b0794a742ab5621152012430, (packedPaletteRows 15 0x5e082b01135006a4035081a808d40299801c9022221310898810c0906028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4970a2527b862b83ab1b47a0b8980a39716374a95631124014320, (packedPaletteRows 8 0x4c4045011a480d14068603410a20491014)) [(0x2a80386784290745ba173298695457936803571b561425b013420, (packedPaletteRows 9 0x15480aa0855012a8053240b8904c10920483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x364a8b5750a6495b801397b3a43067b5849ba09126149523610, color 0x34a874a115a4925893750b79509187629738aa8012243523140, exclude, exclude, exclude, exclude, color 0x0b52a8b4297031664872197a71a4583041b6a56323556014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0571528344630aa39627a398849984a2570b84966912716072510, (packedPaletteRows 10 0x2b040b4205a010c50062117102384224142e0857012)) [(0x09425a6b518349832ba6873054137b0a2656537b7912618085210, (packedPaletteRows 10 0x2b02135009a104d040e809340249405c302a0a15012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x72b5063724614795a6341981469857306a78b8b013382425710, exclude, color 0x2396471864393a757816065aa4035789758948001a221425360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5017813538629b2986974b046595a347687b9452b03112465310, (packedPaletteRows 11 0x56202b0815820ac08260222900d41089405c482e048d012)) [(0x2968b495807943b48a18602a356a0476819729655631172012430, (packedPaletteRows 10 0x2f04158049a1055011e804928088844440aa1097024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x01928396a7556297a473608aa258457906134a955641823013420,
    color 0x72834a7a409386a3761290874658069351a932a66551142012340,
    color 0x02794783a6a409a487129a4845693a86710862375631162012340,
    color 0x07584374a86163a9a31672905898239652081956652144a012340,
    color 0x36627a582940476375434089515a890758697483a811223019720,
    color 0x2667925957408732431a0681a4817806594834a93a51923016720,
    color 0x96a32a8283447605450397a885950847961746a56a11223713420,
    color 0x54860933746a853a6479a56097a0231479828794a811225021360,
    color 0x095476734836a2a6499863a072615a09487478953a21123017420,
    color 0x73a4893694534607158a2765898a72635719528a5601149012340,
    color 0x48702a9295aa784685761093758941730a86359a5631225013420,
    color 0xa21687337699342a814995865644980573a73a812405172015360,
    color 0x537269597a430675744a602189a05283a69a13956812431012740,
    color 0x1a74732259a9686975a2684598a31506789849175603214014320,
    color 0x958647a4778305a32950613242807a364892859a3916145026710,
    color 0x9387a38590738469a4a4602945610896537723685621152012340,
    color 0x94062689a057a42947a2387937574a35680879165613251013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2562] treecertify1096_2562 (by decide +kernel)

private def treecertify1096_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x08a67b4352b406245a79328593818634a70b35865612715013420, (packedPaletteRows 10 0x22840d300a94054809a240d10878480c1112084f012)) [(0x58102a3275645b7a36a809479b76478a3b137465b910225418620, (packedPaletteRows 7 0x2e081b00914806a0204412a0a07012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x08239667857a992645820a97187046594958656314213013420, exclude, exclude, color 0x07a887946b292762864b0ab2418039b71b78956343116014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b8207b7253a89491a0783b165994805a38475b95634221013420, (packedPaletteRows 6 0x7005742068843c301e1095042)) [(0x1a7309b2354859b982472680954086ba968b9a315642651014320, (packedPaletteRows 10 0x70407500aa4055040e600f28069011c480e2089012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2808ab792a32b96b76375805a9a1378957364b710182696a120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b40749785aa8224968360952108547b96938a515621653013420 (packedPaletteRows 11 0x1e202ea00f4801a025d009e5009202784854142a0883024) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0736819a276a9b438b06b94a307b899746b8a56124172023410, exclude, exclude, color 0x4a804b38b995232694725707935861795863b56121654014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47802932845b86a7675490196301ba9689586a315631224014320, (packedPaletteRows 10 0x13004f4806a083d011e8053202b8601c212e0a17042)) [(0x04b38979783a528a29146015263a05917745963a5621754014320, (packedPaletteRows 10 0xea0094806a025cc02e5017202389054301a088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74b150a37276826ba8b65196463a8457054763820910332524710, (packedPaletteRows 11 0x560422840941019805ca02e4043120188454242a0a15012)) [(0x4a90a763721689255793481b8768453a06348972b810512324610, (packedPaletteRows 8 0x5c08260202a0154106a014ca01e048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a1689374759ab4539041b5a4b6a727ba239869010263423710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x186083967b75782aa2764095b40a386b9273b9a85643112024310, (packedPaletteRows 8 0x1c4056041a40570c0a8485c140a084f024)) [(0x0782a453ba0861abb8132997839b5a48013849ba5642551013420, (packedPaletteRows 10 0x2f020f4806a103d041e808f4022890144206084d024)), (0x09a7635192b4826118b3a6b794935687063248795641552023410, (packedPaletteRows 8 0xbc0445081e6007280a9013c440a0a09024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5a13697356474872820a417989480651717695830a20253413620,
    color 0x017854a26907a59461825a237743a8560894a6135632671013420,
    color 0x64a4379793885a2a819850613560298546775a625110231629430,
    color 0x19208573a64a68957272145067903798a8435a195643261014320,
    color 0x7a82037924a468a498593068a0384651a39645a85611229013420,
    color 0x839318649710a5547059a1a675290876427a85936a14223023810,
    color 0x2a6086537746317a46895194787234a50a5931275910521428360,
    color 0x381a5943808289647056a962745907a18a1769435627123013420,
    color 0x879092456a34a8a3962568977853a174980573646412316015a20,
    color 0x69a8245273940578193576a89a7a387511358a695601226013420,
    color 0x677420624a5a98983a53879158a917640395a8460610223135420,
    color 0x74a29388269407675a17569a53596481a13a64595601227013420,
    color 0x035a869467a8755435a1899a52980316762983a47410224123650,
    color 0x7496a853724656a1032758489376041898296371a910542123650,
    color 0x69a8238742561a56472a508247149a83695a63715603195014320,
    color 0x930972384165782585a29069a013469a7a7568435642718013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2624] treecertify1096_2624 (by decide +kernel)

private def treecertify1096_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x08365b44ab7639a39876295014a2830715a9a28b5912519012860, (packedPaletteRows 15 0x5e102b040d5004a403d042e480720268903c441a21090c0484824212e088f012)) [(0x36506929a109462a58a53728793874a359047536b814216017420, (packedPaletteRows 8 0x2c10350822809309088425414060895012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x064974b59868a53328790a7516705ab44763553218213014620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa8b65493717084941a03615976b27658452a43674901223523810 (packedPaletteRows 12 0xac2056042b01074809a1045009a6017240b9013448022213024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x764ab0371ba8423a96257b968360b4a46973898012217416320, exclude, exclude, color 0xa5868410749467a09816367590a684236478574351223025a10, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42679383707524a56b85699b4189056345189637b602117418320, (packedPaletteRows 8 0x4c1026008a840b40209203c48221215024)) [(0x718a5633769b05438b5864b640231487924597319b01225421360, (packedPaletteRows 13 0x159007c203e022aa01530069204480aa2815120a88854422a2095102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xb385746180453464a65a42072159832a61b7876102376532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6081a89a42974b45b730985b63497806a98743a27023112a23410, (packedPaletteRows 9 0x39006c20360417010d802ba085c442e0297012)) [(0xa39718615564074520648ab4a0793486585479236b23112023710, (packedPaletteRows 7 0x560123004f500592044809e2417108))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08a44374296ab1978b093628609b436b9478256321167023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa7506ba287451468965130479802596a732947a86931123023a10 (packedPaletteRows 8 0x7a403d0822808b202b8605c24221093050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x068b456073975a1875b98b7428a360b75368256132145042310, color 0x3024844957b9b76a798306ab51b978464736578102213613420, exclude, color 0x4904a487b9179262ab015360b79a4828a7b4656313612023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3959273a76088a650178652466083a47948a97325612145042310,
    color 0x856408a549687aa7622379807a601a37584475363912219014520,
    color 0x98617a3378506456144a9051739256783246a897a001224523610,
    color 0xa76753836529041694917843a20a95683982a6358401127527610,
    color 0x5480354374a98661170942a96708a5346623a7589821152627310,
    color 0x54727804189598a6a37560861302a4678695a4720a12315632410,
    color 0x435679a08653a76860437a7942a9047153254a198511223029160,
    color 0x54925a337407658a6476904a679082763913a892a912154012850,
    color 0x4278936a6039a8987520a794654803765379a2685614112012340,
    color 0x9a52736344590a845a08695756074819aa9148637612213013420,
    color 0x78a2198166a7039753a689425394728a58439a575605116042310,
    color 0x8663025730a749479578a1479249a86505914682a812531012670,
    color 0x9454376867253528283094a69195a486771845366702113019520,
    color 0x3a596a562a897863298460465150a849787291359103112425360,
    color 0x61a97477480a981480a361a98024689a727845695631223023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2688] treecertify1096_2688 (by decide +kernel)

private def treecertify1096_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x65a9887a1089647a9b147a95b9423615740465383510228421690, (packedPaletteRows 8 0x6c4036082f01058045a1054902a404f120)) [(0x3950485a664987793a278390a6710764a8547536b812213015420, (packedPaletteRows 8 0x3c40560226a013404894024808a1203044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x086379423860b917ab287a3727a964804981656124931012430, exclude, color 0x4735a495a062647096472a89607894515967a87121332021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b827924b70368495807896a65ba0796b38975b25634112012340 (packedPaletteRows 8 0x1c0115402e8413280a8821c40aa1095024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x640721a670964394a849135589a378607583693152271051a20, color 0x093987341370a4815582bb97ab5870218ba4956742531012430, exclude, color 0x643a47058639a38738954284816940a9467215712072a921630, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79a6a48692045a1948b018359038456a9845639a5621152023410 (packedPaletteRows 15 0x3e201f080f8207c043e011f0051202689034441a2117090b8281410ae0297012) [exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x046ba34691785a98758410a918230596a285a9365613224024310 (packedPaletteRows 15 0x56022ea00f4104a010c902e281712078885c422e2097102784844211e028f012) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, color 0x06a773988172b9b35b02ab9875a08918a534756424513013420, exclude, color 0x3426ab08297877450265bab07431a867483a9a6121336084120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05468a979b353a4526794084a1560ba93973a14bb312217076520, (packedPaletteRows 6 0x23010b402688434408a1203044)) [(0x053ab476ba03b931136758963279564a072486198a14221027430, (packedPaletteRows 8 0xaa802d0816804d240a8884c422a2057024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x52186a079538a56930256a4369283a389ba41b9410241641850, color 0x28344776b83a4973164985678a50321a7295859010251321740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x25456873a70596384706745a6a8a980435138a499411227021360,
    color 0x1562492640935a47838a90747490a8796a3796825638112012340,
    color 0x248a8489a015769a76705936570a9345859674836513221013420,
    color 0x53a24625346987453907818a907834a65917465a7810221613420,
    color 0x85a57940386a2643308425971746051896135a474a12213087620,
    color 0x175a396268a782476a0589456096843a778539429430112a25310,
    color 0x062344375583a9a2517982a187965981730375649a10264164520,
    color 0x72984379a45896195a21a780645865739a8612355603142012340,
    color 0x9862472a534a89a7395301865457a1089895471a0610223135420,
    color 0x82a097869376a4914672a065410a859762a317895643182012340,
    color 0x7863556948a741464938a094702a189572368951a710223123540,
    color 0x27384495a45695a6136987a87649a32807a863955601125023410,
    color 0x9565467483153a87023947a7626083a918472a967910254126850,
    color 0x924823a70694a498086a713764a70586969857a35613221013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 2816] treecertify1096_2816 (by decide +kernel)

private def treecertify1096_3074 (α : Type) (reject color : Nat → α)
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
    color 0x0863274536974a0898a61729a5a95a8297027a686541331012430,
    color 0x5487289249383a07193a6581a766a735984364579001221516320,
    color 0x095384aa294813767229708a6457a693084486915613261014320,
    color 0x9683a59347650a15474062715480274596887645a721331012930,
    color 0x194985a37a3506389620a597867078349a676a846542112024310,
    color 0x167382424638a567935a427089a59379165785365609412012340,
    color 0x674207aa3464736885a99a8420508139a76398175612912012340,
    color 0x597786a653216307294382a9a34827594a3389574a01261018560,
    color 0x45690817518043765689734123a6835927037456a712924028510,
    color 0x963317a184986375a924586a5644760a539a45978902112024310,
    share 0xb600693897b854957a2708b983b5947a083374654812112523610 (packedPaletteRows 0 0x0),
    color 0x26538597a97352128a435681762a86904373978a8a01001416954,
    color 0x539678534175096342047823a65908a7456794654a21213018920]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3074] treecertify1096_3074 (by decide +kernel)

private def treecertify1096_3076 (α : Type) (reject color : Nat → α)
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
    color 0x784029339a660748a8453a79156984a764a697185621312012430,
    color 0x194208772960854aa6375a89563a9475089a35616543221013420,
    color 0x80457433642805356871a64969a2976a5a6271389a10721521340,
    color 0x183a7976aa069858262950474650853a6728945a6534112024310,
    color 0xa799248246338a09539706518767a4671a9763548a10225156320,
    color 0x648934037855476a8957a5319052819a67296a180610223123450,
    color 0x2879a52a39414605356773687986479a242a96755601315012430,
    color 0x469038536a8724196458974a94a2678518a27963a710523123640,
    color 0x9631087815a8a37935072469456a3976838749655624112024310,
    color 0x25336a07607814849749653aa597859a19a574286810324125730,
    color 0x2534936846a087a29798705245675936a84573960710112625310,
    color 0x809a7374a9a4386495206857732a46081487265a5612135012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3076] treecertify1096_3076 (by decide +kernel)

private def treecertify1096_3088 (α : Type) (reject color : Nat → α)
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
    color 0x96728a4326880174a5705aa1904867591157a3685643223013420,
    color 0x5349a8036428158627a5796137896405329374a60710712523810,
    color 0x13705a49825a9793a687506980a5368747864a395642112024310,
    color 0x6830529a2842601997365a383a8789463a1563474910725175620,
    color 0x6a273293485156479875206889a58294747986a55601331012430,
    color 0x6954370378a5a619a459865757248601a2937a410610223123450,
    color 0x74a93875439a580764351428a0726815969a51288610923123740,
    color 0x7872356948248aa549307569a41a75986183547a5602113013420,
    color 0x49654835782a04782a27633a607613598653891aa310742126540,
    color 0x879a45a3623857a87361494563469801716937489702152026350,
    color 0x7306a2a89082471742893aa9561a8495093587615642163013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3088] treecertify1096_3088 (by decide +kernel)

private def treecertify1096_3104 (α : Type) (reject color : Nat → α)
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
    color 0x85930463774016679a0542418076958a32573a98a612312825710,
    color 0x28105681313a97a374a19097a0927a5863a796285645624024310,
    color 0x438208593766573a76065a82a49873450a19a7435912142018760,
    color 0x818439a65a27290496a1327827867851939745a65604153013420,
    color 0x8a736a963484860a7420981750461798a9a147265912332021430,
    color 0x348725a294614905a8963867393648a7585739615601221013420,
    color 0x374829628a35369a458071a756a47583913784a65601221014320,
    share 0x3784069b69537aa326ab80845078a96b3637b829b912112028710 (packedPaletteRows 0 0x0),
    color 0x96587386a208474676309a89507a34958a4739625a12112023410,
    color 0x830a7439691567680572a8795a7145093183a9465624218013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3104] treecertify1096_3104 (by decide +kernel)

private def treecertify1096_3200 (α : Type) (reject color : Nat → α)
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
    color 0x4135837820766729208641a9176a3548958764a39a01552423710,
    color 0x58026843779a05657aa8076443907954183453829412612312560,
    color 0x84a24a3a908673374579608465839758a93786a25612112012340,
    color 0x48a14977650289672a05628a538a04657a3756419621331031420,
    color 0x895763437290154a25a86413a5890463767489a2a401712628910,
    color 0x438a0719a76934980532186458769304a53a7429291216206a710,
    color 0x25743783641794868a605216a65a94873a2435677801512023410,
    color 0x843717808953965415302639a60a89734579634aa421275061820,
    color 0x767044785693984a368154a4529386a7012683795a01221921740]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3200] treecertify1096_3200 (by decide +kernel)

private def treecertify1096_3328 (α : Type) (reject color : Nat → α)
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
    color 0x5a82762459501a34a906389787a4a967851765347910223136520,
    color 0x9452a87230863a39677085496a93057a6a3786525614112012340,
    color 0x70724928564837a349865a3954561a08758967a13910223165420,
    color 0x6543a89532896a9134a847465139074857581932a702162015360,
    color 0xa6423427a759866493571089636419a585a389160710227153420,
    color 0x7631aa138906895707a895456908357a438975a25624112024310,
    color 0x359a66792053845343815765407284196267894a7810a23126950,
    color 0x85116a5673989a27249870456a8709431315942a7903162425360]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 3328] treecertify1096_3328 (by decide +kernel)

private def treecertify1096_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x47982a5462a506a893516a03971597749035a667345831221017420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6146] treecertify1096_6146 (by decide +kernel)

private def treecertify1096_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x72a924839857538948a3717a0264656a371931956a8650142012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6148] treecertify1096_6148 (by decide +kernel)

private def treecertify1096_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x377469a2a245458079a6820839650897614a8316495561213013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6152] treecertify1096_6152 (by decide +kernel)

private def treecertify1096_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa1539268265414607498a97387858743a9563a79451650221013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6160] treecertify1096_6160 (by decide +kernel)

private def treecertify1096_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7295278a539880654643a4079a630839675149536a8641124013520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6176] treecertify1096_6176 (by decide +kernel)

private def treecertify1096_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa7782349523a35681561460879a7368a417949168a5650225014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6208] treecertify1096_6208 (by decide +kernel)

private def treecertify1096_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x83689653673058475940a713954a294057684219765a71221021630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6272] treecertify1096_6272 (by decide +kernel)

private def treecertify1096_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x296347578482053a6390a7896456380a69549468372701112524310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6400] treecertify1096_6400 (by decide +kernel)

private def treecertify1096_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x146a25827a49705a7890857912537094386a91348a6563621013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 6656] treecertify1096_6656 (by decide +kernel)

private def treecertify1096_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3621301a6773894928a54782a654a896354049a5726870112456310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1096, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1096, 7168] treecertify1096_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1096 : Classical.choose (branch_form_goal 0 4 [524, 560, 1096]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1096] [1156, 1282, 1284, 1296, 1312, 2066, 2068, 2084, 2114, 2116, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 82, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1096] [1156, 1282, 1284, 1296, 1312, 2066, 2068, 2084, 2114, 2116, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 1156])).mp certify1096_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 1282])).mp certify1096_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 1284])).mp certify1096_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 1296])).mp certify1096_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 1312])).mp certify1096_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2066])).mp certify1096_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2068])).mp certify1096_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2084])).mp certify1096_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2114])).mp certify1096_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2116])).mp certify1096_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2128])).mp certify1096_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2180])).mp certify1096_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2192])).mp certify1096_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2240])).mp certify1096_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2306])).mp certify1096_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2308])).mp certify1096_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2312])).mp certify1096_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2320])).mp certify1096_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2336])).mp certify1096_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2368])).mp certify1096_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2562])).mp certify1096_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2624])).mp certify1096_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2688])).mp certify1096_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 2816])).mp certify1096_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3074])).mp certify1096_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3076])).mp certify1096_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3088])).mp certify1096_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3104])).mp certify1096_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3200])).mp certify1096_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 3328])).mp certify1096_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6146])).mp certify1096_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6148])).mp certify1096_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6152])).mp certify1096_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6160])).mp certify1096_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6176])).mp certify1096_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6208])).mp certify1096_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6272])).mp certify1096_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6400])).mp certify1096_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 6656])).mp certify1096_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1096, 7168])).mp certify1096_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1096])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1096])).mp certify1096 ht
