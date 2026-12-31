import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1216_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa53371046b942a9b6a80874675b682873a0459538412121057360, (packedPaletteRows 17 0x15900ac042d080e50031202842241212085702436104b0225808ea8094a04221090912824)) [(0x847697543a51430a358086455269890a28647289b613221017350, (packedPaletteRows 24 0x4a044d011e600d280690154481e210708498124c052d840ec08b6025ac0255016a40b4a05a482d2116904b44222122d0886824)), (0x29815537678a6408a19b6428397610458a7694657b12332012530, (packedPaletteRows 20 0xc025d042a481514058905c442e1215050a8245410820294c2086042301155000940a4902221250908824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a937846685610437a06547128750137587a49a212324018360, exclude, exclude, exclude, exclude, color 0x215490578b9487534908645876b269208763bba312321016350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x048911a824b6735a5367a08b3b74a8b7a01b37865622146032140, (packedPaletteRows 16 0x9d004cc00a501324099013c2422048ac20860452c005405294094904a42250912842)) [(0x043188952793b74a186690b574ab697160bb56985622143032140, (packedPaletteRows 21 0x158206a0814a0064051140a8903c4222208705038214c090d8414c08a58042a0214814a02a4a04a48252114842)), (0x34a7110a28904b9a98787b53659479587a1b758a5622143032140, (packedPaletteRows 16 0x3e001e080f004d40829403442020a0d04808225b08298110a80b5200a8095210a848))] [exclude, exclude, exclude, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x853277244601b8498a34657a675369536b3a89a101218036240, exclude, exclude, exclude, color 0x498839125770461a45548a76433a86976195756022165032140, reject 66, exclude, exclude, exclude, exclude, exclude, color 0x149305bb2a874a4951ab6452874376ba7a19356302175032140, exclude, exclude, color 0x1574a395ba98509747582ba487364718823a967201312024350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27318a0b4a794a5b960759233964b6a790b8537a5612142032140, (packedPaletteRows 17 0xf4207a040cc0264803202a89054421a108d04488213405220250b0085404290154056848)) [(0x0b9148764a7635036596a487285ba782b90ab8435211223038160, (packedPaletteRows 18 0xe84174107a020ca006481520298884c2412108d04898092b0229500aa40b5013a42151216842)), (0x295387014a56478a8507a9238976ab6a80513a585612142032140, (packedPaletteRows 23 0x4d0826808d24078903c412e108d050b8223410ae0296c1056045ac02d5016a40b50122502d221690874485a14110916842))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 66, reject 66, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 65,
    shareMany (0x1b3753846a92b7a7260249758ba1947a59694a685605112024310, (packedPaletteRows 22 0x270057420ba0845022e808730069403c808e280712008881c4112109104828211b08216012a8084904a442d2114890)) [(0x273690133a485aa798b4295618a6946793a95a285604112024310, (packedPaletteRows 19 0x16082f020f4107a0434a022480d20208885c242e0a17014b8095b08218116b00b5405a80ad2416908))] [exclude, reject 65, exclude, reject 65, exclude, exclude, exclude, reject 65, reject 65, reject 65, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 65, exclude, reject 65, reject 65, exclude, reject 65, reject 65, exclude, exclude, exclude, exclude, reject 65, reject 65, reject 65, reject 65, exclude, exclude, exclude, reject 65, reject 65, reject 65, exclude, reject 65],
    shareMany (0x05835726167a4994a8279a504658a40973663824b911312046350, (packedPaletteRows 22 0x168405410398054901e240f10828480c21220895042880a5b081d8216c04b5805aa02d4044920b4885a412d1214884)) [(0x2a41809491b87a3a65b758a0682403781b975ab45631225034120, (packedPaletteRows 15 0x5e042e8215408aa024ca02e220d108484244109d8212b00b5404280a5240e890))] [exclude, exclude, exclude, exclude, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x185479a2b91a728a524b8a7830b47819748b556031235034120, exclude, exclude, color 0x937453054706872658a04356a96417a9a824610211213963250, exclude, exclude, reject 66, reject 66, color 0x738a234a91085645740793694685604791b4816511223083520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385a102419bb759b364a782748a6479a8137a83b5601225034120, (packedPaletteRows 20 0x8e001e800f01114206a0254c02e2801104484834212e090d044680a2404958412a8085015a48212108884)) [(0x37a1802497a895b95643782498a6189437aa53795601225034120, (packedPaletteRows 25 0x78203c045d0812820f4086a020ca0064817120088234211a0891042b8123405120254c2046045b012d600ea8085015a422d2082884))] [reject 65, exclude, exclude, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 66, exclude, exclude, color 0xa4163b7891384b2799a27465079a368b2697178103242061340, color 0x032949b875237751ab9a8425ba90483513a9856415a21014320, reject 66, reject 66, color 0x15650373899866a7478b1a748382ba675445649201231051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 65,
    shareMany (0x674352844610b9a36758078295407b658499b764b911221035620, (packedPaletteRows 19 0x56082a840b4107a041c900e4055120a8122c048d8414c08a60242c029480aa02a4a04248292114904)) [(0x25984a0146089773b63756b5821671b5490165389b14223035420, (packedPaletteRows 17 0x159003a083501226011280a8a054482a2215108a8825c120d8412c08a6025290294050940))] [reject 65, exclude, reject 65, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 66, exclude, exclude, reject 66, reject 66, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 65,
    reject 65,
    shareSome 0x237487b9b301a9a3b61a766492bb96a43788a67b5604221014320 (packedPaletteRows 14 0x6820f30099403c4226120104488210c0495840ac0856022aa015480aa02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 65, reject 65, color 0x278947568a45987353a28934a7019873a5a6765102142032140, color 0x281b749359a18764965a46270549b6a76791b56303221014320, exclude, exclude, reject 65, reject 65, exclude, reject 65, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 65,
    reject 65,
    shareMany (0x0478a469ab6937b8612389707ba8412b0687a3a65612149032140, (packedPaletteRows 9 0x15300894054480a120d04856101b0415810ac04)) [(0x0497a4b9246ba7b7a12870b38a36413b9708a3955612192032140, (packedPaletteRows 13 0x94204a0845021a4811108682844121a088d0425610430415810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1858373540a646479709a8297a1860a984473a9226113023650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a4848b756901a9207564839b56b08713596375b5611234034120 (packedPaletteRows 15 0x16040b0117804aa081d022a809128089014c502e109704498215c091d8216c08) [color 0x07a28992b1a834549a750b594730a5b86789256143812012340, exclude, exclude, reject 65, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3490b68a7916b04b8a378a49273a40898a3b66512217b034210, exclude, exclude, exclude, reject 66, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x765b249439705a3703986a9245610765894a64578b11223034120 (packedPaletteRows 11 0x3e021a8417300b920548086088704218124308158210c08) [reject 65, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 66, color 0x3450877b06249659683a4b48159a4780674358a211523061720, color 0x6a5087a106a7965195483965458293a03748a9b221731032760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x264794a5b0678396073b253975418b07359a5b965612142032140 (packedPaletteRows 11 0x5e1022840d4086a023c80a22417048a8210c092a0250c04) [exclude, reject 65, color 0x1b84a7b087b9547708529a13307a24b6643ab56325115032410, reject 65, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x07697348934a4b687b04b58732a08b752175656153621021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 65,
    reject 65,
    reject 65,
    reject 65,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x655908347a207a8a1436879193a64a27986506547412321019530,
    color 0x3481624a89436a79851a90459568779182627598560123a031240,
    color 0xa857628239943075490921876453057461a861a54a13162052390,
    color 0xa57226a4383168593463748497518796025675a89a01213057240,
    reject 65,
    reject 65,
    reject 65,
    reject 65,
    color 0x34085a247089498723765497a458a917350567a865121a2032140,
    reject 65]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 1282] treecertify1216_1282 (by decide +kernel)

private def treecertify1216_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5238698ab957a03475108645a26b93b629769b781010121726350, (packedPaletteRows 25 0xb9004c102e021284154082a014cc022500912098885c240e108f04838121b08118108b009540229011281092044842212110896824)) [(0x31256489297a402ba6307645679a8756948953768010321451320, (packedPaletteRows 23 0x5e080f0097420a9205c48122109102a8283c112a084f024a6101302216016a80b5205a50212416908b44222122d088a824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46589174b35206998264895318a46475793585b023112023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21369b885304b49a076455862a4ab938a8b5696310221518320, color 0x0946625854137aa714780944a79558709a57939213231018240, exclude, exclude, exclude, exclude, exclude, color 0x2589745136367098ba6455b629405867b839467013221481320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189a345b3b8026994a624895b7514647556b4a837803112023610, (packedPaletteRows 20 0xad0045080a8211408a940549016404114068425c12260485012a6103b0219804ab0074845240a90904842)) [(0x156928452780369497aa3795ba9146475354a6827802113032610, (packedPaletteRows 25 0x17808aa082d0226404114088904444222115090684254142e090d024661053022d8048b0075405a902d4056940b4905a40a90916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0xa588427331a075451a07196793b4958bb4598b21302219835a0, color 0x14b930a83569b4a26528675b8a124b8492ba356603115023410, exclude, exclude, exclude, exclude, color 0x5319896463a3078794063b82a78678262854760140521421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x167984250475ab867b9638a91b3789953b76856204116032410, color 0x2b75804346461a9a6309b5359a27a704386ba68115223015420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369ba158ab4205498a48203974a680675825196b5613162023140, (packedPaletteRows 21 0x7a003c041e0092820f408b9805c901e2115090a8423b0411810ec0275803aa029480ea0274882a421d204e890)) [(0x1453660858b849b769239560ab8120467b92a4589a23115023410, (packedPaletteRows 23 0x25082a811740239401c809e240d1086881541222089701276043b009d600ea80452032809d280e90874811a241d090e842))] [exclude, exclude, color 0x42b631978a9524968385b719a60476b85469aa6023115023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x69a2403b573075a794b579679ba4368054923b1121215043270, exclude, exclude, color 0x174935678960484695a033a9170467672a459a8223115023410, exclude, exclude, exclude, exclude, color 0x178490797b358464826802a3b704678452693b6532115032410, exclude, color 0x859247571836ab830ab68b56919ab516372596a021213039280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a86b204135075b7568a7146326947568405487b9613221083520, (packedPaletteRows 16 0xaa1055022a804d202b8903c212e0490c20960843022d6006a80a4884a420d1212884)) [(0x736548061530856249a872b6b98744367502a7349a11212043580, (packedPaletteRows 18 0x1f100f820bc041d040e810b202889054442e2115090a8285c122a0296c2066045ac02d2410890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x251691749a828369578305b4b7915746b476984032613037210, exclude, exclude, exclude, exclude, color 0x3417946a845308b590287949675b1059769b565273612012340, exclude, exclude, exclude, color 0x356647585374a1910847598724724689a486329013221013650, exclude, color 0x6832249ab654a1610a83698634358724b58a959010251413260, color 0x265b90380858a4b3482b616b84436750b3469a9511212043580, color 0x8967263a08614a74019752b7a4a947637b948ba310221413620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3644b82978209ab63749b6b5174765012653b85612513013240, (packedPaletteRows 15 0x4d082a8215408aa0124480e1211048781243081d8210c08858022a029240a908)) [(0x0a3824b529b6a094b6354a89ba1987650186932b5612513013240, (packedPaletteRows 24 0x9a10550092600d24048a024420e120f084682834121e048f01476103b041d810ec0275803aa01d404e92074883a421d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x59729348a5706486706257131589b9182468960140337125430, exclude, color 0x042848536a5b0a354ab469b1a475601983ba565213912012340, exclude, exclude, color 0x69350267144755a6737a961a874629489583484101223039560, exclude, color 0x4a75036917232b76b4a757a648b6a9512496396201313054270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a734037ba926872896924804658079ba985a6371611412025340, (packedPaletteRows 18 0x17400b8805c082e012a84154089a011ca01a1205042680a4b042d8056b0085011a482d2216902)) [(0x2b3697a83b507684951074859524568b95681b43a810223413620, (packedPaletteRows 19 0x3e4006821740809203c481e210f10248420c051d820cc0295804aa0254054920a4885240ad120e884)), (0x9577603838a237b489a024684656a705982356a71511412026340, (packedPaletteRows 22 0x278013a009c405e082700574205a085c482a2207084b8123b082d8216c02b5805aa02d4046920b4885a40ad1210884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa5364709983b88923794646506b358328769515211412026340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0366983a38a5a2424709845687603a9287a3615711412026340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2314804b9b6793a5b8196a6a42bb94638836a914560a221014320, (packedPaletteRows 17 0x1140279203c501e090f04478215c0505840ec0876013ac01d5006a0254903a421d204e884)) [(0x0129429bb7887a65b37504a867b3a5079437a86b5614321014320, (packedPaletteRows 21 0x178801a10550206805328099204c808a280d12028845c2122088d024b61013022d6006a0254904a42252054884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7418392b943a85b3a652a74bb85497a58719404100221571320, color 0x489a83537b0765267b24a76389259817a42b960110534124530, exclude, color 0x162ba8485925ba4b9a33b71a0648579356a4249503112023610, exclude, exclude, exclude, exclude, exclude, color 0x382b769749a28497a3ba1b870a48b29432b6856106163023410, exclude, exclude, color 0x0a5978432b982a315082b59a8450971783a5b65413721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2417a093a53098843a6824959ba641760b58621a5635612012340, (packedPaletteRows 19 0x3e8026811740279803ca01e4057102382144092e024ec2076080b021d8054a4074903a441d210e902)) [(0x8620449aa6318676832a75909518a1756b7532985030412912340, (packedPaletteRows 22 0x2f004d4086a015c8092240911048845c408a1217042b8095b08298216c08b5805a901d405694094905a442d210e902)), (0x2a86b09ab730948a477498254716817609578b165635612012340, (packedPaletteRows 16 0x2e0016400b0055410aa0455008e4807140b8481c10a20482c08b5202a80a52412908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b057a267419845b769a0581461764a978b2390220513413250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59aa882746390127b40594b485a1357987635a826010232135740, (packedPaletteRows 16 0xbc044d021e804928088905c420e090302476102302198056b0095205a80ad280c902)) [(0x75904627463051b68a83ba2b498185974a3b84799a10223134720, (packedPaletteRows 16 0x5e002d0816820b4085a0154809a280d1106884344086048cc2055202a4815210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68b5a2b4637ba65374927a16145876783461550010223134820, exclude, color 0x259ab4636899365b34018a2460574884b1659a5011223431620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a55237186b9056a79801476238679748ba7684b0610331421530, (packedPaletteRows 18 0x2f08098204c0415022a804b280b9202c80ae2811110984214121a049301456105b022d5004a40)) [(0x847ba35734ab96956760249114a835918b72b87a0610536124530, (packedPaletteRows 19 0x47002310118208c084d0812805730079401480aa2813120684854110a084d01226083b02295004a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x53b6274689406a3840825a396a1a285bba45980210113532460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a6035458572979242760237a4947a58a57b406110331421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a47583b981849436767902b27a3b60a89286b745612319042310, (packedPaletteRows 11 0x57002a8215402794044481a220d05048122aa0154804a02)) [(0x0578934657b802a326264a9746514a67872869a19a10352184350, (packedPaletteRows 20 0xbc2006042a8407300b9205c500e204509018425c142e0903044b8210c092d8416c10b6015aa0254816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1742ab658307543a78a502b2ba064857b864397582113032610, exclude, exclude, exclude, exclude, color 0x377a06a281038948748a96795976a086492a565213514042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b5289589b534a74a663294a61b0648573249b7aa702113032510, (packedPaletteRows 13 0x17c007a105d041e24091086848341402088b04268092b00ad5010a02)) [(0x1377396425048585ba2876a9513ba6735682b7a35604112032410, (packedPaletteRows 16 0xbc0255021a805330049404c50222413102b842041122049701476103b02114816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x843527a9404653156ba179a7815279487b4357b1012230384a0, color 0x13928656a3a94a77289a8b960725862a65b8365404113032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a183a59b6274469b7830b497a2768547326b9aa510123423610, (packedPaletteRows 15 0x6801b08114208a04450096500d14098882c242e0913014b6081b00a1500ca02)) [(0x234b778894056b469053b85a8211869576375941a610223153420, (packedPaletteRows 14 0x2f401341009205c809e280f10868810c2112048d012a6045b009d500ea40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x68a0247058a46129b54ab58373965838b629a97510132432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8367483905ba5694605215b8660a978492753a5713712028310, (packedPaletteRows 16 0x2c104d0406810940289405c481e220f10868422410ae0488c10b604430099500ca02)) [(0x81436744390525a657b062b958660a974a2675399a13712028310, (packedPaletteRows 23 0x47002340118808c085e022300918022a100d022a404f108a8812c242e0915042580a5404918416c1046041300ad5016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x463ba7185a30541b752840799a5680167857a8635622163032140, (packedPaletteRows 14 0x1310098204c044d022e6011280b92054502a2415110988414240d8410c10)) [(0x0495256874187063799ab7537658ab2a98036ab8ab11223035170, (packedPaletteRows 15 0x27001284094104a041d00a2500510828814c242e108d02498091b08298212c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b26475953a08a6b308a6973a8508a215295a18b564312b023140, (packedPaletteRows 13 0x17c007a0434c026500d2024890244412211308478241c04898112c02)) [(0x062398a85620b14679843a479561a9580a3591865643152023140, (packedPaletteRows 18 0x2f04174207a085500a2501314098903c441e120505028215c091e028f012261013041d8104c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb325246703788a95a5706947a9260b57419b47a39611423031b20, (packedPaletteRows 14 0x2f20178408c101d08164055110a84834111a049501418092b04218110c02)) [(0x136965b42087b48907215a8a529586374a3754697920131435620, (packedPaletteRows 15 0xe080700574203a0455009a6015202689044422a205702466105b04298116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x38560770469a2b4b8979a7b8458a7017a4325892113320214b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x03992427876aa8641327606a79574539ab5436985618152032410 (packedPaletteRows 17 0x1804bc011d080e8117402494044902e404510288245c109e0497012b6104b0429810ac02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0381427793a9b76a0b6a167b67a08338ab24756249112032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x967b048436579625ab328750a8b5110784683249b613212013450 (packedPaletteRows 12 0x9c804e202704138089c0235081a810928059203c80aa2115048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x0a6574825318094a38a674a185793a501726565236412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1628a0b8b73467437505a26bb199725687ab36845623114042310 (packedPaletteRows 12 0x9c0225082a6005202a8a054482a211308408284c0902028f012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, color 0x93480a1872751a6b72948456b3a0877b283956a014312924310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b9a605a4785477849049a495a22750a612768355613621021340 (packedPaletteRows 14 0xf40078803c105d082e811740289204c809a240d10818814414220911044) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b6937278aa1544523a8b05a8628b576414379869620613413720 (packedPaletteRows 9 0x1a005c042d02068055140284854112a0851024) [reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x340529363740878a61a7589652861785a31765349610224145320,
    color 0x8a97165a5824a848275240393154647567394a586903112023710,
    color 0x740847385662a12a5650287965493a8163987251a610342197340,
    color 0x9a6817542775403968826aa15698356a92479a855604112032410,
    color 0x58042763986a9164859340a279446a85793478517010223153620,
    color 0xa234139978675a36784062817a946a379296748a6508112024310,
    color 0x6a09268587a5a541527940345719863717394a684010232139650,
    color 0x4a35889a13949867248a766795a716850a2169755603512012340,
    color 0xa874942a37509a588091762365906984a59386426512137032410,
    color 0x890a59741034a3786487a548a6971586035162795623612012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 1284] treecertify1216_1284 (by decide +kernel)

private def treecertify1216_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26536a9883510939a175474ba260785943679a68b810221715320, (packedPaletteRows 19 0x26021a84094083901545012211510488482308158108b006540029011241290874425a12110894824)) [(0x83ab06431569375a98b546429a8264930577b42a0b10221571380, (packedPaletteRows 21 0x11a008c8046200e8407402b9404c901a240d10868814c14120913042a8123b081d810cc047520225011240c824)), (0x2b4a108447930756a311b9795b885692a40982745632153032410, (packedPaletteRows 22 0x2f8005808ba103d022e8093402a98054a02a404d12088424409220294c20960442c02d4810920b4842a212d0896824))] [exclude, exclude, exclude, exclude, color 0x34a946b25707587964a4b869141563875b69ab8012132032540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a730196965872639854682654a532477284525010321471360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4ab18019257834ab7959476a48b387654523a4987902132032510, (packedPaletteRows 24 0x6c0455081a81154045a012c8082281712068844c241a09170246610330099600aa8065203280992802920148432408d090c842)) [(0x874b2014357468967b554a19562287654a36587b9a03113023810, (packedPaletteRows 23 0x5e802310118207a0415012a8057300b9405c902a4041140a8812412120845024b610230211804ca4025015a502d2116848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x748940173659b6a2742478b9542a71136298565503163023140, exclude, color 0x7849860a537ab7a62942ba161b86973172b89490231130238a0, color 0x1693057645a2784a3186495a2389077628a9108230121436750, exclude, exclude, color 0x39b495aa2606585486647b86493b4a21489358a102132032160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89a190b4436207967a7158a761bb2876032b57465643123023410, (packedPaletteRows 22 0x238011a008c4046022300534209a044d0126804d120b84214122e028ac08a6015ac025500aa0254a02a4215120a848)) [(0x34576a786852091b6412945483707645889245679a10332128630, (packedPaletteRows 23 0x5d082a600f280a8a054482a2115104a8810c24060256c0896015ac02d5000a40b5015a502d2112902b4485a142d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x2a657693b1608549804878a72498076a3547678151221043520, color 0x2b47048667564983a5318a9521654735a91749a010223135620, exclude, color 0x73440681b98357a89a786a3907546812974869b210132624130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42781398a59074b670532794566507892965756318142023140, color 0x57902b6a7527b58638118b49065487861735434410323816520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9837532aab9086689bba3716584201975a65a2794710213613280, (packedPaletteRows 15 0x4e02024807102b82814092e028b01246102301116008a8024902241111208884)) [(0x638b4208a96076854972489a134139475605697b4b15212013680, (packedPaletteRows 16 0x7c081d00ae6015280b9202c808a2405102a848542126090ec2076045242251206884)), (0x5b89420319807547a83678627a48a9746b073b49ab11221063520, (packedPaletteRows 15 0x2f0017400b8805c101e041700894206a044cc0264807090380a43020d6006884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x4b73b26885675694b507613674219378752a998013215013260, exclude, exclude, exclude, exclude, exclude, exclude, color 0x285309a58407867a2947661413649580a45624a713212913870, exclude, color 0x285a365176748a390547a69564973a58349a759011221046320, exclude, exclude, exclude, exclude, exclude, color 0x5a97246a63085628a48768367408475a345b27b113212013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12965a7b4370947ab59052b2715840627345297b56b3113023410, (packedPaletteRows 23 0x45011a600928069203480aa281510888825440a6121108488124405218410c08860142c0215008a0284904242212050890)) [(0x168a7538846936ba7906574b2a525473832957b47501a21021360, (packedPaletteRows 18 0x710038026a1025020e8053240a9012c48260a09048b8124308218110c0245404a482d2112890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59882139ba30754ba2765863a20748693375a849a910215473210, (packedPaletteRows 13 0x98206a045ca002480d108b8485c21218404a02b4902241111214884)) [(0x57334679b2a802a6812a96465084369711928a349010552184350, (packedPaletteRows 21 0x17880aa103d021e804d300394024421a2057090b84244142a0486c20b6024b00916008a80b5015a482d208e902)), (0x024a678b895574358112b9465935610786b78925ba10342126340, (packedPaletteRows 16 0xd003e400a8413404a98054a02a481520238903c42260483012760132a00d208e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x57480a4b8307662a52358a876195741b3624a47310212513680, exclude, exclude, color 0x81275795b302a846489465093846759358647a0310712425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42187b599b43b2687315a2b6703a789b6793681b5604621014320, (packedPaletteRows 20 0x4c042601130047240a884044126121504878090b08298092c0255803aa029404a92054842a41152046884)) [(0x431950a882723569a715a7928b386475a78543a65604621014320, (packedPaletteRows 26 0x1301178043a105d011e805330099404c9026404110488485c212e0897024b80a0c0485840ec08160152c02d5016a0294905a422d2046884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0314b8959a9207284a12ab58849ab530753ab65132451031420, exclude, exclude, color 0x74185273612944654a9851082a7659637498a9a103523083610, color 0x2b583691764a98345784290497385631a58799a501221041320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05b6a734197015a26954563b49a576236548769120312724310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x362891742ba0785692b5897413b0856479871b544a10332591630, (packedPaletteRows 16 0xbc083500aa4815140284854142a0915044a8215c052d8408c0826010290192416902)) [(0x9a70a2454610465691625873689359a478549731b810232137460, (packedPaletteRows 19 0x4e042a84154083a024500a2404512028810c122d8406c08b60152c02d4814a02b4a05a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x278856bb35398974360574b91a34b839b751414012612072360, color 0x08b98a44575a8365714637a9b6508753476b8a9210223134520, exclude, exclude, exclude, exclude, color 0x489507660719b52a862521a9ba45803a6498516213413053420, color 0x5308a4697a66b722358a947578503a12638b784011292531690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a45283891760b9360aa267b504963a7765a49b6141221054320, (packedPaletteRows 22 0x2f0407802ba104d021e805128079015c482a211108458220c1096048b014b60242c015481094084904242212090902)) [(0xb3a28107950243a958874785a7496853065139845612661041320, (packedPaletteRows 19 0x1f002f4017900bc205e082f0117804bc0125021e8085280a8903c211e048ec08460253008d4046940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa5348b7790924b2868b267533048b57649b8765112651031420, color 0x7a02a98455376b5373064ba9276184968b2a78b015263934250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0172489657a967b38a9a137295b3854a0974a3565612451031420, (packedPaletteRows 18 0x2f0401810ba101d01226005280292044502e2411108984834212a091702498091b082d8096a80)) [(0x017a4b795229ba43898a13729583854a0796a9575612451031420, (packedPaletteRows 15 0x6040e808d40269015c482e211710488483c121a084d01236105b022d8096a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43299875ab03a6a843718259087b953a85b7956a12451031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13849a125604378a64b74693458657a3872a86935602152032140, (packedPaletteRows 19 0xe082f02038029a043d00aa600f20288904c422e1201050b80a5c04ad8416c08b6014aa02d4816a02)) [(0x378a5b42795479195706484b3569a50876291a358a12132032140, (packedPaletteRows 13 0x18104a043500ae6015280a9203480ae281712068814c05218110c02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a892635a4175937a02786497a8365a82539656104612012340, exclude, color 0xa8870329a32683a10675ba29b3708541657a865764521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b15942978360b475a0696a7026754ab4a526b75612139032410, (packedPaletteRows 19 0x46100e81074043a01449022281312098815424220a1104888224410918410c04860142a0154810a02)) [(0x95ab7237680398359a682146510369785a2859678b10442152340, (packedPaletteRows 12 0x9c085cc02e5001240a9010c212a0843024a809530109804ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb760a573a3a9b822581465094318a7123794696510242147350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2319aa875469b01640678649a047693585783419b835221014320, (packedPaletteRows 14 0xb010f28069202c80aa209510288242c10ad8116c04b6012aa02d480ea02)) [(0x285746b1765130a40659b892440a7369b39b85749a3122104b320, (packedPaletteRows 13 0x178088a1045010e804b2406884344096090b04456042b012d8052a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2694b871685970754845b750873b46134756ba5361221041320, exclude, exclude, exclude, color 0x248456b8a609b079513657305b4976b97563865712132032410, exclude, exclude, color 0x250897831b7904650b14857a0b98543975248ab113223453710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21365a98ba3879630167b4825489736a59a536185604221014320, (packedPaletteRows 13 0xf8201a105d022a2109084b8244c1082029301276043b0095500ea02)) [(0x276b45717685a98690544892705a8397631589676a31221041320, (packedPaletteRows 18 0x2f40094083a015cc02e501724039012c4816210110498484414020896c2066045b012d8048a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0b699338b877a38a149257467063b81384ab756426a21014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a940153476028b57628671b29592b754a0864955633116023410, (packedPaletteRows 10 0x2b800f808aa044500ae240708498124c050a024ac20)) [(0xa475927164346029a58075753690364a879b9a766811232031450, (packedPaletteRows 15 0x56102b02158084a102500a6600b280b881442406108704288095b08158116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x15790134785b6a779508b269029a6748284b665433125023410, exclude, exclude, exclude, color 0x3459766a428707284058b8b5310a54674756aa61123320154b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x01b4325758a9b18a87602a5b868a04b7594368515634221014320 (packedPaletteRows 16 0x9c01350126804f28099011c480e2095050682254109a049301296104b02258096c02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x192079a8aa57b04b2675193ab940672ba756956436112024310, exclude, exclude, color 0x675428347b6296aa369a3801975384784a9129b100212314760, color 0x074325746ab5989b12a9766ba49037913ba7456136221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3879a5b41058b419726a69b730836597456a82b92a10232436510 (packedPaletteRows 17 0x178203c0145081a810b402a9800c502a2415108a8823c24060a03048b8123c04a5810cc02) [exclude, color 0x34507621075a4b38b596982b79b4809674b23b8211323046710, exclude, color 0x189a0460b78534a52764153875469025a6738b423611202a310, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x3a5047942698b617081169a898407667b42a9a8213723063410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a9294273586ba547850138a98430679a67435a95612165032410, (packedPaletteRows 13 0x17820ba103500925005202b890444122108705088125b022d808ec02)) [(0x1a3b824760a4475608637a91592605b8739b6a755652113032410, (packedPaletteRows 15 0x25081e8115404294044501e211310488814c211a091304448124c050d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2574095436a096376a1578ba92768a753909a3568614221014320 (packedPaletteRows 9 0x178083a102d021e405710848420c142e0913012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x09831a89b7239a4954a1857b4a6ba089168b565236421021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a6ab377240b9295164081276a5805637397b4a65645321014320 (packedPaletteRows 10 0x700534202a0434a00e4053120b8844441220891024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x563624182707a8137979ab4659053b648ba89742a810352452310 (packedPaletteRows 11 0x2e009a84134046a0144a0024807202b8814c2126088f014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b7829b4a980a6a801676287b976083b51476a985654221014320 (packedPaletteRows 11 0x1e800f20078803c014d0106804928048420c10a60493014) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x597336225a0748642a4291a845280314975754369a10686175320,
    color 0x84619842573980a7317a464396aa5679312697585602152032140,
    color 0x57399568a4208a72814876645a3489761642a7190610352124350,
    color 0x16892354863278a736515a276745930869183a576504921014320,
    color 0x79073859a642a664863165a78204189575328974a410523123960,
    color 0x8135a96479809a35105778a250458397663947185624621014320,
    color 0x79452476308987456351a26850651479858396479a10223136420,
    color 0x73a651a8403898a30756548a78960357431547a86521221041320,
    color 0x84a1429a5690483570581a97302594a7397a28466532118032410,
    color 0x3a869784018353671067948a24970a685a7365986524521014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 1296] treecertify1216_1296 (by decide +kernel)

private def treecertify1216_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26417403bb590859827a8672795a4375a609a6175613142023140, (packedPaletteRows 14 0x2f100d4206a044d00a2241709038425414258116b0085204250292110848)) [(0x19248b7858537064ab92506939a18073958649a25643112023410, (packedPaletteRows 20 0xbc801d021a805730049403c902e2817110b8845c411a204f05078243c10a9810eb00a54052901d2116848)), (0x43718054a897209669bba9687a534a285b096b155612146023140, (packedPaletteRows 17 0x7c004c401d040e808740229203c422e1215084282454111da016c0855801aa00d2114848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a4988051753472962a679839746936a1876556013145023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x438a0b7685720847baa63b767459b58a60a9556112142023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38297b6575068465059878b7697904b69b824a6121231031250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94318815ba49274652707a86b76383a679578a955602142023140, (packedPaletteRows 14 0x2780158809c042502064051120088844410e1097048380a5b082d6002920)) [(0x492b5137978aa3837ab0654759462234568654a98b01121025370, (packedPaletteRows 15 0x26082684134109a023ca02e480d202189004442a0a150486821530819500c908)), (0x94b61873aa4b274182b0a586ba56838169b768955602142023140, (packedPaletteRows 15 0x4f002740138809c0425021e804111038425c120e0286d0056041aa01d240e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x813642a89798453b9606547a25b9476897a46b6301221018320, exclude, exclude, exclude, exclude, color 0x869421546453725b78805975b8ab7624728a6b1203113034650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0451431a7978a565968890677846829507427654b623123023510, (packedPaletteRows 15 0x1d40128413280a92044142a0895042a6805b082d8096b0045400a482d2094884)) [(0x02a761734a38b59987a5487646534805a6989a636521121024370, (packedPaletteRows 20 0x9c102d040a808540279205c50062415090b8285c11220847024b6805b082d8096b0035405a482d2088884)), (0x7354863878a9b64194a06548a7924906357923ba5621121027380, (packedPaletteRows 17 0xf8803a1055022e4809202189034421a2041050b8224c10ad8416c04a5401a48012094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a518319676465a594770899847285062675484423123023510, exclude, exclude, exclude, exclude, color 0x30440623765a3185a95604727a754038b8a547a181226186320, exclude, exclude, color 0x958670323a4085862a20756b495987baa65847b123113a63820, exclude, color 0x45830538975076896406867a2690357472694a1123121423580, exclude, exclude, exclude, exclude, exclude, color 0x7560922b50869541a8037b9a6307a5898a6541a321121b83620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297a884397636b0451606547698b11425b8b537a5a31227018360, (packedPaletteRows 14 0xb01134209a084d01268055300a940444082028ec2045805a90012808908)) [(0x45927104364b387783a329b0ab8650756488b9249521151082730, (packedPaletteRows 15 0x26022a810b40269405c902e2803120384854122e088cc209604529029240c908)), (0xa4836872478251053a906547691a4193648b576994213250183a0, (packedPaletteRows 18 0x2b40158404a011c80a221111022824141086048101476805b08218116b00b52002501d240e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x384281ab045749a25832679a4160584a91a7350015213936820, exclude, exclude, color 0x6372a068465b4a845708256a195740a772548b5123113032460, exclude, color 0x3b66a5894594b21b46563892a6534078298baa7021121035460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73152746968458418965239657289367b708a6b004134230152, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3479875a89520641529680a7b46890a6879a97655612142023140, (packedPaletteRows 12 0x3e001e800f1007808ba043c422e0915042b6103b022d5016a40)) [(0x1944706578a306bb538a8725297188a6740628a45623113032410, (packedPaletteRows 13 0x178209a804d082682134049a0124c0125015050b8122b082d8114a80)), (0x249150766893084973aab576742b9ba576086b955613143032140, (packedPaletteRows 12 0x2d001620228043202888154242e1095050b8224c09295014a40))] [exclude, exclude, exclude, exclude, color 0x8729136ba4609454781a496654925b791927b56203153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a4479b7823097b53829529b5885b4979754b56023113032410, color 0x53281b3b4767549708a5b2857a7a38b9a4b8246103124023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x084b4b637890a2681295875b2897465b6795456513173023410,
    branch [
    color 0x0312b447390c7a8b8c7aa588a25b097a54564512137032410,
    color 0xa371538405b9426058b890b483a575c86768247311c023410,
    color 0x5398a49406a564ab5067b297b6549964287a2213113032410,
    color 0x0437279a386148695a60b9476045861a49561152232087130,
    color 0x0816a95568047529a387734347195606a42a1382212073680,
    color 0x025748c57958463b3940c94640958975bca83312112072510,
    color 0x98460393685a814458b7b57a690b176514b51123223073620,
    color 0x375624ba87a173865898680b674534a87b5604121a2032410,
    color 0x68543a109a8576974056b15495738a3964981321226041320,
    color 0x069898ba85436ba40c45b17265098bac19512423113032940,
    color 0xa2486ab09754782570467986017925a56495113233408a130,
    color 0x034687b483ba574826507a575463b96457562213118032410,
    color 0x325842a4857176878963a9086234579a56560412137032410,
    color 0x054a8c4239b8c73a6089c36205ab89a528671251141035240,
    color 0x32584267a48361658997570a82453a8576560412176032410,
    color 0x0736cb94c87a864180638ba274a803ba8b563412176032410,
    color 0x49334770665790584782557803926b6953a92a12114024310,
    color 0x0a258983bb54978ab0c3a37b094a549b85562413118032410,
    color 0x03a7493963027685836769b4b7651905a4b91452212015430,
    color 0x06ba48595166457780a43a87360a5836ba481321224013620,
    color 0x68584a37095476195064609765283a367b152431121023740,
    color 0x0512baa4789b84508597a738450ab8ab73563412172032410,
    color 0x8a967ac4b80640c36a73c30894657a4c87b41321221013820,
    color 0x784b160a55b4387654bc734576b80ab783950321221641320,
    color 0x3a942a26370a7b5176ab86547ba65756b4560412132032410,
    color 0x25a07694735a87618083b308456b2642b8561423157032410,
    color 0x439367b64892578b6529868b07249a5387560412115023410,
    color 0x908a76847a9641926087320394a783a869564217136032410],
    color 0x07a42b74723856b3451395b6299084768694756512183032410,
    color 0x198708538640a9266a798756b53a4790a734556432112023410,
    color 0x423389a785a706b69487563b697549a3ab96456012112032410,
    color 0x732140436b928b5976a98709b605b3968659456413128023410,
    color 0x59684086ab98737ab2674104563709851a4b720112252154360,
    color 0x396a74397b60566815057485b75708b6b43a989121224014320,
    color 0x654351748362b0b78306548b20395467a27634a781121025380,
    color 0x3841747365482aa9285989a6206539477396456012168023410,
    color 0xa3b806954606a1b3a874053489904b68569b898121223134620,
    color 0xb324364856097558a779a8949750463878523a6214112032510,
    color 0x164899b2a637469b387ba90a7808274ba682a56423113032410,
    color 0x437988b29a806565bab2687a6925ba897a59b56013113032410,
    color 0x274382949aa0b465a8926983b736584a864a956013112032410,
    color 0x8547184a5939507302987674906528b4298b646123163032510,
    color 0x138976459248a6472758985740b975867258665023113032410,
    color 0x0a58284b4a875a4967730566b39345708a76456312112032410,
    color 0x41b96489365b569305748b61783ab016a8b598a321224014320,
    color 0x850b79050913473a9854761b13746590ab586b6321228a18320,
    color 0x437887946039954bb2067a950254b8398657456213117032410,
    color 0x7a86604347083a937258764a4749635180a8520152212516370,
    color 0x7a14369b565380a935058474b60431b6643798b921225014320,
    color 0x794b1a63470a34a3b958367b827b594094a72b8251121025430,
    color 0x853764896b1307ab329164655480391b7b43820012252154360,
    color 0x088a759a344950465a396b6836948a509438b65212112023410,
    color 0xa073092818455417078468526943708538b474b261321619320,
    color 0x7b2536a9434a7b675482056ba535b2a7a4b7956013116023410,
    color 0x4564061a7878297893760825209534683894656132157023410,
    color 0x4a8236574349987a62857b9629348a60ab97256013117023410,
    color 0x300964867650857a4625b58917a54820a5b7298213113234760,
    color 0x2889a4a69024a9461309a7b604a38b26674b856312189023410,
    color 0xb20b427538a663959386078b806a49b2a792456415113032410],
    shareMany (0x03792845b5459a6a672a9016872285074b64a6986413183023510, (packedPaletteRows 9 0x178803a805ca02e120f050582114092d8114a40)) [(0x0a297346b58295b4587064168975897406b764586413123023510, (packedPaletteRows 18 0x2b80178803a8055082a8215408aa025500a65013202888814120a0885042260413011d5014a40)), (0x02876a4359a8759b9970ba1237635ab60744b8526413129023510, (packedPaletteRows 15 0x15011e500920288a054422a20470848828441222088904286042b01295016a40))] [exclude, exclude, exclude, exclude, color 0x0371285995b58a0a69a6bb6a7298ba657256964213183023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x326b592498509885935aba84b67824961b64364012143032150, exclude, exclude, exclude, exclude, color 0x5374486795a0a40674886a5310236495651a993212137027180, exclude, color 0x0739225746809b1ab67a89733768b5a085a6964512132032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x832a5954b78675981067487b48524706935493621631121024380, (packedPaletteRows 15 0x568026601528069205480a62213108b8485c21020a0d048a610130229808aa80)) [(0x1b88534964b2aa79807159792a542a79b58954b75603123023410, (packedPaletteRows 20 0xbe000e800704038083a805d082e82174086940449022404d090684224110a0849024080a4302298096a80)), (0x6705913a9b730b7a4056474a27623905a68a43928451121629370, (packedPaletteRows 11 0x36200b009742059010c48261209048b8124308098110a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x426a8478957b1a390564852a846390a24786a9bb51121026350, color 0x1743a9ba842869280a3b9836177396b89876456402112023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x762a9b47b561248130754826984348075965a3678901321516320, (packedPaletteRows 12 0x7c103e020f0081410998054a026281311098815c242e1096d00)) [(0x1628379bb56057984250989871ba04682574b9865643113023410, (packedPaletteRows 17 0x17880ac021d401a840d4106a0455012a2097090a8424c122a0895024a80a5340098404c08)), (0x8725139497aa6643a06548b6a722a403b973b7894901121827360, (packedPaletteRows 15 0x46202304118088c02050416500720218905c4226121505038212b0815810ac04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57426b53477998570a864896a1614058a9a45a3102212916570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086425171a7903496b539852a939834a6b06b8a47931221081620, (packedPaletteRows 11 0x5610228411408a9203480ae2217090a8282c12118414c08)) [(0x0ab8152946470284a58762b358a7a3458b037a699721131035420, (packedPaletteRows 15 0x36102a820d24089010c482e210f084682434110e084f024b680330819810cc04)), (0x7359a06b80a681273b496724875489573606a8495631251014320, (packedPaletteRows 15 0xd082e8207402a98054482a2205108a8824424121097050b80a5b082d8112c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5344387696307b92079b887b65a064978156428112252051430, exclude, exclude, exclude, exclude, color 0x5348165496a784207651692b702954686b9879b023113732410, exclude, exclude, exclude, exclude, color 0x58730414069b84b69a287237547ab5206249aa9121338071630, exclude, exclude, exclude, color 0x86b4754538317595a626a819723940a1a416717003145236082, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a423875ab984476b1906292b5a6859402a82ba55613153023410, (packedPaletteRows 12 0xae005e100ea015420794034411e120f084b82834111d8416c08)) [(0x07b843349694aa75619085b2a582a495087985725613123023410, (packedPaletteRows 13 0xf4082a023490122417108488134141a090d04468212b08098116c04)), (0x13446587a78b095a408a2529713b0294a37ab8745623115032410, (packedPaletteRows 15 0x5e011aa013420792034501a240d110688434411a2051084b8125c05298412c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34b978a72084178a79836a46b90836b79aa3556612142023140, exclude, exclude, color 0x57a68347796482610536246953183950745b893201192425760, exclude, exclude, color 0x0464787275a9a93869018523329056489645856213157032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a791343467598b9a7280561895286a047672a45623113023410, (packedPaletteRows 12 0xad005e082e840d402a9205c48262213104988144211e0911024)) [(0x187837a1946a0456948490b2b56490958b625b675623153023140, (packedPaletteRows 15 0x56100704178083a804504228111402794054900a4057108a82854122a0895042)), (0x2934497b5b71502831a0854667b89a384b774968b801321517320, (packedPaletteRows 12 0x2c4016022684134106a041c8092240111048842c212a0895014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x649534289a08617a65705835b9175ab6587aba7201332162430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07488539937375664a1a9740ba426408a53583421921121028670, (packedPaletteRows 7 0x350816805111088845424261087048)) [(0x037894a6a9383b056b16974a4562743b9a0b74821521121024360, (packedPaletteRows 15 0x56200e840d4103a014cc01e500f24098904c4226204d0908828441222088b024)), (0x89750941a43204661ba15867b383a8b95404a8595623126023410, (packedPaletteRows 13 0xfa008c4046081a84134103a023cc01e500f202a8485c120a0885042))] [color 0x178935a194720644867598ba85790a85b456956623123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3987245a491836751965780b89985764476355b061221014320, exclude, exclude, exclude, color 0xa41976376804831907548685348091a65964798221327016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa560467b2483b5a10854686938b9a0474578a1b721121027360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a631b9ba707548726058159a6905642a76a2595923113023410, (packedPaletteRows 12 0x4d005e200ea00f4087a015ca02a4811120b8484c21220493014)) [(0x5364a179b6707548526058198b640568297742899823113023410, (packedPaletteRows 16 0xac805e20170107500a9805ca01a4055140a89054442a2115104a8815c24121089024)), (0x09a413a86abb604458075238495257048695826a7b21331521630, (packedPaletteRows 9 0x35009a0134a02e2811090b8285c122e0897042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb16246aa7b5a7067085469371b092417452b378321135039260, exclude, color 0x7830264289a1699b86069ba24083a56939a5856154321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9615863475740ab540496a42b79b0915267278567631123023540, (packedPaletteRows 16 0x9d004e202704154206a041500a2281112088884442222087090b8425c112a0497014)) [(0x09312872647951867a218089b63653048b7b54965643152032410, (packedPaletteRows 12 0x9a104d0422811340479405c80aa2205102a84854142e084d014)), (0x95b3143a62083a849085467496a62a08457467858671121027390, (packedPaletteRows 13 0x13a009c404e10168117300b9405c902e4043120384214120a084d024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x18497a0353684a265879687929517297586726456503113023410,
    color 0x4965301a73762084928879a57a469853970a31566512142023140,
    color 0x942143a177690866578089a5a395458601794564872133202a630,
    color 0x352789a16165540a49806548698470438674a3768721321021350,
    color 0x2906a8345381709a916570485a204519386734a64611227875320,
    color 0x12793a08779446585946933851a4a365978648375602112023410,
    color 0x072984783671902a519560478a45630a5483946a6421321518370,
    color 0x79248018a4630945a3776519652a64257906a2988523113036410,
    color 0x47951a37358983026590a617a368480156a794656712242041530,
    color 0xa137508958a47363495067459654a9460788743962212210183a0,
    color 0x639a83679a37048478201a7945651708a948a1932512262041360,
    color 0x1a54804394507982a798a53921a623a845089a525673117023410,
    color 0x0a3756728931268a1259709825747805396568496431441015320,
    color 0x2743808669aa0879305748a524643091256964575611327124380,
    color 0x15484036364079aa985897529a21872a895406946523113023410,
    color 0x4989204a7a338a573657408216a0735968a3a8975611224014320,
    color 0x4639a5428908712730897a27a658a509364794865631251014320,
    color 0x97364565a4830a791087465269a204379653a4621a81121025380,
    color 0x600a8357752a946216947081379a858a290466459412331817530,
    color 0x8349a21516730877549570466754a4639a898a342a01221681350,
    color 0x84472638a9613509514085462a930598467693785a71221017320,
    color 0x9482317a6540865478907a1a689a09432687a9645623117023410,
    color 0x03344872a7819632a7204a25a988a45307698a675661551014320,
    color 0x4768649a582301359087457598a20a53976569a7a931121026380,
    color 0x93378174a5924894826680371965a534679746a55602112023410,
    color 0x47599856843031a3582a105964560379814798362612272014350,
    color 0x896403514a7902467a38672879575269840348a65612153023410,
    color 0x2075145a87606a639560476a78902935a784a3729831121425360,
    color 0x4935207467685a4399615052a690a584367817a46713221031490,
    color 0x344769782908a6594820a729a7502584679a76245613113032410,
    color 0x2480363584759a957091686875a7284a065967a25613123023410,
    color 0xa36184375206785299306a1975808a34967769a45642112023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2066] treecertify1216_2066 (by decide +kernel)

private def treecertify1216_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3a7541243487085651a83b162a674986a74b568a7610221093520, (packedPaletteRows 13 0x78803c044d012e804b280b901045012121304498123b08258116a80)) [(0x483a297437ab0756b585ab98381641923642b9a4b510215013280, (packedPaletteRows 16 0x4d004e4013100d8206a10549002281312098842c241e108b012768032a01d240c908)), (0xb239634805ab085197686947a897445196a645a37520123a23180, (packedPaletteRows 16 0xbe005e400704178082a0415012648132025848541212048ec20458032a011240e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x527b910349b87548964853169478a465853796a023112023710, exclude, exclude, color 0x6817b3965740a89a6535781a82b427ab68456b5120321027930, color 0x59487239b640656ab426ba77b164798545ba9a9110212073560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x830a36a7508559876b98716584710962b96a39b215213713280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63957140aa380658576b28474692576847a823469820113423510, (packedPaletteRows 20 0x1c801d0416500124059015c44062115090a8425c140a0497012b6804b08258056b0075405a80ad2416902)) [(0x5367a1485a7b046b84769a388a92534764326b519120121023580, (packedPaletteRows 14 0x17100b820ba101d021e4041140189034242a109702448094aa00d4056902)), (0xb341a687057807586b17a34648a254687a32b9489520123623b10, (packedPaletteRows 13 0x3a00bc805e2016500d10868812c242a084f01246104aa0052412902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x6894a03769739824ab742ab5641ab7183b976ab310212016340, exclude, exclude, exclude, exclude, color 0x367464395980758b56948367ba2784258174bb8120125023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9347807640854157573868696245782385649a5120123923410, exclude, color 0x054836728375607498a645794a548662891432a119213093870, exclude, exclude, exclude, color 0x36541065a0752976a94381497a296497583424a820113273510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182470367532089987ba98b739b156478b5b5a625643112023410, (packedPaletteRows 16 0xaa0845021a8091402494024902e4041110088254241a10950506812130829810aa80)) [(0x23965ba487108939a8671962a3756168957428755610432021430, (packedPaletteRows 15 0x16082ea017300690104502e240f110b8845c41221215048b6104b02155016a40)), (0x23b68b4989107389a767836ba317216a7984276a5610a2b021430, (packedPaletteRows 9 0x7420490104502e240904256102b02115008a40))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x41739034986a79638786a13ab26898747b86956210421021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0641928b4273786b894ab78097b850b977b359425613162032410, (packedPaletteRows 18 0xaa0154106a0435011a8049280392054442a1209084a8281c122a0254c20a6014aa029480aa02)) [(0x0391526442a783bba59a28509856a09488b42567561316b032410, (packedPaletteRows 19 0x26201f08074203a041d009e481120278a054440a208d084a8283c121e0895012761023009d5010a40)), (0x0281776442a3489b93aa72809ab8906a76a438795613162032410, (packedPaletteRows 13 0x17820ba101500ae240908438243410a2048ac2056012aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x369070646274859a34a27595762489a55a93681120113532470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073544a968a7a468185709533905478724a5656212136032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x873a936b46505645914a9bb2a79259ba69ab75236410123023510, (packedPaletteRows 15 0x3f002340118808c20460223004f4207a081501125001140484213022d804ea02)) [(0x7851b06743529685ba93b4b63973258b692a34566410124023510, (packedPaletteRows 18 0x1f800f8807c0145082282114088a014c80822815110b88454242a0a05048a60152a0254810a02)), (0x837a908b4a5257a5a1b934b2479754b8993285b76410123023510, (packedPaletteRows 15 0x46202301075009a0124a02a4041140784214111e048cc08660132a019480ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x95b63235417580ba34187726b4a79365a947687140221063520, exclude, exclude, exclude, exclude, exclude, color 0x9638475426b5795912874374687a456b85936a6210132032510, color 0x537129886390b54aa8692b95a82a4928693ab64013156023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa734814b65a8797b606385b19523897b52b538475602116023410, (packedPaletteRows 15 0x5700134013820ac0456009ea00f4082a0124a00a404708488241b02155012a02)) [(0x17842a4b356972b5606578b731282746969b83525603115023410, (packedPaletteRows 22 0x1340155007a103d00aa600728049202480aa2415110a88444412a205108498284c12220490c2086044b00a95012a02)), (0x32ba9158ba64b87a9063856137979438695836275602115023410, (packedPaletteRows 18 0x2304054202a043d012a6009240a9015c241e108d04878222410a60248c20b6042300915008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18274585a49bab46ab88361a0ab34874ba32565302115023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27861735437049bb9a434a658b296ab65219687b5610123023140, (packedPaletteRows 13 0xf4207a083d021e8093402494004502a1091048a8221c0495840ac08)) [(0x1926853a43707947849b5762a96153a658b27b695640112023410, (packedPaletteRows 16 0xac0445402e82134048980045022221110888815c24121097050a8243c09098416c08)), (0x13a205984376754726a9736a89512b47589a26955640113023410, (packedPaletteRows 15 0x46022281174043a01349002281710498485c211a090d044b8125b40218414c08))] [exclude, exclude, exclude, reject 0, exclude, color 0x271a5ab9975580b8a748237893643418655896b130212043570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2386745a3b597056b7864812a675b4289b68346140123023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6844739a3760625b113547987b5a24b86ba638425b20181023670, (packedPaletteRows 16 0x9c0455011e601720208a03c480e1093048a8225c10aa048301296802308118114c02)) [(0x183b074aa569b7851365b229a384983a262b395a5640195023410, (packedPaletteRows 14 0x2b10038087a1045040a811140208a0344092108d04248123b40298104c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x14373078a95965248a628916956478876a52956042113023410, exclude, color 0x1468085b46a26ab73a5958173745687ba568452230112034610, exclude, color 0x798434a695065127b654734795538425b18498b120186023170, color 0x02399474838a371558610a697a0938a496327651127a4024310, color 0x48769357580728b656893485b243673167a425b120141023780, exclude, exclude, exclude, color 0x542a90b40461a5371659756a732569169a728ba230141637240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1780a396289a86793a0a86190a986b63297a856442113023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90aa1658474b0853a372656189a2b75895327498b820113932410, (packedPaletteRows 8 0x7c2035021640490843828341219a014c02)) [(0xa04918b548b40763937256b196728469b692b7385720113632410, (packedPaletteRows 12 0xae0056402b0815820ac045600a2481104878121b08158108c02)), (0x148705282b396976a357686b917a79543823645b5640112032410, (packedPaletteRows 12 0x9c1025082a8097240790104500a1215084a8224308218114c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x647523847580841a35746a86949a1875a9768b9110223053120, exclude, exclude, exclude, exclude, exclude, color 0x069942543a46a84785072237a5738a055a89656121836031420, color 0x7345578489b2189a26450ba21586376351b7896021134034720, color 0x027b6359398a528446b80456890b56a8169b265131492021340, color 0x7641658420578b29a6959823304587a83914595021136736420, color 0x8694457751b054378a69b8a4a3b186261837bb2130225063140, exclude, exclude, exclude, color 0x085722937ab9a4378b0a1398490a5378b25495614215b032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7249064276537a38bb32681875b8b45a73b568475610152032410, (packedPaletteRows 15 0x56082a840540249404c90264041140a8905c2422108d04868222308258112c02)) [(0x7643974370ba51a54ab352b286723a64785a2b675610165023410, (packedPaletteRows 18 0x2300535002a0224a00e404114098904c442621131048881542422084502488094b08098108c02))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x1472a56a84a8958467579312890376382765a56032115023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a5a5347681376b88075434948b60ab56827a07101232415630, color 0x0a819456739aa7467b0917b56507b332b758a56249112032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2304957b4351790865a5846ab846569378b7a869a910271614250, (packedPaletteRows 12 0x2d0016400b04178083a101d040e811312098842421060a17048)) [(0x7482940a1b60695b36835198a97642835796523458102713712b0, (packedPaletteRows 14 0x2b01135004a10550212809128009204480ae2413102384854120a048d012)), (0x2865074943714b596ab3765a78ba6b32685a283b5910241017240, (packedPaletteRows 9 0x58208a1045041a404114038885c21060a13024))] [reject 0, exclude, color 0x80a249577b558094a237ba65ab8428a47bb64b7130213413250, color 0x673402854365792936a4358579436b788a76b98110212014650, exclude, exclude, exclude, exclude, exclude, color 0x8b236843910765743996348659a44592582374b110257071260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1758b43726a7b986a596b87a5969a581591389402012b625170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a40745436359668537ba5498b26b78a567b128b920121027640, (packedPaletteRows 11 0x56800704152803920548082281310838281c120e0887042)) [(0x13459371897048ab7466a5b7a8526ba9578ba4235620123023410, (packedPaletteRows 13 0x38209a804cc012500114098904c44262113102684844211a0a0d012)), (0x75310368845254aa841174a36989853b24a3b798b920197027510, (packedPaletteRows 11 0x3e201684134045a011490022813084282834120a0855024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x657836594a25681b47374508978746a73419849021123023650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17403b649a27b9a864a56615948ba28ba274956320113023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3731b5468b04594a97832b19788b647529483b55620112023410, (packedPaletteRows 12 0x7d0056202b0815808ac011d020e808d280790104501a1211024)) [(0xa6281b8439b80594a9b052b1a5605684b74963b85623119023410, (packedPaletteRows 12 0xad0056202b080f8026a083d008e5005202788144121e084f012))] [reject 0, exclude, exclude, color 0x962a103b3847944787a9ba198246a974b69a256023117023410, exclude, color 0x9327104a683a474986aa173989b42a74a986256023116023410, color 0x674152a8453570b4a5b6898472814717236a489230126036150, exclude, exclude, color 0x0679a43946a5b645b5930238743b263672b9a51127115023640, color 0x38687534679210a2728544655968732975b86b5110392096310, color 0x139b384697708a4b532a7b19297b4a84a29b756028113023410, color 0x964b3a0b190827a18493749b274865849a6177a120331824630, exclude, exclude, color 0x935286b7b307498a069a283607458667985b156113229013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x934559247038a7a8b1586768719ba7541a7b14528120132032490, (packedPaletteRows 14 0x2710138206c041d020e8087402a901045016240b108b84234122e0895012)) [(0x6453a62470b85759b3876497b46178596895b172b120112032540, (packedPaletteRows 12 0x6c0125080e821530008a054482a2213108a88254408e0a07012)), (0x19370b438625728baa895b79a18853b94b5798425640112023410, (packedPaletteRows 12 0xbc01150812500d240390104502a120d050682434111a0855012))] [reject 0, color 0x6289ba3460874b69178569287aa1797a94623a7430123023480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x14972083a964a485a76357a957612a45683259766520113023410,
    color 0xa86742938579065651404187327a4450a878a3769113221063520,
    color 0x1582a09a734526896458736aa7215967a73684926540113023410,
    color 0x5893a7412914075267a4305635904378567a5849a812216063710,
    color 0x183a730485a642996a7759296174967a87829a636502113023410,
    color 0x15a49068546a327782a36258854167956623a4979720113034a10,
    color 0x1873902a64553a7a694654984164396876a278937520112032a10,
    color 0x351860744952a78946578a60a8235096a48742656512331021430,
    color 0x2964717a34680257a58a86571923647a258a39426503115023410,
    color 0x0275138a34896477a498309a968a9470848a96276512163023410,
    color 0x2683195a436047687a43789a785a4759675943a65610152023410,
    color 0x3578184664902a95893a782a674a2587479a53644610123023510,
    color 0x283a7198564494967725981a73634687598534266500112023410,
    color 0x0485715634792a4697a2a06587396a98501a23795613142023140,
    color 0x3a69913784a06754805478187a558097a67285434a22113023610,
    color 0x67281709403a4954a3a867519684825678a34592a920113532410,
    color 0x05987834796244a2627960a135884057972693586513156023410,
    color 0x0a6596743474813278a7526053987a40596285698911232015430,
    color 0x37a10598847924a1854436576947816577a853695620123023140,
    color 0x6a4003463457815a289207695a359870497682458911232716430,
    color 0x1975036468aa4289745179825a728756a4a789525630163023410,
    share 0x96473248a3608a7495a6812ab5685a4967185b436510223013420 (packedPaletteRows 5 0x13a009c405e10270113802),
    color 0x14565a4270934789638765a37189a857487349a26a20112032410,
    color 0x935624696837240897a081533a2894a598347356a517121076420,
    color 0x3847806aa56029424799a17653769748a79435a25613182023410,
    color 0xa608573193482a95447a60742652807463a468796015123923810,
    color 0x7a431769a5624249883095612a898346a394a5765602115023410,
    share 0x8a56a85149370b21676251643ba39768a25b896a4910232035810 (packedPaletteRows 0 0x0),
    color 0x3719454382548915789170a826776a59464829a35602163023410,
    color 0x620458437a849257a79152978363a7659894a6735610162023410,
    color 0x280135376854a92767685919a72629475a3974625640113023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2068] treecertify1216_2068 (by decide +kernel)

private def treecertify1216_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x843b510293740856b454739629674986270a91b87621123083150, (packedPaletteRows 20 0xbd0046021682094044a015ca02e4815202a8812c24260895012a6805304298114b0055405244292114890)) [(0x39b5a4689b840758a11073a669274230789753a8a125121023560, (packedPaletteRows 21 0x99003c401e0212a0134206a044d0096500912048882441122057090b8420c0499a008c10b60432c011500e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x95a4576b9a7b60b95043165b2a6429781674921323121034750, color 0x7985326343467547ab1978967414086365982b2015282013570, exclude, exclude, exclude, exclude, color 0x02358547a6973889a47805945636940a674319a121162024380, exclude, exclude, color 0x0582491575864976730ab96ba1a6b17914725b1832213065280, exclude, exclude, exclude, color 0x56863aa49085b968034563a1941408799548a49212215013260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x754b1a0393a408519b4381966a72648709b2584a8925123023510, (packedPaletteRows 19 0x3f001f400f8807c083e00aa6017280b92054502a240d108a8824c10a18216c02658032a019404c902)) [(0x64a913b54b37057569107a96a91230584752a6438927126023510, (packedPaletteRows 20 0x4e00362012840940839805ca026481320238845c242e1090d0086084300916006a8085014244212050890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x87b5741383594769b10598694a25732983654b602412b023710, color 0xb65a724387a45684a275349b180574531694898016213013620, exclude, exclude, color 0x02348763795370a89564a398949754a04596765121126024130, exclude, exclude, color 0x978346282390655640a57a93450a8967319488a121127073420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a83a0323564959742768405970867318a96379112254018a50, color 0x751943a59a4087ab83091b587b05675b3794ab8224123023410, exclude, color 0x9642834667b05729a02387b91805673817546ba514213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x83475018a938496a5927361795ab6478569247585602113023410 (packedPaletteRows 19 0x46022a84174043a013c901a404110498484c212e0897014b6805b02298054b0055405a80ad2116902) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x65a34234945765a76718b8b674b8097a732a498102251013250, exclude, color 0x2a346074239756b89798487b81a67b91b83466b104213013a20, exclude, exclude, color 0x034569a74387b3ab886459726a2806578726b65121134024130, exclude, color 0x326a795b6b3894478982554673095ab295a715a101162072360, color 0x36581b8798a4b5a742327ba9049ba774a238656102153023410, color 0x593689b734b725a8236a17680685b7278546946102143023510, color 0x9234a40167507ab596ab54960654871659a74a0321132725130, exclude, exclude, color 0xba3a4276493154b795629ba606857336179b46710122403a120, color 0x13573989a25764a9a87a821907b48574895a256402113023410, exclude, exclude, color 0xa64893b5347817b7a542676a08459772a98612b101232014830, color 0x834b26a039869357495749850654789586712b2101232518630, exclude, color 0x61b83085614848956793b9a2075468a9476519a202331517430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7953618274564802ba865aa179308465759ab623ba23112039410, (packedPaletteRows 14 0x1f080f8029a084d0112500d048080a4404958108a4095010250212110902)) [(0x06736b842459475a9113085927a78960521586378523141032640, (packedPaletteRows 22 0x2f20175006a105cc0264817140a8905c442e2117104b8813c21260a13042a6805b02298054b0065205280a12114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x12736a064454857b9b58685913ab69584729369023112032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa0983789762ba583a9260657435604786ab85b0131172526130, exclude, exclude, exclude, color 0x4b8a2395365037a48780b925a403b5a47469a65119221041320, exclude, color 0x06278a7136485094bb89a3697b3560a4982376b112234047210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083153499484927a9678b560275a6670589b67525612143023140, (packedPaletteRows 12 0x8a8045080a8111402b9011c441e1209048b8211b04295014a40)) [(0x76425b37a96408917503268a8a5479807653a9575612143023140, (packedPaletteRows 21 0x11808ba8035081a81134046a015cc02a500524029015c502e241711088845c412a1093014b6085b02155010a40)), (0x724b63a45879035a6b8930a26379b058467492a61512151027430, (packedPaletteRows 14 0x2f40114102a045ca026481720238903442220a1304448214404ad820ca80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x0329178a5748b58b9275360b696a0b797962b56341142023140,
    color 0x0637843a5929b8719208b3b54953079852b7356412158023410,
    color 0x027a495b654a8561230699ab76390a3846725563141b2023410,
    color 0xa7352495b40975b9698b0266a41639848b731462171a20827a0,
    color 0x1ba5074489207a9563b797868953b0674395856234112023410,
    reject 0,
    reject 0,
    color 0x47580046693675b6a2789105943a7b848b42392131252183650,
    color 0x86376580375a874ba240963b725647a5423b890012113a26510,
    color 0x804509a26295867944721307380a79a137846192361a1673820,
    color 0x324b58734a7986ab47a956827603ab9832a7656012119023410,
    color 0xb738442aa627b56ab084953564570695b28a1a6112873031240,
    color 0x5638ba8265380b4b64a09b240574689a4652370212113935610,
    color 0x839128b657a0452b7072396769970b253598b56414183023410,
    color 0x0238249654497a79818a7309857829a7536825631415a023410,
    color 0x3478237b56a09469898329b7726a8528a49b756014113023410,
    color 0x07239575469854b216a80687830b67a748b2346135142023510,
    color 0x1372684a98494b7b0697892b89a46378436a265032117023410,
    color 0x08521466484975b6998a730a767309867982556331145023140,
    color 0x98a6428ab9057393560845b70564876845739b4212113036210,
    color 0x8340027593b86b457a640b7a4056797a53928ab212118935210,
    color 0x0274549885b0b6a13865aa3264b37078ba46256312175023410,
    color 0x6720856347a5109674809577930836423846a59121235418670,
    color 0x29870496537046a8513689595878b0482539756314126023410,
    color 0xa34080b34606a31a4786152b6ba740b1426795b272131728430,
    color 0x6554829a92478094304627890764582a96537b3312113076510,
    color 0x7b6920598785049409b63b420874655674892a4312113237810,
    color 0x0b28b43752949876790581678756027a548b3a5394113023410,
    color 0x5067860941a643b4a35b7807a848b7917845a08123225351620,
    color 0x73899544572460ab78635b986438973b6287956012115023410,
    color 0xb524349a786589793805762a73894a487369256012115023410,
    color 0x482585760641b196a924ba377b053853a86919b142231038540,
    color 0x8204947628baab710a637769638509957436256314182023410,
    color 0x1796b68a204889a0b837a7aba70b693ab847256412163023410],
    shareMany (0x347651698940427a8b73a921b8ab9476898273b65602113023410, (packedPaletteRows 13 0x78804a1025009a5015120b84204112e028ec08a6012aa015480aa02)) [(0x7423803985b20469ba693a19a8ba6b980b38a4925614152023410, (packedPaletteRows 12 0x7e003e801f100f8407c043e009a1215084680953022d5014a02)), (0x7932804765440a58b6a637195a8b79a6532a589b5614193023410, (packedPaletteRows 14 0x1f100f8087c0145081a500524008821c40ae109704448211300a15014a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x2306449776a5809ab87967b208647ab869a41a9131223183420, color 0x32417a354ab948b5498758928b09a598a2b53560121a3023410, exclude, exclude, exclude, exclude, color 0x327816549a04ba6a495325b7a47b987832b5a56102173023410, exclude, color 0x35614394a782ab49285b9a5679a640274869365012163023410, color 0x372aa49493046b2656ba2953678936a7b579356101142023140, exclude, exclude, color 0x73944a86057997862382187a8a59474358a2956102153023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17338485a572489a07293869b1595387ab24a7655604112023410, (packedPaletteRows 16 0xac405e009e840d408390134422e205308498225c1082029701236041b00ad5010a02)) [(0x13278b456594298a0758398971b29785aa3b49725604113023410, (packedPaletteRows 18 0x2b0047500aa015cc01a5015202b8905c442e208d090684244122a084101426045b00a95010a02)), (0x23a19a6b8b5466b50587327859b97365bb32817656011a2023140, (packedPaletteRows 17 0xf8083a044d01124815108a8825440a2108905048244c11020288c1046045300915006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3097a9019a7885446506a43507546856a41974522133267a130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3674153989aa0642a6942068b847909872a78a535621173023140, (packedPaletteRows 15 0x1e202b08178086a0435011a804330049405c4206205504878214c0495a016c10)) [(0x46ba193787b20847a5085b6a3a467920a67b7a595621145023140, (packedPaletteRows 15 0x26200f010d4209a023500866003102884214140a0913044b8211b40158216c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3085401a46ab18872a563b6a942675086359b75121243b36240, exclude, color 0x38514aba8729479b87025484739b9ba3b7359560211a8023140, exclude, color 0x58423594967048617763b189a6936815a723936012287015240, color 0x357896468775608903842a42590479862b34746112153023150, color 0x483174a39557a2590ab7828594798a25b719356021143023140, color 0x739158764506a2b035a972ab988607929735856421163023140, exclude, exclude, exclude, exclude, exclude, color 0x38415399b56084b57407987b620986b576a5356221163023140, exclude, color 0x16639407324794574985689b4552168327690a5087120320143, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24787031956b8685039b4739546ab6358186b9255641127023140, (packedPaletteRows 17 0x5c002c0425082a8091280789054411e205308408285c122a0881014a680530429810ec02)) [(0x0756189b47825ba739805a813aba43b07932748b5642115023410, (packedPaletteRows 11 0x5d081e810d300694034808e12150842828141226084ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037984aa43592ab41b790b587805b289273a565123184024310, color 0x0a5283a4789078b9b3261958b495a083294ba56142153023410, exclude, color 0xa9871355746ba30276486a47206859435896ab9024113623510, exclude, exclude, exclude, color 0x43a8b92357079b62085465763b7506819845768112234014930, exclude, exclude, color 0xb38a98b7a5309a6019516b27075468586a79367221173038a20, exclude, color 0xa5925697788941340a928a91076548b61a7354b301223815720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x130606a848905a592874567a6129876a0542a379b732114924310, (packedPaletteRows 11 0x2e008e840740459014c21220911042b6805b042d8108c02)) [(0x0295a43649780ba81867526a5943756a076821398132141026340, (packedPaletteRows 13 0x174202a0454c016480b202b89054442a205304446805b04158116c02)), (0x6b51074a4305857984365979a362856709b68127a831124024130, (packedPaletteRows 10 0x2ea017420ba085d020a80934029901442409810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x76551037a264b8682a946987879405294158794331142025130, exclude, exclude, exclude, color 0x354b68146075ab27904588537b763217a8b2628021134634150, color 0x532b865860937942750a464508947694762b149131182072350, exclude, exclude, color 0x123b84742998a30a5b789b15759a82a79234856054113023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2891369b0ba84b530a987b197585049b7348b255642113023410, (packedPaletteRows 11 0x56202b010f8022a0815021e804d28079011c241a1090c08)) [(0x073234a5649789b7186a70b7562620b5982a456b5614158023410, (packedPaletteRows 16 0xac405e0226840f4047a0154a026240711038841c410e2055084b8241b040d8106c02))] [exclude, exclude, exclude, reject 0, reject 0, color 0x261a938760867520a743553974340978987a248156212013650, color 0x235a1889776547a90476a68b3469ab73a168556041185023140, exclude, color 0x12564b7a4278a67785339a158305bab8456a256034112023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a31849658b96904ba66825a36a89287591235604115b023140, exclude, color 0x7321969b05ab78170329ba8705b76a2847a9b56434192023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a86940279a9870263897816360859283974a56434112023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b733a406490985486103986a79b480237a568379b15221a71540, (packedPaletteRows 12 0x6c4016022e8417410ba022c808e240311038840c241a1095048)) [(0x09b815746352760a5b864ab3748354398a03a8955921172028170, (packedPaletteRows 11 0x5e802684134109a040cc02e4807202188124210a0a09044)), (0x2658a786934709419b89b071b6325079683475363b14221016420, (packedPaletteRows 14 0x174015900aa8054c0165015140a89054442a2115104a88144241e0911012))] [reject 0, reject 0, color 0xa706421b8417806453067952b8a4508764498b8131223563120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085745319387840b983647596a52b64301453928a921129026170, (packedPaletteRows 4 0x8a02244812210f048)) [(0x05b7186a79823606433674ab859487ba0ab319789421123028160, (packedPaletteRows 10 0x2b004b4205a082d01168057300384824210a0885042)), (0x053b8461ba99760645467a8bab42894a018347257521125028160, (packedPaletteRows 10 0xf401384039801ca00e4811108b8424c14260913042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x089534aa1449b676b3b15606922b05a92965a561a4321021430, color 0x85345692a663b2a4319745041787937631a4897021125085620, exclude, color 0x85135643486b27a4867b97b548370229371489a021156023150, exclude, color 0x123989647824a657083658196b7589937546b56054112023410, color 0x089a37445768b925b37208496a765a092a87556141168023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b76193a7840ab945ab73579294b601459a2669321123025170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1875039449a20866ab9a5b3851aa35b90b7498535624112023410, (packedPaletteRows 9 0x178026a1045012e804f30079403c902e4045042)) [(0x0821187b34749506a9ba5797b62754ba0a5943825632183023410, (packedPaletteRows 10 0x2b004d4208a0445012a404312018880c422e0a17012)), (0x0761384a9474950ab72156176b28a5670b5246875632183023410, (packedPaletteRows 10 0x2f005140499405c808e2053090884224112e0857012))] [reject 0, reject 0, exclude, exclude, color 0x270734a16945809864816a42569870a8165478b131223973520, exclude, exclude, exclude, exclude, color 0x341746a6597059975837a295749b65a83612956021143023140, exclude, exclude, exclude, color 0x51b43907b57a926649136489075468a95174242201332615730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1720963408a6ab78ab29b8173287b02a68b4956474116023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a2809b76407565a7398a2398168674909a746855642115023410, (packedPaletteRows 8 0xbc401d022a809728029011c422e1211084)) [(0x09b281437295068aa82357753b4357ba017a358b5641148023140, (packedPaletteRows 13 0x17a00ac08350826820f4089a024d00ae480d120a84814120a0885042)), (0x1826753476580b9890265aa9b1705a69458a49234a32113023810, (packedPaletteRows 8 0x8a023c481e220f10478814c241a090d042))] [reject 0, reject 0, exclude, exclude, exclude, color 0x9458368695406b70941732860654781752986a4212331021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x264655794aa873594a078a2605847693416878a101223739120, exclude, exclude, exclude, color 0x8674390965976203b74a52787b0629325b97656141153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x4519802637a5075a7827a93663974341680936a48615212043570,
    color 0x234a5109449887695a7a836467a5278a983217a55601123023140,
    color 0x9875a32a8436075a54043196869640a8775916481621123073a20,
    color 0x1a39a307848542668a795629518749a53856347a5602116023410,
    color 0x07518624546897056a4a285636a7539a0a3821479721134032150,
    color 0x05923458746a6513167a20784938605796178a939a12241038540,
    color 0x026387a443782a0538945387a9763745690a89626511162024130,
    color 0x3879245745a2a68a4970369469a37239a1863a525601185023140,
    color 0x02957683a59680987a41507246570514a321a4799a13362421360,
    color 0x0833184a9652a4057992a5a763979536042a96836514162023410,
    color 0x3a52a875547798089023a5876940948a76139a284612163023150,
    color 0x259187458a36498a40a36774382326785a376158650112a023140,
    color 0x07231a4848664902973985a795a688639a07392656a1142023140,
    color 0x7329134a65809a758a607591a87087a6928576a35644113023410,
    color 0x6838109a40294a283a62579547647568057a16397921143035120,
    color 0x2a781636580a7589032a891a956950a2779423566544113023410,
    color 0x2a90630434649a5a977862518579354a780658790711232816430,
    color 0x4a2317695640275a58807439798a4076298213a56531165023140,
    color 0x9307186982540a239aa40563a4957046865a17897621123835120,
    color 0x039a3184487795a84976a0167525a0648a4927836522113023410,
    color 0x0892136887aa4725693750467a97a0658354196a5a21143043120,
    color 0x69a73452885079861450a2384910754687a15846402133261a730,
    color 0x34985a26267802348107945aa3674670458a49767512131086230,
    share 0x836a07a139490244952b635a796746a50a425b795612173023410 (packedPaletteRows 0 0x0),
    color 0x6548917a8a72460a8425971793873849639426585602115023410,
    color 0x69841a393872875427a059a12654879a693465785602113023410,
    color 0x863420765457851a0791437945a9a4608623891aa813221039670,
    color 0x988451a36427674839a4506a37926398717239565601125023140,
    color 0x276148754907a8a9a2509819376083a57489a5235634112023410,
    color 0x9213843762085a26083947657a4760592895176a5641153023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2084] treecertify1216_2084 (by decide +kernel)

private def treecertify1216_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1286780539b35ba43746b9705961804675879845b532112026310, (packedPaletteRows 17 0x158202a1015041e804d28069014448121209050a8125340218414c10a60452c0292214908)) [(0x012a5384b94b87748a49b28067a54870ab52379a5631512012340, (packedPaletteRows 14 0x2b40034081a021cc0265007140389034421a0912c10a6045ac0292410908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x13564b0832572a2795a269889b144a877985b98036112075310, exclude, exclude, exclude, color 0x02395b544ba70349787a3697ab9357a4b046561192112025430, color 0x8566a08379076b7a9a9728535174b850298a39b131212053670, exclude, color 0xa956b029ba075581a789623a847b3860378b2861213310725a0, exclude, exclude, exclude, color 0x7298548346683511b605aa5b9890ab68347b960012324124350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25548746384897563925a178657492689a017a1006113230452, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa547530744608996121856b3965672b5480269878921331017430, (packedPaletteRows 15 0x57002b4015900ac1056022b008b420ba042d009e5005202b8244c09118416904)) [(0x3547960724604a28191856a52378a9452709a587b721331015430, (packedPaletteRows 18 0x1b200d500794034481a210d10468814421220893012b680230819810cc04b5805a482d2116904)), (0x064b89a52462a087141865a9278367854a0594377321331016420, (packedPaletteRows 18 0x2f400d4086a014cc02e501724059014c5026241311098822b402d8416c08b6025a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x29a4910857873836756a7429367a54985139a65018221041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1376594878b0932357b42a5849b168935b7a83595602112024310, (packedPaletteRows 13 0x17810aa0134c01a500d20298905c44020a11024b80953081d8114a80)) [(0x7138529464936aba7302478949a58a8b79592a865601512012340, (packedPaletteRows 16 0x7d003e202f040f808ba100d02068087240b8903421020a09048382254052d8216c08)), (0x69a452195860767b4a328795b738415a89086354a931212043670, (packedPaletteRows 17 0x9a006c103d08268113402890104500a241710828811c24061097048461053041d8110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82669184745085519ab7398697435429760a53714b32121063580, (packedPaletteRows 17 0x11820ba0815022a804f280690104502e221709038425c14260917014a8095304298094a80)) [(0xb5365a933a7085946740729681419a04753249ba7261212013560, (packedPaletteRows 17 0x17c00bd005e202f0417810bc024502168055300694054502a240911086103b0421808aa80)), (0x05738637735a649465851b6042b2640187318b94b912929021750, (packedPaletteRows 14 0x1681072401901545022220d102884854142a0915044a6105304298090a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6188395b47068ab76976a357a4ab67805397b49321221013820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6b4614383a0769827234871ab43478956ab89a75702112023610, (packedPaletteRows 12 0x9c104d081a805128049014c4802089701256102b022d808aa80)) [(0x4366b973b8a076874aa97879184138495602a4b35a21212013670, (packedPaletteRows 15 0x26200e81133006940348082281312098815c242e1095050a80a2b0815810aa80)), (0x745ba298a94063831b186592a486835b9a43b5a75601221014320, (packedPaletteRows 17 0x9c007d003e201f040f8087c023501128057240390134412a120104468122b08158108a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0xa4937816619ab23a9b7a25640453798672ba99b106312024310, exclude, exclude, exclude, exclude, exclude, color 0x6753a97a7908624854357914104385699654858821212013670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7894557aa83078b61439766a234234695803a9459612121023870, (packedPaletteRows 15 0x3e0216a0174208a0124a002280b108a84854212e0483012b6084b022d808aa80)) [(0x354a5436683085968970a6761b4108a57b3ba7822721212013560, (packedPaletteRows 16 0xad001e0216840b402498054902e404911078842441122053024b8092304118096a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x368597ba854764596a0752a79442897319b48a7012126023150, color 0x524a993b73147463810abb780782ba54895a7ba112523043510, color 0x3765a289b72679a5934ab364492065ba1534b64012171053270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x046953a9b8a484536705b1896774306886b7a75212125023410, color 0x97a354945b087b5386095ab410a83674734a224821212013750, color 0x346796aa890874a903686134103875947935225521212013760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6985205940b3a417174658856a73274698073689b931221016350, (packedPaletteRows 13 0x158209a104d0216480f202288414408e0496d00b61053042d8114c04)) [(0x034672654a802954958a64ba185169357805a7b28731212016340, (packedPaletteRows 19 0x5e021ea007420ba041d00aa480d20278903c441e211309098285c122a0893012b6104304118116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x85672983085a516107496923a4a907433a67847641221013520, exclude, exclude, color 0x7302684a49584a212597a596a75486736953898031261713420, exclude, exclude, exclude, color 0x1a54945867b619476b06ab7420386795587a1b7332121025340, exclude, exclude, color 0x59423436786792705686914518a6503476489b0031217514320, exclude, color 0x057a235498b5897294057b489a7460383b48a8b131212014350, exclude, color 0x59820a740a4b84945673758b936b5820a253876121331015240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a551884b0869b25204957b13a44a609583396487932112023610, (packedPaletteRows 13 0xd8806c1055082a8217408aa012c80ae211704848123b0815810ec04)) [(0x875a1337b08759649480566325420498573b95814b62121023760, (packedPaletteRows 15 0x460823010f402394054902a4043120b8814c24260a17012a6105304298114c04)), (0xb97618a5b087562920649581354795086b33a9684832112023710, (packedPaletteRows 11 0x5f002b1017810bc044d021a501509078423c09118408c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x2864526875495b674509b19478718536376b8ab031312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13674a9b0865728058785914687035abb85739b232112053610, exclude, color 0x23788946a15676014a57a52649a65837a475856031221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8774ab08752a82489369b1a413649570b932aa9301212413780, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a528a3b24970647949267b1794a7b96a08697a5613812012340, (packedPaletteRows 10 0x2b40178803a1025042a501120228812414060911012)) [(0x0645387aa23174948629a045b745a7980a6859275613912012340, (packedPaletteRows 14 0x2b10178083a8015041a810d40289011c482e210710478420c121e0491012)), (0x19640718b873b6258350246949ba17540b88459ba632512024310, (packedPaletteRows 7 0xe2026840724069013c111e048f014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2759468758065876a04276a19410685995436a8331212013570, exclude, exclude, exclude, color 0x5684986ab507592470738381b41076547534646231212013580, exclude, color 0x17847193873b52320a45ba94b545b8a995ba756032912024310, exclude, exclude, exclude, color 0x54987b670867b5920843587b54108769a6b279a331212013650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083a29a4728170983bb428954565793b8a06597aab13412012340, (packedPaletteRows 12 0x5c025d041a8047280690114409e120b084b8280c1116048d012)) [(0x0b587513846940438a365917645a74658b026b841921321026830, (packedPaletteRows 14 0x2b008f500ba0855011e601324059013c481e210f102a8424c12260895014)), (0x826534baa2b1809687094287456b0789456764955a13512062310, (packedPaletteRows 14 0x2f00875009a1015008e600f20218a01c480e2095090a8425c112e0497014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0828657549630724876899b815723490a9b454933121601b280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a4075838b19b6573847049b2770394a8bb47a95613221014320, (packedPaletteRows 7 0x56801a8407280689044141a0491012)) [(0x6b3a7034a29259579a06589862a89a56037156844513721016320, (packedPaletteRows 12 0xba805d082e8111404ba013cc00e500f10878815424221091024)), (0x38a429467a8075651b10389237450739684b59874861221013520, (packedPaletteRows 10 0xf400f8808a045d00aa6015240a9012c21260917012))] [reject 0, reject 0, reject 0, color 0xb47a60729646554a93ab717634314a2623b85a5091215013270, exclude, exclude, exclude, exclude, exclude, color 0x259481a43806575a610688b324085794a97436a371221073520, exclude, color 0x01a4572789270839bb869b85478359603586756921351014320, exclude, color 0x6949a4887a718a90648a287923609a47736255b314221016380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0468256474997aa716938032b86b780639a87b945931221014720, (packedPaletteRows 11 0x5e010682094084a023480ae209708498245c112e0497014)) [(0x28b507689843691a7415604952a6043a5b9ab3485631221014320, (packedPaletteRows 14 0x2f400f4108a0445012a805730099405c902a404f090782834091e028f012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6589073784069a831859795243274658906544b132121025630, exclude, color 0x746020435a038978a7594456561387a0a689228131212965340, color 0x217495a679358a7894a9a4674083a6978a34556031221014320, color 0x938b4806a2a93109746b34a8472690587b49a08212731a14230, color 0x21857ba389395b0497a4952b74a359b8a7b4556031221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b47889507b7a28b03a15726a01468b748a3656621413013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25b51379608787196390a598324307a56b84895bab61221083720, (packedPaletteRows 12 0x5a102d0212805730079405c9012404311048811c21260909012)) [(0x086573a471952398482096b769839748065954675612312024310, (packedPaletteRows 12 0xac405e021282174088a0134a01e280f120b88454242a1083048)), (0xa497361357b0852b209475b95710435a976674985612612024310, (packedPaletteRows 12 0xad0046082b02158088a1025020e601328038a01c480e2051024))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x798435a8698138a5a642947640695a786534956021321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x1746840133547623699a2875895a17856a4a35765602912024310,
    color 0x78a432076a2859695305249746531985076917a85816412012340,
    color 0x217649025789a6a357548a496a83a8457968a7395601321014320,
    color 0x39a5829734a075671a108496a2364540893459878671221013520,
    color 0x26845a371965701659046887a24041576a9739859a31223043120,
    color 0xa9654052738037692341389638a64257968404658712171045230,
    color 0x536472596350869a87249075781a404976887643a911212083650,
    color 0x608395769754732a388269104565340a817a98257011242145360,
    color 0x2789a042a3708559a8564786914471a8620634781431213063250,
    color 0x8266504393a0764549375a319287a892560a79585712124083610,
    color 0x958834a66a47256942378676184104375893792aa701212013560,
    color 0x079617822875809a64a1364763a548453a6204a94532151093270,
    color 0x9843627a3785a6191094677a534453096282a9835801251613270,
    color 0x9456678a8580a4720234677319410a346592645a8a31212013570,
    color 0x9565437a3085a8474270868319410984753387292761212013560,
    color 0x35a452791a5680768407982598a14401387963a48921312062350,
    color 0x986524577695804769024836a3764038759394a78a11212013560,
    color 0x45708a0357a08596a7a9823686413649750275946231212413580,
    color 0x04a592a3876570267897487816413849650698524a31212013570,
    color 0x0a96298465358075734196826a44853a76039a68a411221073520,
    color 0xa5640948a085728689623797184137496505937a2631212013580,
    color 0x95462983a370855716107496723a46057a3345786a81221013520,
    share 0x25b4093558376b8396968a70b7460a8934b367454712112025310 (packedPaletteRows 0 0x0),
    color 0x1496203447508578566197628a48579364059378a931221083520,
    color 0x265a43598737807a0941a535984a03746989a4636412121023750,
    color 0x8558301a6049942626954743786796458106a178a712332025130,
    color 0x8756a76590857196183047a9284204386593541a9a42121023570,
    color 0x87103968a08591a4469a373928473429650a57612a52121073580,
    color 0x8728396357609516109475a287909a54836374a85641221014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2114] treecertify1216_2114 (by decide +kernel)

private def treecertify1216_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb2a368015491a954930467a154b97a5b8793b2456523812072310, (packedPaletteRows 15 0x5f0023200f80289801ca01e405112088844440921081050080a530829804ca02)) [(0xa93b62b1563593874a056742b7a360b5815a79647914221041320, (packedPaletteRows 21 0x15a008c1045082682134089a025c902e405112008282c120e0490d00361043020d8050b0085015a48212110902)), (0x7b55810239446a34a606586184b249b87a6928548b2311a072310, (packedPaletteRows 16 0x7e003e801f040f8087c015d400e8417410ba012ca0020a01014a8092b08158112c02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a68b84a5773987530346829467517a465429a756101a2024130, (packedPaletteRows 18 0xb0413808ba801d022e600d28069203480ae281712008885c422e208302496104b0429810aa80)) [(0x4386aba99357238596025879a9746145a262678a5610138024130, (packedPaletteRows 20 0x4d0026201302175003a041500ae600d28078a05c48022217108b8824c212a0903024b61013041d8116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x43a6705495a53829a9674a376b14975a729a556210132024130, exclude, color 0x03a674725973992469650235a8890673a8567561142a1031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0198b384b79920a23778264b4782498b064b3a795613616024310, (packedPaletteRows 11 0x56082a8411202982454091e028ac2056082b0095500aa02)) [(0x29a54b377b6385a7260564a24561ba497864397b6910112024350, (packedPaletteRows 16 0x2c014d04268111402b9802ca02e281712008884440a2024ec2086085300ad5006a02)), (0x283a7095659937ba231b7a454563b475874a8b295610162024310, (packedPaletteRows 13 0x11c002c084540228409408a940549002220708498241b00a55008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7128907365b54536868974569461753496571ab210342021380, exclude, color 0x9754808639534b193605784a3b94586735194a4120227178320, exclude, color 0x0629a5443725aa9781736508b9a859754396a56314126023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2654a896537a383950a764245647651926758973101120243a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a273744360ab68b9a3527b618b267a8924ba765604113023410, (packedPaletteRows 15 0x4e00a2a01140299011c40aa121708498215c0526024ac2056042b00a5500aa02)) [(0x97517348436096a8b12978b129568752b8b345765604153023410, (packedPaletteRows 16 0x9c404e0827004f4207a0435012a241710828285c121a048501226045300a95004a02)), (0x9357b189435a256a942a6bb16a9026785824a3695604113023410, (packedPaletteRows 17 0xfa009c4046008e8217408798024a01e480f202b8844410a2024ac2056042b00a15016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4827149b536b829a7067aa7b643a693876a2b56130142023140, exclude, exclude, color 0x62384a93a6551977084485671687a9a98146390052123723150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x205ab3705968744614357bb84957284506394b289716123823610, (packedPaletteRows 14 0x38015a002c045d022a600b280a92054809a204f024a6085302158052a80)) [(0x5321398b89726a760b46a84697bb736a2a8b24936410198023150, (packedPaletteRows 16 0x5e002e8017100b8105c0456008e81154021901044426209708428245c09098106a80)), (0x027a89436378b045196b57b23863978607b846235614125023410, (packedPaletteRows 14 0x2b40174082a024cc01a5015240a9014c50262113102882853041d8114c02))] [color 0x385a6474799587604a352289a7175629b39a756210183023140, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8659b08446315746794a31b849a58b593867ab7110237036510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72b913a56ab4a6b49809845b3247983b91aa69235610126023140, (packedPaletteRows 12 0x7e003e201f040f8102a02249002220d09088422b0821820ac08)) [(0x4926a37bb5927419580845763ab987a16b3836595610125023140, (packedPaletteRows 17 0x98804c102602268091402a98054502a2401110a8815c240a090504278123b40218204c08)), (0x439703b9a742a56174ba465992a7b821ba315a6756b0126023140, (packedPaletteRows 16 0x4c0435080e81114043a013c9002221110488421410a2049101486804308218210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4397075a6a564a2815698834671a87539235a56210142023140, exclude, exclude, exclude, exclude, color 0x32748658a9987a28309147a45663917879a3256110462021340, exclude, exclude, exclude, exclude, color 0x47308495562162ba75649896743816726957892210135038140, exclude, exclude, exclude, exclude, color 0x973109b8360a46a4786a7a163843a9807a86956242117023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82350146b475a489379a586978a9a245b1a547327520113032480, (packedPaletteRows 10 0x1b010540808884c211a0916d00361033042d810cc02)) [(0x7ba985464672189b012a582b59a387654567a139a920131034720, (packedPaletteRows 17 0xf820ba081d012e805130099202c80822211108888134141a090b042468053080d810cc02)), (0x3a48b129467a76350764581ab83587623287a6b99b20114034210, (packedPaletteRows 14 0xf0055420aa082d012e600d240b89004442e208d04828214b08158108c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x84b7218594aa4136907b2a76376584673b9155a13022104b320, exclude, exclude, exclude, exclude, exclude, color 0x3295486b768a38a407945178762895a75492396120313054210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b546707126799280436148b4179b61764285a933a2120b4730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025b3643789ba748129067697a578952a98b67a35614153023410, (packedPaletteRows 10 0x2b0407500aa1015020a8049280892044141a090ac02)) [(0x3299b76844781a4902647aa436978a96387a63295610182023140, (packedPaletteRows 14 0xf10175002a105c502e2401110b8845c412e204302456102b0415810ac02)), (0x0b537843792b294a172058623978a3679a8746535614165023410, (packedPaletteRows 15 0x5f002b0057420ba0835022e809740299205480a2108d048982114092a024ac20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x64350946376791aa85992a4187256427648a3a5110223034710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6897b4a2436ab6256902475878b311957ba3a87b5910214014620, (packedPaletteRows 11 0x5e4022840f4088a024ca0264807202088854120e0847012)) [(0x597264a5436ba9875b064758a8b31182739298633910214014250, (packedPaletteRows 12 0x5c04354026841340879203c809a2401110688434412e0a17042)), (0x18430a786b5973b23627a48678b1a36578ba6b255640112024310, (packedPaletteRows 10 0xa820928099205480a6280111038424c14260913042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x794b52688aa34314a57062a5b161345886174b6130227078320, color 0x39845a65a72977684017398495836498a5564a8120121025630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5727643689a189bb40851a984b2b9756645799a010271514280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b8523a952a170a74b0b8475456678b3a3a947827814312012350, (packedPaletteRows 13 0x138809c1006040aa00d404ba0144a00e404d10468420c109a0481014)) [(0x6ba592832a9170584a80746545606783937946827914312012350, (packedPaletteRows 14 0x1b400d8203c015d40168417410ba025d00aa481520298a04c48262103042))] [reject 0, reject 0, reject 0, reject 0, color 0x653701744b8658329749a6269487652965378b5180312024310, color 0x28b770a445a9519588937921379ba1a143b7556034225013420, exclude, color 0x89362b459864147a95607b895ba4687259634a4110227075310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236309859a4174759ab685a762885764948a93675610221013420, (packedPaletteRows 13 0x98027a101d020e808940208885c242e0a15048182144092e0297012)) [(0x728408a79266b91563b475a985234b57643b96185610321014320, (packedPaletteRows 9 0xf8087c01154022501124008884c2426108d048))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x04274536918a0359aa95773a89986a20a685456121364024130, color 0x687b475a8334953b80657b76a53ba8215638445120112026370, color 0x8a53764658479927b084b456395147264135979110362021380, exclude, color 0x35a14b87868755609362976494752b67ab32846120143023510, color 0x96a838771642a490658471563948578579a245b120312027310, color 0xb36028583447378946a752a791967b1894683a7110223016420, exclude, exclude, color 0x17458975694b8a980a5a9617247659439a68756320118023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2074b9734a51649838609565328895ba45649a71ab10221813720, (packedPaletteRows 15 0x3e800f02175005a015cc01e5017140b8905c441a2117102384844210e0287012)) [(0x926704b372a85a38b5a641a84274358a71a547385610621014320, (packedPaletteRows 13 0x13a009c804e202702138089c0144901a4041110b8485c142e0297012)), (0xa86b197a9877933b0564a2b14584986ab27a86595620112024310, (packedPaletteRows 9 0x158088a085d021a480111048423c141e0907024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x726509398a37b385826479145a847659b984735a56b0112024310, (packedPaletteRows 11 0x3e080701054202a0134a01a480d20208880c420e1091014)) [(0x18480a6379b3b2a82a47567461a35647ba73642856b0112024310, (packedPaletteRows 10 0xa820f4088a024c9026280111098283c12260847024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa06b24438a3387958069645b436a575368714b9110221584320, color 0x027634915903816937856a75928956702657465141324024130, color 0x134286a5867a32604758978a158456956a42356290113034210, exclude, exclude, color 0x3791668524545098b36a64385389644a639b585120127043120, exclude, exclude, exclude, exclude, color 0x1236798b9a97802968a746b13b7a64984a32b564a0312024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8359a0617518492398a7426846568a74542753a97910212045310,
    color 0x9124304797a8a1658376a981a56a4867538976545620312024310,
    color 0x0234982a776a3556849450a71a96879a878153926531412012340,
    color 0x3597102184645a856763489a46168954a28a4539a710223039510,
    color 0x027983844915677a1582a970364a9a50894497a56511332024130,
    color 0x427793589a41246582304789a1965179682a69755608613013240,
    color 0x823a7276469734598a054978456395a4691653a26a10112082370,
    color 0x1a649738345825284a32767a519984675527a6486500113023410,
    color 0x9623734a7a68524506795428976a3596851896a34510124083120,
    color 0x23a937867147a963042a864815984935756784296510512024310,
    color 0x42a60145a84372879a537894928767592165368a6910123035140,
    color 0x21940186867a78a3a725499a741439a58534a7266530512024310,
    color 0x6925041681784a83374a95a17948a247673645a85920313076210,
    color 0x37289465a45827a60a3742a485989a31691673a85610192023140,
    color 0x0685a2843467306a3929765858476453780375949711212014360,
    share 0x7245105393a8965b6a094267a1b859b7a26ab4356a34112072310 (packedPaletteRows 4 0x7d005e081f010f802),
    color 0x30052a7452a480a64987a64545698365068531727911312682340,
    color 0x17a903a86848599a3546977541a394a75425673a5620112024310,
    color 0xa67402a93865a65491587483459297a63697831a4710221013650,
    color 0x869a45a132733978024976578a17a645843267956510512024310,
    color 0x3a839260a894156517049873265a9781396463755910224748120,
    color 0x2aa3026886447364377849a55465817a63576a829710112052340,
    color 0x95781a344358676745a862a1295260785328a6975604113023410,
    color 0x3a85036aa63675545971482748942976a92867a37810121023650,
    color 0x630826745865a948375049421a758967194a71387a10223931620,
    color 0x78944869a273876a0a298645178a3649532a65945610512024310,
    color 0x3a079a6544769475a3489229548861a2772893a55610163023140,
    share 0x4709a5659867a8632a4689749b1378a95938a4275610312024310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2116] treecertify1216_2116 (by decide +kernel)

private def treecertify1216_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x257340836b8a5965929087524658140a61627a347931412018350, (packedPaletteRows 15 0x5ca02a4813090a8284c05260256d00761053042d8056b00b5015a482d2210902)) [(0x61b573078a996ab95602894546579b08a85a42372831212017360, (packedPaletteRows 16 0x6c081d401281034041a011cc01650071204884441091a008c20b6085300914048920)), (0x8195a07497b973623ba68250465b586a73576a892b31212065310, (packedPaletteRows 16 0x8d000640230403500aa085d010e4041104a848541426089701446804b0811404e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x783241574618492a6389256a0867a9519653756005203137421, exclude, exclude, color 0x1604962aa592878a94387b7184703527935a65a023116834210, exclude, color 0x013a97488b4529a2b507846597b034b4832a97a35121209b310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x083623a749951547a56b0a7953076967918a3b911262b053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x213a8b07169738379a829046509437a8b95874ba5641552024310, (packedPaletteRows 17 0x15a00bc8016080b00575001a100d042e600d280b8905c421a108f05098215b080d8054920)) [(0x17429502b46a74b5a10679659379650489634ab18a23131036420, (packedPaletteRows 20 0xbc103d081e810f4025980149016280b110588154142a0897024868043082d8090c0285804280a12410902))] [exclude, color 0x1277683145b4539b4056859ba86957946873b65032123027410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2b03a716a4408953b58978543485761965a346b016221951320, exclude, exclude, exclude, exclude, color 0x085631656447958479745a987420981b73a68b9132123023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025a8b9263479434b81645208a647608a59976ba5912171076b20, (packedPaletteRows 10 0x2b40054208a0454c02a5007120b8821c092d8406a80)) [(0x087289baa437606392462358b4515367a805a4393912119085720, (packedPaletteRows 17 0x158806a10450216804528079202c809e2809110a84824141e084901476103304158096a80)), (0x0a52854b9474a063278632b73b8176a8b5078654b912114068520, (packedPaletteRows 11 0x57002a8415410aa043d0096600528038844c2426108ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06576a49424a9a3257590a3b378250463465229112719036470, exclude, exclude, exclude, color 0x0768a543a5b834536b078436b58310a27523a19212617087560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8196b0785679ab72b9b02597456a8b0563765a282a31312016390, (packedPaletteRows 17 0xb8808c10250206808340299201c80922115084781254052e0248c2046082300915008a02)) [(0x8a5b97436b4076547813698548a237864372614a9a02121023750, (packedPaletteRows 14 0x23400d8801c084600aa8415404b9805c902e404b1200828330425500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x028576133a4977a39560889494b0873678524b9121526086310, color 0x4219667391a35783a0358ab8b35a81b774a8665102724024130, exclude, color 0x98531baab406758940435ba94298a62a3b84774132127023810, exclude, color 0x21857948a6895a70476924656379487629845a9301512026310, exclude, exclude, color 0xa794235808697541308755498617a4368a149456012231a3620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a7b51543860765a69297874a6920a57496327458b32113023610, (packedPaletteRows 12 0x4c4026082a8215402b9805ca02e48132021884041426084aa80)) [(0x4766a12423b075a5b934689385903a647b7a56418102121973520, (packedPaletteRows 16 0x4c405e009e840f4085a02049006241710258425c108e024ac20860243008d5010a02)), (0x16049a405ab0768ba52598971768945203596247b832113273610, (packedPaletteRows 16 0x4d003e011a8407402a9802ca02a2811120a88454412a204509078125b0829500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65a49a7327a086b81340853988024376998365477512125093610, (packedPaletteRows 17 0xdc004d003620168409280a8a054442a2115104a8814c10ae0488c10a60253009d5016a02)) [(0xb59144398a7087ab378ab697b2846957073268496512123023410, (packedPaletteRows 13 0x17a00bc025e0096a00b4205a082d021680411403848540911500ca02)), (0xa8916275638570463058bab19074ba65998346b77514223043620, (packedPaletteRows 12 0xae0056802b00514208a04450106500324019011c440a210b042))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a21373a9579bb5980a479389560a7576b4a364216162023510, color 0x037a682984984451a63b0b8a940b68639b7a47b212123063910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86b04469087923a05265831430a589a391648b9212146a83120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98b423a757908568517034b6b49159047b83764aa612126083120, (packedPaletteRows 10 0x2704138102a80350822811140259405c42161214d00)) [(0x039496b1b8a687576881a35018a7a2035b927546ab32126023710, (packedPaletteRows 17 0xb8205a101d0212600928098a04c48262113102b8483c2122029101246802308118208c04)), (0x03494691897687576aa183501b87b20358427546b832126023710, (packedPaletteRows 15 0x2e082b020b420aa081d02126013240489024422a1215050a80a5404918414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x453a28978498389b4b015a727a795418147b336051223015420, exclude, color 0x48297965877ba29433a64654a015297817b6936051313015240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79a0642489687ba689213b028a0975181754684331246013720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63952b868470a8711049537a50563984a9154a68ba32121045620, (packedPaletteRows 11 0x36080aa0074203a041d00a6404f10898215b401d8408c10)) [(0x4b55a216107478a9293068968804395ba3a94b656b31212053410, (packedPaletteRows 17 0x98207a105d042e8111404a98054501e241510888423c090a024ed0056103b041d808ec02)), (0xa87512a6607494b8b093453497950b86a25347684831212053710, (packedPaletteRows 13 0x15820bc08560086a011408b88834241e1097050781214049d840cc10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x12836479a28b9324269a17ba87a1690349a6765003784134021, color 0x6195586b470846303498292b0b68953854a6bab221313045610, exclude, exclude, exclude, exclude, exclude, color 0x0841578a09a637b568a4ba32a49b70632ab7456271316024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457b246ba08689a5103a87a697a80354935971469632121073520, (packedPaletteRows 12 0x4c40460807020550069405c902e405112068423c091d8410c04)) [(0x1754b63b608787ba234986a916402759a96a734b5a02113243710, (packedPaletteRows 17 0x118209c01450826405714088905c422e208509008284c109a048501256101b0421808ac02)), (0x7683295a6085b9a64650379378304761915b9348a012125783120, (packedPaletteRows 13 0xf8204c083e008aa0094106a04350082481712048484409118416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03899297a268267712a60ba24710b9a3673b9651434b6031420, exclude, exclude, color 0x184653750872a9853265a176029548986734aa9402113263710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x635324798a67b0ab9307869a46510ab397597a32b951212015360, (packedPaletteRows 8 0x2c8046201b04094081a022ca00a2411084)) [(0x049865a23475401283a76891857263487a07a984b913251016250, (packedPaletteRows 10 0x2b02094204a0434c00e5013240688434408e1215050)), (0x074815638499a0635b37a956a842698b4a0b6a585912325028130, (packedPaletteRows 11 0x3d401e840f4082a020cc012404314018900c41260857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0878672a49460926b79ba2ba35a869706b978b9113231031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x029687595384aa46220697833a9480154196a56131286013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x619532478a3749b48a075846465506879a9786322831212015340, (packedPaletteRows 13 0xda006c1006042e8403402994054808e240b08408285410ae0495012)) [(0x2185b64997ba47348278504b46508597a597a3826b31212015340, (packedPaletteRows 10 0x2ea003402894054502e2417108b8825c40a61201044)), (0x018b78496a593a348225704646556807aa256378b631212015340, (packedPaletteRows 9 0xf9001a013cc022481520278844c14260893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95261644a708575a9096714aa05642632574a84372113023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8352079924ab37384492a8050638571a3687556614512012340, color 0x9b460131a759a387257b44657850baa7469322b031212546310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03941847b78716a59b803968a29634087432b9855612525023410, (packedPaletteRows 11 0x5e202b04154203a044ca0062403108b8485c21120855024)) [(0x9285031418aa675a7b6872465b75a4830328765a7b41312024310, (packedPaletteRows 14 0x2740019009c404e082700938022a105d010e404114068485c212e088d014)), (0x32b908476541697b865b87465875ab03494783b6a612321014320, (packedPaletteRows 10 0xf40019002a804d0082220d0845828441106084b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x075a294a47895964a30972574936507a7634565113221031420, color 0x816364875a27939875a40465758a69a4793869a021312024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7b1a46b4a289386980759754367809a87943625621312024310, (packedPaletteRows 8 0x8c010d402a8115402792034242e1089014)) [(0x3596802b274ba9a71b7460465048ab739694731a7a12321014320, (packedPaletteRows 13 0x7a008c802d0416808b40289804ca0222811120888844421a204d042)), (0x6353297b948794b60b587646515b0387982173b4a781212015360, (packedPaletteRows 9 0xda006c40060412810b280590114480a2201050))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217a39658904b687572b484658956b730a4738290801312425310, (packedPaletteRows 8 0x2c105d082a804d280a88134242a084b012)) [(0x9235a452867087560497684657018359b1b86235b631412012340, (packedPaletteRows 15 0x4e802710118209c0115041e8095300a8a054482a2215108a88254409e108d044)), (0x519338b6560a24878b24a746578564b30a276b850701312425310, (packedPaletteRows 11 0x4e802b005540299804ca0264813202388144241e108d050))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x756132399a069570498a6530a96547a5376428a421712042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9a863105835a7921374768564869a73427a42361470215102a350,
    color 0xa349260747a08528a959823676a318760159634a8641215013420,
    color 0x403793a7583208872905695649580a317629a178a611442125340,
    color 0x056a28a47954769a472710698923179405a439a56513236031420,
    color 0x83650204647086a9474793152a9a59760937654a7511223183620,
    color 0x6a2459682893708a7570926a50347a895978a3545114112042360,
    color 0x1307a4a0a5608667983287471268795a0896234a5892113423610,
    color 0x243765703840894569087aa628094a761978a3455a11223163420,
    color 0x6a7943171a3632592096784658534697a792a834580141202a310,
    color 0x867513a6549085a642903467359429036589874a7a2121a083210,
    color 0x09a9237aa78981366458904153840579a75834a15612626014320,
    color 0x2747835455804916903186a89086297543695a476a11223073510,
    color 0x8794234360859a14375086286604a978156a7849a511223073420,
    color 0x099846a53478307a32258764a59617359803685a5217212016340,
    color 0x38960a37875749a47540a268564963a85629a8372511212016340,
    color 0xa2902863674570895a05749654309a16831467827614312812350,
    color 0x4276853a1a430923869782564a740381698731a46001552124350,
    color 0x09945236a516807843519774928a765403675a488a11223043610,
    color 0x2534a7695980a3865078a246508a37654872a4567611312024310,
    color 0x5678604a932a4784322573a0495078156a4a59383912163085120,
    color 0x9564764349807518698071a658a20785421a5843a732121023960,
    color 0x3683148569a0464897a038a49205347699126a547a52121023680,
    color 0x904862393570a554a978412a75a8097637315a968416221613520,
    color 0x563a04976a45634a89135078620a8495747291869512321027430,
    color 0x723518681204a7351483a585a93675a4046a79325901992426710,
    color 0x8941399a4780284a3028591560467859a63a2547a752113023410,
    color 0x736719156845945a08429756436704985a9853264a21312086310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2120] treecertify1216_2120 (by decide +kernel)

private def treecertify1216_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x49176230a541548b29a56939a780657486ab9821b52033181a230, (packedPaletteRows 17 0x9c007d0046081301098029a0214c01e500f202a8483410aa0282c2076015a481d2110902)) [(0x8a9345026652789b310748428ab75908b15b83a6ba31421075320, (packedPaletteRows 14 0x2a8415410aa020d008e480b11058843c0919840cc08960132c0114056920)), (0x59726340a781726a18856aa38940658474825761b920331415230, (packedPaletteRows 17 0xb8089a104d042a81134049a015412120256d0016103b022d8056b00b5015a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2348307a985769a9836a43b79621a286b79469a85610124024130, (packedPaletteRows 11 0x5e020e810f240b88404411e084302456102b0215808aa80)) [(0x21a93068b843ab69748b79ab927748a69b343b8a5610221031420, (packedPaletteRows 13 0xf8041a082500a6601320208823c210e090904256102b0211808aa80)), (0x0739b294b72830a92735846845914869530468795612167034120, (packedPaletteRows 13 0x15820aa103d042a2405108b8485c211a090302438091b0229808aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x217639838b795a5874649568803b46979b73856041221014320, exclude, color 0x0123475a78ab53978a49854749a03b8584b5956231921014320, exclude, exclude, color 0x369724b574a9b358a67a21760479b5614b59356110223031420, exclude, exclude, color 0x082a9346b7a3034b686b3732a898ab204987a56112496021430, exclude, exclude, exclude, color 0x18a53b24786395a41b867b8203495b8a8ab1556240321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1724908a348a6998a426b96b318b9a4688a4b6235630112023410, (packedPaletteRows 17 0xfc007a803d081e820f4087a023d008e5017084a8245c112e0484c2056042b0095500aa02)) [(0x76aa30313842854b89157ab97868267a395476a85640165023410, (packedPaletteRows 14 0x1f100f820ba044d00aa600524099015c420a090504298095b08258104a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x92146089477823b9765a2749649a8787a3164ba130321061320, color 0x4913729281a2889b50475523b775b13968b9a65103668034120, exclude, color 0x37421b8a566b94b576797268094765893745256120193032410, color 0x273618aa85549768976392470a7293945738a46150128023510, color 0x2318994953aa358645848a69084369742638a561a0612024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x239179847a84a6b867ab368a9037b42a86b23a895610126023410, (packedPaletteRows 11 0x1d0226601312008823c24120848c205602230095500aa02)) [(0x38a6bab3925785b64819264560937b45a257a6345710172042310, (packedPaletteRows 14 0x2380078803c1045042281114042a014ca02a281512008823c12118416a02)), (0x3241896a4737b8b9a4a7b683902b3a4786a897235610126023410, (packedPaletteRows 14 0x2f04135002a0424a01e481311008823c121a084ac205602230095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x27394367abba5859a52b7456780364ab1342969110412027350, exclude, color 0x527a356b953787b6448766b9914026538325b86120118032570, exclude, exclude, exclude, exclude, color 0x3825b49798275a793518b456087a14b9ab7829b110342021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x943a789584683758721465035a71942631475a5110262064380, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b1997885756b78a64bb8367079362b8362b5876410124023510, (packedPaletteRows 21 0x58083c0125082a820940259201c80a6281311098840441262055090582254050e0246c08a60253008d5012a02)) [(0x082b479aa89952154a672975b6540b78937164ab5631321014320, (packedPaletteRows 16 0xbd00562022a0114108a04350122804f300390124241a108d0449821340911500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9736ab046a746b98312a94280679543a8942757810123423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3451076bb982747829831591b85ab834657675895640162023410, (packedPaletteRows 17 0x78803c045601128413408aa0204412e1215084982454110a0855024a80a5340098414c08)) [(0x7398136a6b74b5ba4892b8a187908b4a793259a75640112023410, (packedPaletteRows 11 0x3f001f04074083a0134a0224801104684834210a0854c20)), (0x7451086bba3274ab21375881a75938a764b6b38a5640162023410, (packedPaletteRows 14 0x1f04138043a084d0102209308498221410a6049301496801308258106c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x739a02869283651a15b64b259b3645a98814596a5640b21014320, (packedPaletteRows 13 0xfc007c803e081f010f8047c011d080e804110498485c0921a014c08)) [(0x537a9107468b792328461865304985763b2496578630112524910, (packedPaletteRows 13 0xb820bc011d00aa600d240a9014c502e0254d00a6103b02298094c02)), (0x0b28286a9a6575934578678923940578a13a54865641321014320, (packedPaletteRows 11 0x5f002ea00f420ba085d022e8083402984854121d8114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2399784a4b38a5251b9a3719560847b1879a467140232051830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b81a6934b8a2979238b18590359478b2849ba75640112023410, (packedPaletteRows 14 0x1f800f880ac103e020e8107402694004411a120d084282154092d840ac04)) [(0x72a91669446bab84879ab137904957a63324ba765630112023410, (packedPaletteRows 13 0xf8202a1015042e81132028888044122121101488092b0815810ac02)), (0x734818685469a2b792b3b19650a749b562b695875630112023410, (packedPaletteRows 14 0x1f100f808aa101d020e80874024920544802208504246104b02298088c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04127b9a81a78323908a62979786401a3a79465142663034120, exclude, color 0x437a9958874716a285a92a03a82947685473956120135032410, exclude, exclude, color 0x1b5422765984668a182ab9347058a9a61784b5a730321041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x279a38738392586976147905839674489762556140512024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a40748386739958367b949b2880964b7ab7a645631221014320, (packedPaletteRows 11 0x568006840d410a94054902e404114008881c211e0911014)) [(0x2387a4534361b858b9ba6775829069754a894b736910221013420, (packedPaletteRows 13 0x159003a041d012a6011280890154502a2101104a8815c242e0293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2476459a758a7a93ab951289097ab2459b64765130123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26478387052a5639a057925680596374196b756431921014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02341a4557896089b66a74417ba796ba8a69738bb532112027310, (packedPaletteRows 11 0x46080a840d4102a011ca00e481520288902c24161089048)) [(0x5b340275817961a76425841649a4a578669a83477a30212065310, (packedPaletteRows 13 0x118805c042e00aea017420ba080d022e804728039200441260885012)), (0x73190b9463b4a6a1688ba798712b7894624a63b95620123023410, (packedPaletteRows 7 0x3e801f040f8023a0804412a0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x391802b9475b647948a53826564859a1b8534a965610223013420, (packedPaletteRows 13 0x78807a104d041a808324019013c4802209509068425c1222084d024)) [(0x0678b4569742a815734896a75394087658315a675621321014320, (packedPaletteRows 11 0x5e402ea017300994014502e2417110b8845c412e2049012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4352759a14586764867199ba086a5493964388a130221031520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ba4073538b9786989ba49725708493b51349ab75651221014320, (packedPaletteRows 11 0x56802e81034023940549002280d12008883c211a0491012)) [(0x7934024ba85b8917685929a6540583a9b8519a345631221014320, (packedPaletteRows 16 0x7d003e201f010f8047c0135040e601528008a004441a1209084b8245c109a028d012)), (0x21b4078338a78b95a59b49b2a804a59b765a74385631221014320, (packedPaletteRows 11 0x5e8006804d20208a004441a204708478243410a2048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2731728b958b5a9986745643b06785584739b65160142042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23807a5a591797489639352aa36895693a85156410221013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23470b938796a183198b6b728b8a9436789637155640221014320, (packedPaletteRows 8 0xac100d042e8089202a89004412e0897024)) [(0x0164359738b0b5387b98284b94986b570a3984765621621014320, (packedPaletteRows 16 0xbc10560086840f4101a014ca02a404714078881c412a204908428245410920295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x83b425789374a83a66278479405a68a36798456110221041320, exclude, exclude, color 0x57836a19075692848a6456364981a02a6438198102352124350, exclude, exclude, exclude, exclude, color 0x0288542791936a9787582b9350b876671935456341621014320, exclude, color 0x074976298a5198b646895b49805637136b45956321321014320, exclude, exclude, color 0x64793826082731a54695463a954760146985aa9201321514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x64154320a730719a37829aa894606584725a98467913512862530,
    color 0x2354a019673983a9478578a256378a4598415a765610221041320,
    color 0x0a1374657a954048238371239a696485a709527a6512861021430,
    color 0x139743a668542595488273a28177548692a784965600113023410,
    color 0x241378369a5895739a582645605698347692874aa610712042310,
    color 0x7123486a495279a593768a42590a4768563895a45601321014320,
    color 0x943862a035469846a1782754a01897456789a3545a10223763920,
    color 0x012a49a84757659378499865a3a408975837965a5621321014320,
    color 0x12a409456794a68267783a95312a378594289a765630116023410,
    color 0x321a0748589692814591796a8a693475884a35926510362024310,
    color 0x83a30579464a4192281676185a7465983925a4375910252037410,
    color 0x37a678547489294a9238a15670864357a82345676510152023410,
    color 0x8906920a347a36573845762a75973a45890593786011221814320,
    color 0x2871045a5a449697688936a9327397a4536a57816510226013420,
    color 0x34680623a7587a2a65459654691a84537598471a7210312014360,
    color 0x4a780724893293653a5a92468a359467831658a75610721014320,
    color 0x9234805747625a59796aa87260a83976463a94855611321014320,
    color 0x0274982798a25613a578987a53a80697413a65796541321014320,
    color 0x36840527a292a467897a1843789589a7634453769a10521061520,
    color 0x351803a77964a99a488613a126884a659647952a5620123023410,
    color 0x34450267a368a5267369875467a1983545783a129810212014360,
    share 0x28643279ab88ab6473a947a5106987251931b678b910423013640 (packedPaletteRows 0 0x0),
    color 0x3458026766a8859a471527549a985476376149589a10221031620,
    color 0x8234a997aa62651775482846749785036136758a5601321014320,
    color 0x6809a337827472468216a39784a75968394368575610152023410,
    color 0xa870658946721573049a478a99354706834198a75621321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2128] treecertify1216_2128 (by decide +kernel)

private def treecertify1216_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4099a56784a3b227397b8490364a9170683ba3726012165235140, (packedPaletteRows 13 0x98404c102d402e805128099012c441e1215050a8220c09158210a40)) [(0x38514276599703b93a0a48627ba96ab041949a856012175245130, (packedPaletteRows 12 0x8e001e800f02078088a100504228111404289014422a088cc20))] [exclude, color 0x01576297b463bb49835401a958864039ab89728312521031650, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x38457a99b2508a9751602a47813a578949ab7b0012334241530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x9367185460382b8a6604b59896ab0518529b325142123034160,
    color 0x8a31085467b67942406585b29673b13a47269b601213423a780,
    color 0x2a89375b71a4096385029a748609a8567369865413512042310,
    color 0x0358273967ab6865b608946518903ba5b9837b9217112052360,
    color 0x0587b424b3640a52587a97b517a8409425873683121130324b0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x492b7536aa0426a79540886705864738a975676213112043a10,
    color 0x5a934588990766374b160434ba037459b465a7a126221031820,
    color 0x57a1345462687819630685962a83b7ab3925498092124034160,
    color 0x35496b24560b728647369b928764b5752493ba9012113035410,
    color 0x793387046b04248094a532ba5089378a27951a1152121537840,
    color 0x57a8927b334a7462084654566387593265a8796014112052310,
    color 0x5340294b5678096574803a286907854638549a9712113263510,
    color 0x86b079aa540b37659027342605874636a758497212113435810,
    color 0x59466ba3894ab724329507620586472934576ba812113035810,
    color 0x16a74462b8939b2738a50a9790b4a6843b7a250062113236410,
    color 0x834707236a451529870a35994728904698a646a151213043850,
    color 0x58644a9a8175086b370429829a76459a5264339012313752610,
    color 0x837409aa819589753608254b345087456273956212719042310,
    color 0x95462a5a978a057260962b960685476a7239584312113073a10,
    color 0x96a5346b4608a450b38a178b87056451a3b4648123221013520,
    color 0x3a873ab104694780b497a69b46093878b2a365621281a042310,
    color 0x369701845753aa45320a9188946840977a56458123261071320,
    color 0x7324648453560a7b5876a9a88597645b67293b8012113034510,
    color 0x9b7aa7446609289073658b4a8607a426ab83959312113034210,
    color 0x9a846753ab9a94b2760854565ba4397b268a4b5016112042310,
    color 0x5a782463b54b47a290158a2993078a83b79a418052131432750,
    color 0x74936194b30b79a0945b867aa5b7463a8b29756213612042310],
    shareMany (0x8542716846034269373957a179598a6547625498b502113038210, (packedPaletteRows 11 0x460216a015408a82404110e0248c2046045300a94814a02)) [(0x1532b8a746075669423b59a4912965b7a752ab36b60211303a710, (packedPaletteRows 19 0x560222a00b4205a043d00a2600928088a0444822211110488812424020886c2086044300a14810a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a56287940351b8193b64624578649a5b368a5a101223036120, color 0x53836594668a4719a51896737024831247b9827001225135460, exclude, exclude, exclude, color 0x824a243a501b774ba974567a54965a39576a256103912012340, exclude, color 0x34754516b869a5768a7b983407654892a8716a8201332092130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7392886746a04bb20a4957548a36b097813752869b12131036240, (packedPaletteRows 13 0xb8085a041d010a480b108582454112a0843012a6084b0225804aa02)) [(0x21750a37790b6445368059b962590b86464935718513221463720, (packedPaletteRows 14 0x2aa017408a98054502a221510898825440a60490c10a6045300a94810a02)), (0x016b963756a809459780412b7a4804b653498b6a7a13221483620, (packedPaletteRows 14 0xb0103402594054900e40451089848541122049301438095b0215480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7602984556479445623864915036889316a775012137238140, color 0x37564828110879560b27b53601695764a7958b9212334054130, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9564bb358a23a8b76a24b5179a804675835a62497203112096310, (packedPaletteRows 14 0x1340138201c042d02125003108b8825c409a1215024080a4308198116a02)) [(0x57648185a639843a97a42061974046758b92a3862a23112096310, (packedPaletteRows 17 0xbc005c082e0217004f4207a0124a00e480920208825c40ae0853014b8095b082d8216c08)), (0x0153458645877239694280b67a9a9058727683459813212076310, (packedPaletteRows 16 0xbc040d022a808724058902c421a1211048a82254091a028ac20a6082b02298054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb464287659a380289a718ba4a948b627a6b3479303112062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02656492463875758a19475083516a309b897826b712134034250, (packedPaletteRows 12 0x2a1055011a240d104a8221c109e0483014b6803308298214c08)) [(0x0ba2174546a9723576643058715a35680a98296a98321140342b0, (packedPaletteRows 12 0xbe0036042ea017420ba085d0222805524018820c40960887024))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9817256850491b8597035569a3470826347686b123241347250, exclude, exclude, color 0x0285974a873629b564718606958309253658b65121437031240, color 0x79851a44625786a79435a89263347089a629116032121034750, exclude, color 0xa2638974625674b80735619a677814a9b3a8291043112023460, exclude, color 0x87421a95026a59736805719643038469625a49a432115038210, color 0x65b94468ab79876278150743b9308619a652310012145235640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x675101844652294a8b0957b7963a3b48634675829802135236410, (packedPaletteRows 14 0xf004f5007a105d021e808110488485c122a089501456105304298114c02)) [(0x10358547469aa956ba7952269b536187074812b66b02134234150, (packedPaletteRows 18 0x2320038207c0105402a84174108980444822221110848481c111e0855024b80a3b040d8106c02)), (0x0194623537b9258a5a20689641aa6809484a6b297831512046350, (packedPaletteRows 10 0x68051202b8285c122e088ed0076103b041d810ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05923474685a51967805a386a77a6049678949a141335026130, exclude, exclude, exclude, exclude, color 0x021a23978356797a820598a76708458a97536b8163512062310, exclude, color 0x9341b29267395670ab5b167a580764a5724b306402113534210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a5787460842943b23095669b1734a9785689437b702115235410, (packedPaletteRows 13 0x15c009a1055041a8115402794044481a210b10208221404a5810cc02)) [(0x95a1b646a654657a0492572735b80731a31479287b02134239150, (packedPaletteRows 17 0x138083c015d40228095240b8905c4422209710208285412220895042681243080d8114c02)), (0xa3651746289594a2738650b1987604a89874a9320502113236410, (packedPaletteRows 15 0x4e082b02158083a105d0212500b202b8843c240a090f014b6105b0419810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a0993824625873a967840568465117405954a93b012313514260, (packedPaletteRows 8 0x7c0855042a811540498843c240a084f012)) [(0x03b44765a818a3958a297064814967a806563b785623512012340, (packedPaletteRows 11 0x5e800e8417280b920348092240511028480c1106084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3507905a4708228674698216543987469064594121332165730, color 0x78342b5481093a5392948abb89a4a5879a78556013712012340, exclude, exclude, exclude, color 0x1478954567985762063489a314687549358a7a4023112023510, exclude, exclude, exclude, color 0x930404965a372691748a0a657908574656a498a213251761320, exclude, exclude, exclude, exclude, color 0x4a583b909456b399054a85a96118075686a3276213612012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0876239bb81750a95658b42945634a8b092a38476a15312072310, (packedPaletteRows 6 0xaa01142099010c500e048b012)) [(0x9b7a82a0ab57943857056b284561830a72b739146014312412350, (packedPaletteRows 12 0x3c104e042e8401410ba021500a2600f28059204442222055090)), (0x703028a68a9ab4a5676249b04565b013a1b24358b914312512360, (packedPaletteRows 11 0x1e801f080d8107c0144a026480d09098244c1126084b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06347b892b5973b63445808516b170856a8b52179723412012340, (packedPaletteRows 9 0x158026a011c809e240f108a8815410ae0495012)) [(0x3465a0392b8a3559870657b6a19794038985a2141721612082360, (packedPaletteRows 13 0x178083c01250812810f404892054482a2217108a8824412160493012)), (0xa178369a9bb340678241698b34707564824a978b5201232681a30, (packedPaletteRows 9 0x15840ac100d0206804f280b8a024242e0885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83638a46790b56a59147b248086547914752824102321571630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03288b644659737a14b05a9785b652097a295718ba13231018240, (packedPaletteRows 9 0xb8403a041d00aa4053108888234111a048d014)) [(0x0b3421864589759aa7598018a46540a867a683246523112074310, (packedPaletteRows 9 0x17500ba085d022e808f402392014442a120b024)), (0x5a3890844616726a049b5a89b54b5309673256b12712321015340, (packedPaletteRows 9 0x15408aa023d00a66013140788144122e048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x076b349549812896025349764860572618574a5121332084130, exclude, exclude, exclude, color 0x32a0b7990816a478256a8b378a6b90746b8a9b9112334042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08a496681873357a296870479567a096bb2397455613512042310 (packedPaletteRows 16 0xad005e00a284054104a044501228055280a9205480a62405110b8811424060917042) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x18a432530b76534497ba878ba56ab5b7a851256023412012340, color 0x07693a7384584a725806aa5746a057973586456123112042310, exclude, exclude, color 0x093461597ab23574820867417b0a69425893b68213812074310, exclude, exclude, exclude, color 0x184a80596492730795898417790486675a82456232115043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x428165137580469a7896056592705a947734892aa732123043810,
    color 0xa72350485668752983036a42849614570a86a4979711312024530,
    color 0x731842974aa03465a32a4869196a8769598256175603512012340,
    color 0x632585748970a3a9480792a54564a097621679489a13112062350,
    color 0x5276945a45304271393a68964871679858a91657a802123036140,
    color 0x063a684998750a4539706127968502468428536a8a11223153490,
    color 0x74583a36659aa82520894336945067845521984a9411712026730,
    color 0x93a5a8744650728726649053168590416983698a7122113034250,
    color 0x39a2845946515672176058a986760a389283a7647001234134250,
    color 0x045a79685471927a83905668a59a3206727163841631214043250,
    color 0x158a574629749462839650a63183096876748a327002115235410,
    color 0x8943263736045172a5a089575748a65039458a929a11212048370,
    color 0x7395a04786218964520863944a95680a5398265a5612a13013240,
    color 0x79320175a958a39456402987a8424a086863429a6513617042310,
    color 0x7a832594461408968a9753a271636094858496716001225135420,
    color 0x60382a7975516054a943688236908546794578a14713221a13520,
    color 0x613506841879a932725a609471a09547827683545a43212076310,
    color 0x2793641884a05278590a9314396a75806474a5864612321071530,
    share 0x0b98397a74a0b867822635b4a468605474356b7aba12113263810 (packedPaletteRows 0 0x0),
    color 0x63279154463856897aa8541427aa8096756482737502113032610,
    color 0x25986073a556a8a2073184846973450794387a257912161043260,
    color 0x2864819375704235907a821a5740a69743748265a653112048310,
    color 0x7a593a96253064894025a9a764804765832586478613112027310,
    color 0x355109466487879423865a1978296a037a6472397802115235410,
    color 0x371436642058852a72805451497075a46496873a98a3112026310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2180] treecertify1216_2180 (by decide +kernel)

private def treecertify1216_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6039729046702415278459b468a3976584058436a812131536720, (packedPaletteRows 11 0x5e022e8113280990114422e090b042a6101b02298096a40)) [(0x6032ab4046a0821527795454ba3398657408645a9b12131536820, (packedPaletteRows 12 0x6c043d042e6017140b8905c442e209504478093b02218090a40)), (0x604ba25046902815278ab55b6a3398657407b5a6a812131936720, (packedPaletteRows 13 0x78043a023d0092501724079014c500a211305098244c10a20248c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x695005446389b571087837947a3650499b756ab212131836520, color 0x64a024623b4152778a55b68738765049b37a687012131536420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8562b1a8460547a17b986b63248345a677ab5261b402131032580, (packedPaletteRows 17 0x118207c012d401684134103a023c80a6220105038224c0526024ec2036044b00a54812a02)) [(0x75a291844605b6a89596b8634a9325a6481b524ab602131032590, (packedPaletteRows 15 0x3f001f400f8407c103e021f004740489010c4806220105038221b022d8056a40)), (0x67839825460b49946bb56353b161958372138459a502112032860, (packedPaletteRows 15 0x3f001ea00f4207a043d00a2240908408285c052e0248c20a60453009d480ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42357429a08ba7295a7828ba793874a9ab93565101531031420, color 0x527483739035996848654456648739a19328779102112062350, exclude, exclude, color 0x3a48716455b2ab475a66b87a536870187a53b96021231031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48b1729659930bb847a5077620934786b367b5496012135235410, (packedPaletteRows 19 0x268022a0114108a040501228045120a88814410a2055050982454052a0254c20a6025300a94814a02)) [(0x01385689b39a705273762b4563b47a560279a435a614212054310, (packedPaletteRows 12 0x8d004e101a6011280892044809a205305098244c112d8092c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x876242846376b3a9b7ab85109658743745968a9012113034620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x405986bb77a8054a471659079354683174ab998123221a13b20, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa54250684686727817596b2939734506838947a6b912131035420, (packedPaletteRows 15 0x57002b4015808ac021e0096810b40208884c2122091302418095b020d808aa02)) [(0x032541762aa872958495b798479a053464618a976531621041320, (packedPaletteRows 18 0x308178088a085d020e804b30059015c421e1095050a8243c09220284c08a6025b00ad4816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6a88a07b95b4694478079b4a046571a975b9220121252137680, color 0x93724584670525286a4684793956471587439a6012131038520, exclude, exclude, color 0x082a418979679576a476583849a560165374865231321041320, exclude, color 0x73655844687841904647292a0653789357a26a9012131236540, color 0x724539b8062965b0463857061759284952617a8112334745130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x472853b7b314a861046757a9226945a386a1b8359b01821025370, (packedPaletteRows 15 0x26081301098023a803d0816810d202a8902c422e108d042080a4b01098052a02)) [(0x3278a1859779ab53096454a764960ba75b61395a6521321041320, (packedPaletteRows 18 0x2340078042a0425012e805128089204480aa241710208283c10920497012b61023021d804ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6284a15788953790576b496594506895638141732132104b320, exclude, color 0x3285a19a77484769a964a5495380a717a859465021321041320, exclude, exclude, exclude, exclude, color 0x02a91951a478579a481579534987a0a4b725865382312042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63420597468354ba815769986a717a25098728a3a912143032140, (packedPaletteRows 14 0x3200d8406c1036010e840b41089205c4802221702458092b40118116c04)) [(0x5732068746b9543b916b53846a71729506895287a812143032140, (packedPaletteRows 15 0x64017040b8087a105c902e280111068285c122e089704268095308118114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x734567a26687381959280b9845a062497554645123141092730, color 0x3507692b54a9761248a10a935254837697a6517042131635420, color 0x2507736a93648684949b046585a049379147809131252851360, exclude, exclude, exclude, exclude, color 0x05497086325a19218b7293a8387450697b19a8b452131a34520, color 0xa871b46395293a5b3801b54a2049587a59ab775042113234910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92441a653708b839850b61ab4a0b387465b862a47632112042310, (packedPaletteRows 13 0x13c009c044e0117005508468242c10aa049501476803b081d810ec02)) [(0x95326275468ba5b13a06b748a740a516b1b674380601243137520, (packedPaletteRows 13 0x13c009c804e082701138049c012d009a210f08488223c050d8410c04)), (0x73818165462a69725903954b8a407568bb3579460602143235710, (packedPaletteRows 18 0x2b00978023a1055012e8051300b9014444222055084282414110a0855024a80a5308298110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x79526494681a9383029627544856171867a355a001243137820, exclude, exclude, color 0x0837964a5984537502617a4890657257293b865121463023410, color 0x579246546b7a18379a85943082579692178651b031241038240, exclude, color 0x703a14b296a259b7515687467358905b97632b9304112524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75919846b3542a353a1081ba9a407529b65472890802143237510, (packedPaletteRows 15 0x3f002f080f8086c013500ae4817140688154212a088d0423809330819810cc04)) [(0x1347a9469a56b965504787a12638250792659b3a0502134234610, (packedPaletteRows 14 0x70411808ba101d021e500f202a89044422a2091048b8123b02218088c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x324a546853757a636167a46984503778652a49a012182032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4780b9532b5b846a07952a6098345ba53418656231691041320, exclude, color 0x355466a05798a179494387a8675940269743880012132432510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2570a6044609a76a73165885a933482569095847b7132213154a0, (packedPaletteRows 6 0xb010f28099015444060a13012)) [(0x5970b2044609a73a7916586b5a327a356b085647a613221315490, (packedPaletteRows 11 0x5d40268213408b9803ca0224057140b8884440921083050)), (0xb5a62a7887309147196805926ba059368a7156747931221056320, (packedPaletteRows 11 0x5e802f0809820bc02250816811528039205480922409024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x34586838770122915a704465075a96386479595121362048310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4788a63b65041675b0856164273019473b784a5212315042360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x653814b045936829757490b1327a76583859762b0702114234510, (packedPaletteRows 12 0x6c103602228053240390154412a1093048982214092a0291012)) [(0x384b7019ba9a62a853076525ab46590781965ab45641321041320, (packedPaletteRows 15 0x1e801f20058083c0145400a811140279803c501e210f10268424c1426090d024)), (0x39462013855879a9680576627a47690381b89534b741221041320, (packedPaletteRows 10 0x170815820aa104d0426811128078422c1216088f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b523b4a9148078496579456379a85b09a2387b5b12312012340, (packedPaletteRows 11 0x4e009e840d410a9405c901a220304418211c091a028d012)) [(0x8b352097460483927a58b965a19a45780a7548127a13212015430, (packedPaletteRows 7 0x5d082e8097402a90134421a0915012)), (0xb12a89ab69047296b37608456304785a9a87319b5721341041320, (packedPaletteRows 11 0x5e100f00915009a1044c00a5011120888434212a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0478596a52ba49a8b85093a569b8405a4a98b56121621031420, color 0x7569671451b49241ba920b56546387326b4759a031232035410, exclude, exclude, exclude, color 0xb7073044648582ba6508a710865947654a71b3a212313516420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a87289a733025b31407952680354897669347185612651014320, (packedPaletteRows 8 0x4c0455042a8115404aa0134808a2417024)) [(0x02a53756871832ba960742a96794b608a63b94515614921014320, (packedPaletteRows 9 0x15a003a803d01225015240a9011c480e208f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a38984796527469b20239588470b35a73b9856121471031420, exclude, color 0x35a8695b790177b274a465078a563b89ab32565121362028310, color 0x21745a89330a68767684254a735968a78614556031221041320, exclude, color 0x137548948869569a5a961280769a4227a439856023113023410, exclude, exclude, exclude, color 0x75932641065a404683489748601957269714595812332072130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a35b7980a9869b34607274567096345b147b9355621521041320, (packedPaletteRows 16 0x3d0046082301118048c0155082a8215408aa020d00ae281710818813c210a090f024)) [(0x31a97bb58a309785049724765405379b6563714b6521621041320, (packedPaletteRows 14 0x2308078209a1054c02a5011240a9014450220a050488822441092048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x92372089450a45879435a256723a84679504a3896511661031420,
    color 0x97827695463082816415a454289345678a5341766a02131035720,
    color 0x9867804aa435985293205745663a980744a732180711262164350,
    color 0x657191a746258498258a7a693309857468345697a402132036510,
    color 0x0423796a265a4245780686957a8345069617538a9513121073420,
    color 0x3a749283860a7695057628694643095a85a186349511221048320,
    color 0x794a261946105858a76309827530364579895a47a531221036420,
    color 0x780a627946359538364a265a114905768a9471655801223134720,
    color 0x0958213a3a4987457105497816487503aa3256745612662042310,
    color 0x96371446349a5a72a580169582086574985a49237802113236410,
    color 0x47269143697085a98606a93897482a076345a2385a13271081290,
    color 0x2a67148045768a98363450a3529976318856391a5001224134620,
    color 0x26507823a893a44a5908567a234a0958765371848911726461320,
    color 0x98572576380138635906726a940936587a6394758a14221014320,
    color 0x07391827952a403675a882a57548376a0a6189546541321041320,
    color 0x2a483776309295460857a62485970348687359646411521081320,
    color 0x2768a0429376535468031a8357445a960389a6853912171052670,
    color 0x732861244595601a6958a784a5257638436478a1a702131034620,
    color 0x43360a19a769879576852a645578360a972958362814212054310,
    color 0x7a953628a609a7548456538a147105869286795a6412332012730,
    color 0x8635291779836a980567527a69740653813a6594a841221041320,
    color 0x195728932893734547a0826953a875469a6341756501a21041320,
    color 0x398645466392a57115a091a782480576978649535702183234610,
    color 0x5629838740a194150576754a9a790536818a96546a31221048320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2192] treecertify1216_2192 (by decide +kernel)

private def treecertify1216_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x274ab9419808358767b04948a2b8015ba9393b785631227034120, (packedPaletteRows 14 0x1a821530019404c80ae240d110684834141a028d01256105b04298108c04)) [(0x027849a74918681293a720b945aa58019343b4785621557034120, (packedPaletteRows 16 0xbc0456011a84054083a0144a00e404d120b88454212e090704268124c049d8406c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x493779a961328166084793568772189584b6256021534024130, exclude, exclude, exclude, color 0x493847659a78b29a87638b97107a8b9476a3b56021136034120, exclude, exclude, exclude, exclude, color 0x0383a6641789567287490a7253907a254876a56121534024130, exclude, exclude, exclude, color 0x983717aa073a20476252a987805a49136348a56421686034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49308475206a15266902b7a67983a8069757693ab821134a34120, (packedPaletteRows 10 0x1302134208980444822220504818122b080d8116c04)) [(0x3a9b085485ab9732207463682797a465089569781421113036520, (packedPaletteRows 15 0x36022aa015420aa085502168051240b9014c481e1085050b6105b042d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x53914848096648a2a69539327a876431a5478b7021175035420, color 0x763978a08768654304589584192045764963254221113032780, exclude, exclude, color 0x76084743525baa42658ba58218356790386a756021134a34120, exclude, exclude, exclude, exclude, color 0x3a9280487645647192650a87924563876975870021131539420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0813658b59297442b79873603769870159ba94625641352021430, (packedPaletteRows 11 0x5e2022841140269805ca02a404d12068823c212a0855012)) [(0x0863759a5429a4b76818239032a6790752a492875641351021430, (packedPaletteRows 13 0x15880bc103d402e84034108a043cc01a500d24069015c48061213024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0748a5a49356789542189707b990b87a6974556132132032410, color 0x2373a998140238a7b7b3a6b279167b29a9b725604166a021430, exclude, color 0x46373a7893589762084b9a59769b6a371b87656012412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0828453b3aa65774986570235a817428039937483921116062450, (packedPaletteRows 12 0xbc4056101a8209300b9401480ae1217084a828541126084d012)) [(0x07a84b55399560849317386aba42619ab5065b393921823021580, (packedPaletteRows 12 0xad0025401e840f4046a0124c02a404911048820c24260905044)), (0x05286a77364593a47837602a8971642803993465b921115052470, (packedPaletteRows 9 0x158205a104d008a404914068903442220915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0786529367b8497254a70b4816a024b8a846b39521117082650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092738448a756a69471b69b3a628469702aa79485621331021430, (packedPaletteRows 8 0xbc044d020a404309078283c12220891024)) [(0x49172b4a8602a539a76097b51968056194a769355631423031420, (packedPaletteRows 11 0x56202f01055008a023d008a2111104b8244411220491014)), (0x03937a824668b4879b1093a589749758036b47985621551031420, (packedPaletteRows 11 0x56020e8107402294034501e220309068243410920497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x781a76a940235b438b468b474390681aba89294261172036170, exclude, exclude, color 0x03447895b9a87b51985a312b7890134bb598a56221435031420, exclude, color 0x0879b9a95363847a860617a8246087ab7a64956432119032410, exclude, exclude, exclude, color 0x08264934679387a1082a5236487590262874956931551021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0168230b47562ba4875613936544579283038b747921991481260, (packedPaletteRows 10 0x2f100184069402c900e4055120b8485c21160855024)) [(0x095874a3422695638562a3b3a97173854a0483a7a921146068120, (packedPaletteRows 14 0x308178087a804d042e81134049a013cc016404f120b88444240a0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x081859543264048954623a36477968107369869321175075120, exclude, color 0x06479a24896b037837413547a57293b0ba58679521116065240, exclude, color 0x0983b52872b63157940492853740598ba591856714321014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2451476a953a849765702869689a738751a83a655601132032140,
    color 0x037496794a865a7a452189508a7a35064975963a6512132032410,
    color 0x1259774648436aa9688a278a96530497856785935602112032410,
    color 0x639200554708645871286a4a79383a72540a58749712131432560,
    color 0x264975618431a5784a97583982a8014a79373a965601225034120,
    color 0x3804a90958427867521976a0584360a2569486547621331a41230,
    color 0x087826a95490a3173a498662a4774381a60496375611229034120,
    color 0x984376974085382a123069657230a549768a94675621a51031420,
    color 0x1958784a03687a65673029a921520a96435349785642117032410,
    share 0x5a84045473309898371386976293576598240645a921121026430 (packedPaletteRows 7 0x5e801710178405c105e042f0117804),
    color 0x274909863a743a9a34302718a583985907a8a7295611552021430,
    color 0x35980648414269a927279560a38708a9561645785611332021430,
    color 0x076939794842a07a868a69a368725a47890824675611321021430,
    color 0x0998374a7172a6a5258a606358984a95167426895611332024130,
    color 0x0a85998224786927128a70a736973904a86374595641631031420,
    color 0x25744361983259a8679710a86378a857642892755601431021430,
    color 0x724595784309a8674a389052a672034758aa82475613119023410,
    color 0x354708aa4972899841a5306927520947a58875495613123023410,
    color 0x1a4553263804398697685a789a1a9471830357648621216045320,
    color 0x1a87462941a7a2852948a668793739a6810356975601234034120,
    color 0x6498054636527a3650a8498329a478a5093a93871521121034620,
    color 0x3996745604856758a840278374910827396729655621135032140,
    color 0x8267393710a9a718098a5338a527a901852259745641664024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2306] treecertify1216_2306 (by decide +kernel)

private def treecertify1216_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97a10934376428b765803765a85492b50893867b5651146023140, (packedPaletteRows 13 0x138809c103d020a8097120a88444242a0905024280a1308098204c08)) [(0x764825a4270834a59193ab57b937a176932329585610145032140, (packedPaletteRows 17 0xf820bc0435401a840d4106a0435008a601128028844c24020a17048a8125b08298208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x724ba942790a4a3b78965397b883579b182b356051142032140, exclude, color 0x3641288ba8b95a449ba237a864296a80a3b6856021163032140, color 0x7391496a828a487036a4728a69823a699736856410127023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x832617995b7b41ba09536a27456a9725bb3a16575640123023140, (packedPaletteRows 11 0x47002310118208c084602230049120a84204142d8404c02)) [(0xa74596186308659a2853a649a75324719138a547b720148023160, (packedPaletteRows 14 0x7004f4203a024cc016501314048844c40820a05012b6105b042d8106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x143a86b599778a97280296a887a26962974a556340113023410, exclude, exclude, color 0x743089658a52894306a4292a6882a0799736856141153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1239645405baa7518b79565a6b93867247498231b820131034250, (packedPaletteRows 12 0xaa1034c01e404d12088883440a21201050a8125b040d8112c02)) [(0xba516972806479414380693825a0653879138a525642159032140, (packedPaletteRows 15 0x57002f080f820bc085e022f004f420aa08550122280d120688434409d810ec02))] [exclude, exclude, exclude, color 0x06518643b7a792970a4a19b68a904b9ab4328b6237112028310, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3271a865778b40a365ba18b6964852845623756420113032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27846824370597a635374b56b86311b6829964385910215014270, (packedPaletteRows 12 0xac105e021e840f4088940544826204908408285c122a0487014)) [(0x185474143697862593063852a86b3357a6969ab4b920172024180, (packedPaletteRows 14 0x704158087a8045082a810b30059202c80a6280f10878812421020a13048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x594643349078569a88079a2b742586737523683110221761590, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47b328b5a1367a83b02748967b583a7523a5656810412012340, exclude, color 0x5b14b32a409657ba14298a759494b76319637366201520721a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x956b46374a3827264905729481a182673a137598b720115085640, (packedPaletteRows 12 0x9d001e102b0055402498034a01a4049108a88104140e0915012)) [(0x8b042475b81590a79b90782445670985b328a9756913312512340, (packedPaletteRows 10 0x230405500aa105d008e405512078420c11060855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x19b7a5436049779815b7aa962458a9586a42186620121025470, exclude, color 0x95347582608768927b0964650657b86897245ab113312042310, exclude, color 0x17565a4376338a7976150a97236a985496823b9820121025470, exclude, exclude, exclude, color 0x8493b72561386b45902748995a97357b9325656610412012340, color 0x73512992a80466a57907aa8509574224a759656413316042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9ab175845a6374187a01688a3653689472786ba35620152032410, (packedPaletteRows 12 0x9d0026202704138089c01550112501724078841440820a07024)) [(0x183b49a247039ba9b7b6a798a1674ba396a742535620112032410, (packedPaletteRows 9 0x115008a1045011a804d20248a02448020a17012)), (0x92621874a53085a54670bab16970a9675875a2465634113032410, (packedPaletteRows 14 0x2740138409c105e022300454082a0224a02a241710878485c120e0851012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9384183786069445270635a5697b4586963957285a20112723410, (packedPaletteRows 10 0x2710074083a02049006210f084a8245c112e0497014)) [(0x163ba7997626844559b380b841989b56775346b20420112523610, (packedPaletteRows 14 0xf40155008a0254c00e500f202a8a054482a2215108a8812c241e0849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258367b7696b4690458917a4284785b694b3785130221017320, exclude, exclude, color 0x28a9b47b301b36547a6a8429364a784976a8b56130221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2534126a698074396708a97378a7456829472856651a153032410,
    color 0x17a35844260387a84976598931569743894275635620112032410,
    color 0x348972472a658a46015789a93578943522a759465610136032410,
    color 0x1a24856937658a473078a97961228679557329466504113023410,
    color 0x09a38792474760593678256aa654936587028a536511142032140,
    color 0x13877a96480695648a2035a291805728929438a65643116023410,
    color 0x682a46543702985a03985475a1814692751347a6a920113736280,
    color 0x02a6942759403867813a67a75837856a093786a26514152032410,
    color 0x2a09742347658a96584789508176359612a8a596a310214614270,
    color 0x031975a4278460a78958946a3678997609a682576521135032140,
    color 0x768369a34748059547028456a89576183a1362792910212513740,
    color 0x1a2797884a089a69542657a521648257a73652485630113032410,
    color 0x0659a948366580454283797a3843a976098736251721112023640,
    color 0x1a39a475547398360247897658aa1387683769156520612012340,
    color 0x3aa46189567804264907821a425395736a9675348310231971620,
    color 0x8547743a3608292495923a5668a62458739756485610119023410,
    color 0x2a6317a427789039468956a1683896a73973824a5604112032410,
    color 0x834794134862577a08956a75a68a2594729568435610123023410,
    color 0x691337885954a7454a80767429823a79598a76235601126023140,
    color 0x436421955a76826a07854935a84a9684196714327910232031650,
    color 0x3a25442aa97697480897548469578931a63791825610132032140,
    color 0x8165a2750847358992784a73649a9657319a32655640162032140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2308] treecertify1216_2308 (by decide +kernel)

private def treecertify1216_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x068a7b34352b74b7581536a097832907548825675641126023410, (packedPaletteRows 7 0x35082a601524028245c09298412c04)) [(0x072a3684366894b789193ab09ab2b4097a889b265641123023410, (packedPaletteRows 13 0xf500ba103d041e810f402a94054900e204d04868222b0815820ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2731456a84967a7b8857a985302a48568ab3256041137032410, color 0x98544954703856bb8302aa6920976481328b96b112153032450, color 0x427695a8459b24a89365296b30ab64977b46a56031112023410, exclude, exclude, exclude, exclude, color 0x13ba5975a874049a86043929ba8b691a3915b56224153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0126475b4720a95697485a7a68563a9703894a525631812024310, (packedPaletteRows 15 0x5e202b040740269403480a6220910498485c211e091102426105b042d8096c02)) [(0x083a6939562b7245195037b793827409647698525641185023410, (packedPaletteRows 12 0x8a0454c02a501520268a03448122045048a6105304298086c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43909a195b3a578804ba77a974b03938b47a256221818024310, exclude, color 0x03a65497bb085b39745749487936203489b7656221115024310, color 0x95ba058b35864039b477344873905134679ba60112226413520, color 0x653a534192b839472a646579346a10a249631ba001252174350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016563784860248935289bb7979b46150ab945269731512023480, (packedPaletteRows 15 0x16082b0043402a90134482a204f084782254109e048701438092308098214c04)) [(0x069b72843549a74618506b9b82384509a84375625621136032410, (packedPaletteRows 13 0x158207a8055082e601720278a054481e220f10438243b08258212c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x25863a47b762430b8548a39a0568b7156b72aab031112725630, exclude, exclude, color 0x455287838606b390764b979b06954296b4513a9121413032580, color 0x506479a3806796886309750a928145138459297221413532460, color 0x09528761b60435946a9ab785249a609864532b6321413032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x072834693767b0845956b829465158b6470a5784b921119052730 (packedPaletteRows 9 0x7500298054808e2807120388854409a0855012) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x8a508939b076a14b3561a4b22695a370963585b121628028910, color 0x01895a44567a3788643a07a227609a5161497b9521824021580, exclude, color 0x0372a9936a687648385342059380a5961a64949721112082730, color 0x0958a4a47368728b56b705255789b0a476b98ba421112024310, color 0x7566b0a5334988a9529b1465184360ba9827620031242146350, color 0x967098345b5466420a783ab748756039793868b521112329510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25753709a6a3b8869a08261946569715a1938275b701442152340, (packedPaletteRows 12 0x2c4045080e6013280a9201c480e2081050a82434112a0851024)) [(0x2b9582749810a56349078a5475830a659a89b3725614312012340, (packedPaletteRows 13 0x5880ac015d401a84174107a04550092501324068904441060903042)), (0x07ab6924273480ba6818b79a9872a8b708724b965631136032410, (packedPaletteRows 7 0x54a02a404d14048421c120e0845014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x28b57a496a045785436796289b57a837a96b556041113032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096447825738b5a7b91069b677936405883492655621132032410, (packedPaletteRows 9 0x15820aa104d0222804914048901c122a048f014)) [(0x65742b9b361a878b36a8964653894a01b958ba340201252154360, (packedPaletteRows 12 0x7d004e0092810b40479403c808a240511038821440860a03042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3759a887b26a95754914651490673826493876b001362124350, exclude, color 0x0a776594980948a187579338492a70835647956221135032410, exclude, exclude, exclude, exclude, color 0x31a8a83704994b6807a465098356a42749a8665521152042310, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x3a87945462095465687b86690a7854967b84278021112523910,
    color 0x58b6579a84058017962a697890465a294a67567124142023810,
    color 0x1a399425b7585687b1945653864ba07b1638594062321081320,
    color 0x7468355346b709430b765b81049678b157b48a8112223013420,
    color 0x0a854a649704b9682b38393508a491b36195419221156b36a20,
    color 0x06874b43752b356a0b443a85ba7043a37456819221116068720,
    color 0x86749342a954670a38bab63b07a856597a842b6021112823510,
    color 0x657729283038a96a27594465895367a054896ba341112042310,
    color 0x51a358987809aa77910424653417982b7394ab7021352421350,
    color 0x9841a92b7a067460a328b9378094567693824b8623112043710,
    color 0x9a56305a3749835297146583a71096164723820071242146350,
    color 0x65977a437b99a025468465a84350678473629b5231112084310,
    color 0x2b76a1a4686509805697a35b70852913b37285813212a037160,
    color 0x79519859328064537506463783a56983a6792a6024112423810,
    color 0xb9745a683245087a6b8a86736849a53548b7256021112023410,
    color 0x93b58aa2587862479864657843b9a0ba3724567051112042310,
    color 0x5978435062a47301549a6b65b0948a749a15b28132761061730,
    color 0x319b6788a9078907ab2a8708b794a329a74b856423112023410],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x256844ab959a78a839327679540728359378954b6501116032410, (packedPaletteRows 6 0xb40058802c0155082e5007202)) [(0x274659249a3a4798643b58ba6802579a6a7396b25601113032410, (packedPaletteRows 5 0x58807a103d0222808d280))] [exclude, color 0x739185587608a46076992b02574893246397865413126023410, exclude, color 0x68434b75a3b7a84b72a48564107836a5a835b97201112062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x98536956470824a652a03747970285a962138659a713141023840,
    color 0x26394a54589aa7891827658563076985a7a462395601132032410,
    color 0x087a7344372489a258159a8096568a09743946a75631162023410,
    color 0x01394a5643703a5872469a9658573a920a8269355621814024310,
    color 0x952a6475086926938072a1465a31097843784a29741135208a350,
    color 0x0537646a7468a87512905a9a33a4720688924a576521135032410,
    color 0x397a6a39680297857957804a4651054a83686519a421312026370,
    color 0x7338094651926aa9282485904650387568a756315611472021340,
    color 0x034a1983475730754a9153689628754908976524a826121026730,
    color 0x258757313438a0698a49a7465a03479187a492619601252184350,
    color 0x84753596a802676890165846559801437137a492a721342021360,
    color 0x1a84627930579678735089a96092a584658379426542113032410,
    color 0x439806aa45503875898a217935626749a30927436712161032450,
    color 0x34152a842a6794a98793758086396785a78539a25601162032410,
    color 0x2a19457846374993867826a957862504a6542a835601153032410,
    color 0x95685317430694863049574a88720639aa3647282912125085610,
    color 0x69a35a8827439a3728406545616843759352968774011120923a0,
    share 0x53378756b0496984081a4779a9a40587345a8139a412221031520 (packedPaletteRows 0 0x0),
    color 0x249584570764a2671a8369798687a359089346275631152023410,
    color 0x3a7585792860634284296a4651976a4809684317a201352147350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2312] treecertify1216_2312 (by decide +kernel)

private def treecertify1216_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa3792ab42774a561b8b8561b673035468a7846925650132032410, (packedPaletteRows 16 0xac4056020aa007402998024a0062117090b82804111e0857014b8093b08258112c04)) [(0xa9768a943774a5b1473856186b2025468a72b39a5650123023410, (packedPaletteRows 20 0x9e0056202f04158089a101d042681134042a0134c0125011120188444409e090104478215c091d8104c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x35792a8a447a94528951897a40a923877349a65021135032410, color 0x9238616897a1a84a97831a720473a9527496356420168023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x743907b85ab81985a53068b9220964a7b32a74585641123023410, (packedPaletteRows 13 0xf8807c0425081a810540489404c808e205108468245c10ad8104c02)) [(0x743108585669a9642530b89a290ab482632ba6595641183023410, (packedPaletteRows 13 0xfc007c403e081f010f8047c01150412804710298423412298084c02))] [exclude, exclude, exclude, color 0x7830a6435b81ba580987322034b78665487a35624117a023410, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17bb48923a86983a6957a761b024b697a89a67435640113032410, (packedPaletteRows 10 0xf08172024890142402089101236102b0209808ac02)) [(0x138a85629b30ba64076565918704956834925ba85642112032410, (packedPaletteRows 14 0xf800f8043a101d020e805130099203c411e1093050782224109e0494c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x326bb94ba1a785867a7965793a52b098a723485021138039210, exclude, exclude, exclude, exclude, color 0x8616a0453b7a47523509ab28586ab73784b6a70021183532610, exclude, color 0x18375980452a7687a654a99376a85b49183b556220341041320, exclude, color 0x1873b8397674b49129578b04396a87391b54856220551041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86257343981760a4780ba956918908ab46747536b312213065420, (packedPaletteRows 8 0xac10550816810f10898821c24060893024)) [(0x0325963b38146767a8849076b1a5870193b47536a912214045320, (packedPaletteRows 14 0x2f10135008a082d0126601728098904c4226204b08488283409160291012)), (0x76b3138a64087545ba2459318b45b0436789a6378420112572610, (packedPaletteRows 9 0x158807c0435082e500124099014c408a1215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1367a99b3a8a3987149482670974a3688a71656240621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8631b74257b4838949a63b165a0675ab273ba685640112032410, (packedPaletteRows 12 0xad00562022810540228814c241e0a0f04808221c09260285012)) [(0x193b278426034a683ba87b79b18b65793852a4695640112032410, (packedPaletteRows 9 0xf8089a8035082a8207202a8485c21020895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x039498596425774a5702175670485985274966a163123023410, color 0x6934564271517688157582467b6054b548736ab230821014320, exclude, color 0x72a1396b82aa1468a3993b87047b963496b82564801b2023410, color 0x3bb17a46504a739596371a290658474a6957296220113532410, color 0x76a74270394315a295a95a67a96573893426756140162032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9547384373920b7460567658207456981569b428621131025430, (packedPaletteRows 13 0x15a00ac4056102b0415804ac014d402e841341078843c408e0905024)) [(0x1b8668443734a0786a076b9b620a758b4574b12aa925121025860, (packedPaletteRows 11 0xe0816805128039202c808e281310838281c120e0887042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x24588aa31047656875932579a58143675948196110226073420, exclude, exclude, exclude, exclude, color 0x75a834945b3214697b6b5903645a926b34725a9120137027410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6731a437684ab479b82b18960b9847a6284b69a5620112023410, (packedPaletteRows 7 0x56202b011124079011c240e1081044)) [(0x267345a8b619833bb9a69582a0a369b54a84b9715610221014320, (packedPaletteRows 10 0x1f40174106a04350092600f28048844424221081044)), (0x276a4b783418b938b46a97a26046ab398ab936715610221014320, (packedPaletteRows 8 0x9c043d041e809128038902442122041044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1383a792a79ab74814b2680489b37668143b956290621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x273a659185339a976845290936875497845a156410221014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x27451a8972a597a832a868943093286478367549461016a032510,
    color 0x2681a5785395a74637a693a87403a728574283a95601126023410,
    color 0x15690944277a65984a8350a37283028647a4a6396527115032410,
    color 0x12367435982a97688a65a87160a56784334895726540112023410,
    color 0x5a8745643249713a12686392a064857939a681578920151036420,
    color 0x7983242706a48a492a5351679a438675939746586510162032410,
    color 0x2895653346814747a8547a7a943067a593838269a910212015640,
    color 0x13349a742607867a458759a6913847a36596a2436520115032410,
    color 0x156a7a0347584693654860643027859438745321a029121927560,
    color 0x182a9a58960347567428a7216426875a974582a66530113032410,
    color 0x133774a9a4029645a765689174509786359a63428620112523410,
    color 0x1984958a0367a6387a699251a2a7648953765a486540113032410,
    color 0x298446363907529a78385952a187839a45147536a510126076420,
    color 0x3a177894352846947a8690a9237947a8362435975601126023410,
    color 0x42683879a3a79489752a863a503567849746a9235610112023410,
    color 0x2364451758a7567839a8986720a89645782473965610123023410,
    color 0x286a83992472731a4968a94760764839a34786915610a21014320,
    color 0xa304247689516a85375652967785a4091476893a9510223134820,
    color 0x34278429a7599a81728689a53086a5479639748a5610132032410,
    color 0x4579889601a26a53184697458a3647985341965a5620321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2320] treecertify1216_2320 (by decide +kernel)

private def treecertify1216_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x72ab85948509ab54103a94ab7383290a5b89842b6431124023510, (packedPaletteRows 11 0x3e201f080f8107c0215022260172803842330419810cc04)) [(0x537a95b837208a4a0847b57a26919b0a472b936a6421193023150, (packedPaletteRows 8 0x5c402e020e821108478245c1099820cc04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x37a438b472a8b1957866b257274a5b60a6b4356051123023410, color 0x327596854626848609aa94759408b357734b110021131534260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96ba20874b5645b879a132a7b179a846085374a60601225153420, (packedPaletteRows 17 0x138803c044e0092840d4088a015c440e210308458284410ae0297012860853022d8086c02)) [(0xb4889a636520a5093875126575024867a759a3866a41123023410, (packedPaletteRows 17 0x17c003c405e042f01178047c01250812805330079014c50262113104788114108d8210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x20339a86446a785b98652b9470a85615497a37a501223163420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42650a7b89656710b6549584b785ba0423a94278ab21131092760, (packedPaletteRows 14 0x13800f8043c0115020e8051240590144500e204f08438210c048d8106c04)) [(0x68a5437b0269751740a5957a430265b4929645a3ab31121023670, (packedPaletteRows 12 0x8e0045402284114108a04450122805709018092304298092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x129848a9775937456a541337a965206435a2850026118634210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5b140986359a37432846707954b8015a473a73153721892025190 (packedPaletteRows 13 0xd880ba805d082e820f408ba020ca02a405510268421414220495012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, color 0x04873453183b725a084a4b87365ab0177a5b369112262075180, exclude, color 0x4b708965b67a52015a49b64558a64079753868912198202b710, exclude, color 0x05868322790a416895464958957243607546349321171075280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67893b453ba056461b5094b8a9208475625367ba9421123023710, (packedPaletteRows 10 0x1b10158406c042508225011240890154500e2215044)) [(0x37649ab85a268446ab37901896a084756ba473985921123023410, (packedPaletteRows 11 0x1e201e840f408ba014cc01a500d202088214120a0855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8952501a85974466931329766870547416385a0031221463820, exclude, color 0x7a498255106164ba097694b29ab8563ab649106203321714320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a56509b607b44630781a8297a0938545487319b931221473520, (packedPaletteRows 10 0x2a6013280a90134501a220d1086882344096084f024)) [(0x08487563452639b465a3905a897306458a3674511921121087420, (packedPaletteRows 11 0x56009ea0114209a024500aa404514078883c422a0853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x08897374670a5650b23459163a95b8539164739221197b86120, exclude, exclude, exclude, exclude, color 0x02883994645323a7a29a4776508a43537468119621151056820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a83747492056b40859126575780a49645269a78a31123023410, (packedPaletteRows 9 0xd880ba104d0216809530079401c408a088b024)) [(0x6b94348a958ab076068912756408762ba28a69475b31123023410, (packedPaletteRows 8 0xba805d020a805528038812421220909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x29b3877965913065758624467530b867b59148a314221016320, color 0x89734854a7950a806981275620a78495a5927b5431123023410, color 0x97834987660650895126575086b2972495786a5431123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x26356948a1474530a865a9476150a4867781a3949701223853120,
    color 0x2479786953a840620463a28a34530a5678935a685611152023140,
    color 0x350829797a5a46197368624877480315a8a35694a601229143520,
    color 0x2158046780a746943a86a97257389615056918476a31224053120,
    color 0x0245348a5649a883709a126579a58704637984256971123023410,
    color 0x80439a53475690a72786546154a79386150a87390512212618340,
    color 0x237968a5481065463850979a428796a51867539aa501223173620,
    color 0x745305782a9a4246307a96698a936705815893746821121043520,
    color 0x235a378a899602464571752648940175a17849a66001523143920,
    color 0x356aa4797250864260a989a270479635878395a11621131034520,
    color 0x235466897904468a7346974811627a8503587921a001523123540,
    color 0x542a709a569305430916348794a60a84297643783812851716250,
    color 0x56a83758537249982340754928a36482917924686401167023150,
    color 0x3008573247654045a6489389a879452a09365a727912116268510,
    color 0x391764345924897587a693785a82570438264a755601126023410,
    color 0xa28365725952467483a9589a736497850173a8459a01121043620,
    color 0x96a3018675944538764087a91603758a95987a322412212036510,
    color 0x493a89465294a78a3670162577580a64923649856801123523410,
    color 0x5837aa96149646753480264879720185663875218a01523123940]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2336] treecertify1216_2336 (by decide +kernel)

private def treecertify1216_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x372814b5a7462759b9378aa168b08ba47629a3866540113023410, (packedPaletteRows 13 0x7880bc083d021e804b28058482c21260841014b8094b04098110c04)) [(0x73a81656894b21940329b5a9586b24a59689837656401a3023410, (packedPaletteRows 18 0x1f800f8807c103e041f010f804ba020cc01a501124018880c422e2095048b81204052d840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x103627547b569a354869a451898a452708a24937b920113834210, (packedPaletteRows 11 0x34c01a480d20228904c211e0906c20b6085b022d8096c02)) [(0x5ba81096207843072854ab5473075489642857399436112625310, (packedPaletteRows 13 0x17500ba105d040e809740249010c422a0914c20a6084b02298094c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x64826b307975a537169975a28954604b3256875118243043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78a595843763263b04b76a58a311206589332458b910214614270, (packedPaletteRows 14 0x2b400f8207c044d40228413300a94054808a241311098844c409a090d042)) [(0x174a0b639b93b81a60a8412b49a8463a09ba84695632821014320, (packedPaletteRows 7 0x3d401e840f4102a043d0126480d090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x084335aa977967282890ba15748968037b2a87545641312024310 (packedPaletteRows 13 0x15880bc01350806811740249405c80a62087102a84214142e0853024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x81b0894962a63902ba67496ba7b08462b849756331712024310, exclude, color 0x37b858649269507693b91572a4987589b536265120183023410, exclude, exclude, color 0x7482a9937866ab347baa27690ba376316a47956190221014320, exclude, color 0x743838709a52320874a19a6860a389823a47556941612024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3479665915897ab628744560853a749934a2855710312042310, (packedPaletteRows 14 0xb10178108a1055041e601711078843c40ae120d084b8284c10820297012)) [(0x509338464817267a7869524568a467530a296784b710312524310, (packedPaletteRows 12 0x9d002e08170045420aa014ca026481520238815410a20495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x856463819927875b6424560a4973682463789a9310512024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78340a62891ab5936940a96b840b7a968934786a5612321014320, (packedPaletteRows 7 0x3e201f040f8088a1024411a1203042)) [(0x78340a928b15953bb4a0a925840b35a89634a8b55612921014320, (packedPaletteRows 14 0x1f400f8807c103e021f008f8026a011ca00e480d2026881242106084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x157476b4a28ba065989a5b3498a752a26538765930116023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x796b24aa25183740689ab9a520a36795b8453b615613b21014320, (packedPaletteRows 11 0x3e801f020f8087c01154022804d28008822424020889014)) [(0x476823b8a9a33617986b92b460b6a3594b38491a5610221014320, (packedPaletteRows 11 0x262027010f5007a043d011e805524069014421260901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x59b5a85144673049826b890962375a82397516a310221813540, exclude, exclude, exclude, color 0x89778629803655046a429530546978416538756132721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x72498765a8451869a2536993a48018a3657691286530142023140,
    color 0x013889446729759a2056745a9a7839064524a6786531a12024310,
    color 0x65351867477a959824a3a17960247598639642878420113032510,
    color 0x27896567433a490128a9973a5a4579863839a4676510152032410,
    color 0x76432863476a894552076995a310179543aa9453a810212517460,
    color 0x5943175847266a8307265891a848a67497268934a630112029310,
    color 0x7283284619479a56089a45456a503817639751825610312a72340,
    color 0x2a397259748761834659a87420349867a45968175610321014320,
    color 0xa77828936a954661534a524a80394765885a47194910221013720,
    color 0x01349876571a95986041a2479468a9037793546a6523a21014320,
    color 0x788926495135563804913742158675941a847365a310223079620,
    color 0x17683949a325895742a087a4869485a697529a865601612024310,
    color 0x238a974a763565a30852944565486379a4293a877910112082310,
    color 0x2339451748a75849a758978a2027834a98a943566510125023410,
    color 0x823a257a74496478315a659820346875994753865610121093420,
    color 0x39284876548451057a416a49872a65398a315279971023103a240,
    color 0x381985744789240673959165aa457896273456286520113023410,
    color 0x4873539a699756047a6215487a069438583a74595621812024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2368] treecertify1216_2368 (by decide +kernel)

private def treecertify1216_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x47913a83968079b54707b6842864aa0761969b2a5621123023140, (packedPaletteRows 9 0x9880bc103d021e8047090a8424411220855024)) [(0x7846073b5a24651854924a30a92b7017826369a55631175023140, (packedPaletteRows 15 0x5e202b01115008a084502228049280292034481a2113090b8424c140a0853014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x077924a3870b9a185429a938b41a7980a385756421135032140, exclude, exclude, exclude, color 0x0a28456434169ba3970b57a93b86507a96b7156132241013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08235a7b3a5864945167b85076a164073a2a7b244921138027150 (packedPaletteRows 15 0x5e200ea0114206a084500ae500b24098901c420e204d090b8422c1226048d012) [exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x655443734a6278a790352b17807b693a967b81a021145325640, exclude, color 0x0269a848b8194a71273609a1b727a0b8983615634a246013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x081a436698274598a170b9319b8b568304a459a85623152023410, (packedPaletteRows 13 0x15900bc025d01128055300788854421a121704428214c091e028f012)) [(0x078a43bb9a274598a1106961b7a3596704a459b75623152023410, (packedPaletteRows 14 0x2b20178807a103502128051300894044902a2057090384234120a0847014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1882624047a97b670b8ab51620a78b4636b525643a113032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa621b9437a84604590378bb176a09b3476275a265623118023410, (packedPaletteRows 8 0x8c2056042b009114098484c14220853012)) [(0x4893748b8620ab1673a096a53940961375869a825621142023140, (packedPaletteRows 11 0x26202b010f4108a041cc02e501324038813c242e108f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x01695785a37825aa170947a415986420158a34b234163039270, color 0x6534862b40972a5785091934750b86948b94245121332018630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b19742687963971a12870683ab7580946329ba65643152032410 (packedPaletteRows 13 0x15810ba1055041a81174044940449026221310828815424220855014) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x73a58403919580287b5b32a898b12a738a5b956241145032140, color 0x74b634765ba5ab2093754a6951217460983768b102213a13250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x137794565906986a0a834924a8782903a17a51265643126023140,
    color 0x029157a238946748a432607a89693605a188a6595641152032140,
    color 0x053a9247769898758120533987a47a26039a46576512165032410,
    color 0x59a0358347465a18a69034578a672724160989866721123023150,
    color 0x25109484a98456a16570935268a797a60989817a5633142023140,
    color 0x589a1343477068194687506265903675429479316a22131025480,
    color 0x04548963a46270a987518497358765a9310863971321132025640,
    color 0x2a57836394037154409268675a996701485a49578411232056130,
    color 0x68596724a37084a7073158957a4105862943956a4a21123035670,
    color 0x34a18a5437276485297260596a9355768a3976a85601142023140,
    color 0x34628757344076a9638720655980694815a58a939512a13012470,
    color 0x3221a9543775608976a368a1672678459a2958a75604113023410,
    color 0x8364a51a8572904609a37625978902864a5369585614123023410,
    color 0x9871356a9454642747308285496217a5986368755602193023140,
    color 0x695048763a95a54620a154475987632409881a699812231031650,
    color 0x6785a4352a94a82112897091a753546987a798655604162023410,
    color 0x29374357026579a180364a679a41a506927a68795641153023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2562] treecertify1216_2562 (by decide +kernel)

private def treecertify1216_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x2b905ab43758648917946a78564867259b0a27683910251617240 (packedPaletteRows 9 0x58200a805d042e810928099014421060a0b042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x586443718a8b972506a3795bb40a53799a76809210218615420, color 0x0a23478a279985b47963061b589072683681a56124613013240, exclude, exclude, color 0x0423b778598a98190ab39a45678a2054a851756142331014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096387245785b2a929803aa756114a0577143a955634219013420, (packedPaletteRows 11 0x5e082b011742069403480ae2407108882444111e0857024)) [(0x08431a6b9590679828754a15647798650a2597865643112024310, (packedPaletteRows 14 0x2f10158023a80150422811728049011c480e2087102b8483c210a0a13048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a84b5a80719b197a359781a25894042597b85633412b023410, color 0x28498035753965b0ab64878624a5694145a636b10122341a520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084315a679a7b92872a0561989574a03828376545643112024310, (packedPaletteRows 11 0x5e082e841340449405c481a109504898221410ae0493014)) [(0x7a63598437561954013b5887b248069379673124b820121427950, (packedPaletteRows 9 0x15500aa1005042a809540299011c500e210b048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x091445b78a95628603a1756a75804982a7b6556334112023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09ba549784806317189a496173476a59027583945621352024310, (packedPaletteRows 12 0xac8055402a600f280b90154482a211510218484412220885042)) [(0x14b378a9470669a580ab78615a054b8762598b475632113023410, (packedPaletteRows 11 0x560112840f4082a014ca00e205109098423c122a0885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x283086ab749796b0a976892ba7408b97ba46156131223013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0842a3b687b87517a0469264a3476a58bab467185613221014320, (packedPaletteRows 8 0x9c04060122811520298841c21260907024)) [(0x09a25b4b79706381672b49182148936b0387b6145623557014320, (packedPaletteRows 10 0x2f10134104a041d008a6015280a9014424220a03024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a38b7578457913904669327543967945361806810221413520, exclude, exclude, color 0x044692b89731a908bab48238b740966938b1456213621014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0243a7b6a5b7368a4057147b665a7308b92b74865683112024310 (packedPaletteRows 14 0x701138022a1015041a809340249404c8086210710288485412260853012) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x07b746aa19618279032a192960a543453a27656943157032410, exclude, exclude, color 0x270941b819847567284546346879506724539a9130512862310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8421904625a5737a8654516a96357489094a68320730112926310,
    color 0x1937846770a96408269a2a7185049a27382a95676534116023410,
    color 0xa047246347596938057368278a698a057413a549861122351a420,
    color 0x72a31875692049a508693a1a56804a5828342a976594113023410,
    color 0x9342a4634707527980956483a718059a36753812a615212013740,
    color 0x8193085546017256a79617498496a3780a6384256523a12024310,
    color 0x93532898744046089a572a759a047659376a34816511228013420,
    color 0x285767980a91581470694a928a0493678861947a6533221014320,
    color 0x2686075529a94598973a607a825094178a5573643814126047120,
    color 0x598654a36907a1791023869468530482a23851494872141023760,
    color 0x685360a798a92a958271545460347a819452381a9410362127360,
    color 0x7230759a569848913a708963760843279234a6585614125023410,
    color 0x936590a3a87664a783642647102a1785945278a18410523123560,
    color 0x9372a6466948a739805a8275106514897574a831a410223135620,
    color 0x326488572098a607593a798a5a067485243725985614113023410,
    color 0x4048535982a196105a896749579a3405698367145623621014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2624] treecertify1216_2624 (by decide +kernel)

private def treecertify1216_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03862094a40b7b43286753b68a117b469a05b8799a13212716430, (packedPaletteRows 8 0x3a0434c022480b20258815414160845012)) [(0x6ba729043085943b17865425649894367505b8a90813221516320, (packedPaletteRows 12 0x7a805d042e811740479803c481e210f10288420c140e0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x043456a18707a63798296425756149805984a89212353076120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19a67b583870b48a7069242971503b67845362ab5623114042310, (packedPaletteRows 7 0x5e08268409402689034421e120f012)) [(0x67a05b74325459389b615087a692368741426978b803121426350, (packedPaletteRows 10 0x7004b4207a084502026015240a9014c240e0853014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2506a6871796445297086754074938178423694313512082350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789216ab34706ba8082ba515640b76853a2534965635112032410, (packedPaletteRows 9 0xf8207c083e00928091402998024212a0849024)) [(0x2a34587b9760894110b6a87b10469827368293455631525023410, (packedPaletteRows 9 0x15500aa100d042a809540249805c21260a13048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1ba90862078469ab75693891543579a80854926a5624112032410 (packedPaletteRows 9 0xd4203a045d012e805530078481c1212048f012) [exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a38b359779ba90728475a479ba05818a794556212841041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a39b4640967a1480578b72a07a84396b6387195a13221018320, (packedPaletteRows 7 0x460226811520238902412120857012)) [(0x1746a9b9207337a8405b87b190954b867b4398525623112024310, (packedPaletteRows 15 0x5e009aa0154108a043d009a600d140688834421a2053090a8281c092a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x635980480769228b451ab4324b658a1564a93ba012361514920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9251860294b54374a0588197530854796a8569324763112026310, (packedPaletteRows 13 0x178209c0856008a840f4103a025480ae241510278485410ae048f012)) [(0x17a07b63b84895376b9029815805967b295362485642113032410, (packedPaletteRows 11 0x3d080a810f402a980549026404d14088423412260849024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8a5174263979263402689385a173a50896a914575002154634120,
    color 0x406a28537509876398a0642a96306715893387655911224341720,
    color 0x342106448975a5927289509a1768a647156798a36701263531420,
    color 0x76a34599638085464081a5a29027a643928347a65911225087310,
    color 0x28a05946908337a846574a62586374a905149a687913221514320,
    color 0x20986a5654075431709a7a629079358644837915a913221413820,
    color 0x34197486052a946081547158957a263899835627a502134637210,
    color 0x8542a4690751a4983910a662a7850394a68673457613221053420,
    color 0x3aa1829267349547439058798655a698781675a25604162032140,
    color 0x956091582073463aa8269474934a8159052847137a13612028560,
    color 0xa572876453a4913a8162362976740598314635898902151036420,
    color 0x9672385a3460570841594539780769a426924a575712131042630,
    color 0x359824a646416514705826a79570943867816359a903221817320,
    color 0x862183527a7894173960a92514a765928935a7626501453023410,
    color 0x75286630a7894a98a0512a54907934856a6389574513221016320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2688] treecertify1216_2688 (by decide +kernel)

private def treecertify1216_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x172834370854b65a35a7625486767015928a156b9a20143623140, (packedPaletteRows 9 0x38207a105480a2241110208285410ae0487012)) [(0x275964371568875206b45ab8459349b60a76ba78a910291814250, (packedPaletteRows 14 0x2f01058047a8005041e810740449401c41262043050b8241c110e0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a297429564b846436087697b887601917598325621153032140, (packedPaletteRows 7 0x5e080e840f280a92054808a2117024)) [(0x0862b42775b8a394173069b967339506a9873a625641152032410, (packedPaletteRows 9 0x15820bc0415402284114108a0424a026404f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a8b35761b05b8608974a76a582a657ba547697102214614280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7ab5343739a484ba0b415869b250867931853b299120121825740 (packedPaletteRows 9 0xf8207c0155042a809540249402c42020a07048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x896971a095a7510a746a8242605839358647256243387024310, color 0x9a65b708b1375286a75b6a47289360825374b56341145042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17a29482908565a7087ab9513824096353785a425634117032410 (packedPaletteRows 13 0x178082a8035082e811528099201c809a240510898285c12260851024) [reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x4987357084a718425615763b6ba04358a6b53a31022a1516420, color 0x3216657074a9a5470b6a197505a82984ab92556428116023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa671b37684504a9038b7b176a0b47a65228a45b65623118023410, (packedPaletteRows 11 0x4e0426820520248904c4426120708498281410a60293012)) [(0xa6713398802b4793b076b15870b756482274b6585624113023410, (packedPaletteRows 12 0xac4046102b0215808ac025600a6820d40898884c14260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x659233477186a87487096a53a74028a59639a8544a10251613270,
    color 0x49974a25078a837520a9735a68460951818532966531142032140,
    color 0x26647347854a598693a260a56a103597878439150710212513460,
    color 0x298145a47460a8750a729157807a9354646298a56533112023410,
    color 0x9752446371954668037aa23988367a05935978610a10221813520,
    color 0x13824a3960a87970958a9a215078a645256a48736542113032410,
    color 0x0792664878495a4883915a423a13587901457436a910226136720,
    color 0x2781a42a38569a57738260a1657497a85653784a5604113032410,
    color 0x58827a5393a1793a4609876456493701a37498610210252164350,
    color 0x2536a43778941a799852a287687406a23946a3575601165023410,
    color 0x72803a564958953a61702859660a79245934a6785614123023410,
    color 0x28a13439866a783597a271a959260745889425765604113023410,
    color 0x475266857139a563094aa2879069854719854a377410223136520,
    color 0x7062763a456584182750a27869032487a8352a765641135032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 2816] treecertify1216_2816 (by decide +kernel)

private def treecertify1216_3074 (α : Type) (reject color : Nat → α)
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
    color 0x48628979750936a3857a50285164703657939a166512412012340,
    color 0x468305957a097195471264986a483764520a48277a21331026590,
    color 0x538a2604378465964778696a73110a45783249a57901212513460,
    color 0xa56305875202974a8974659846117629480679834321313016250,
    color 0x29a48437a643598a6037598579117a26048726843801213617290,
    color 0x69527484365630345a72a9581875a83719487693a901212017650,
    share 0x859659a98620b77658a370b8ab90763a5b937465ba12112023610 (packedPaletteRows 0 0x0),
    color 0x83529a66491287a76348597824643907586945a75601321014320,
    color 0x5948a1563120a96707938175a684870a69537456a612423023410,
    color 0x686359a43746a45272a05818475570461399583429012123176a0,
    color 0x83a05946508a49a7781346964822476598065179a712321021530,
    color 0x565847a804a71379a8906197a38803549a7476353621221015420,
    color 0x5753a4373980a67827a964914678a915630694a81402112625370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3074] treecertify1216_3074 (by decide +kernel)

private def treecertify1216_3076 (α : Type) (reject color : Nat → α)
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
    color 0x86a2978a23035a348590548756170569a17293865641912012340,
    color 0x243704997681526a7385a0a42670a465735678945619321014320,
    color 0x971025846aa8474a30a6892a93154908787459616513226013420,
    color 0x8431539a078a65a32068751a56990537aa2374695674112024310,
    color 0x84372699a739805794065187284a16814a976354a410225156320,
    color 0x7a3365054698712739024a86645489a676a842398910252174350,
    color 0x96219344377a8028a58756a15828a6592352964a5604113023410,
    color 0x694069835a527154437a608a279257861a7853697810423123540,
    color 0x243075a389866538a094627981a93a07882a69375614712024310,
    color 0x348524769501879a63704a29a68a8571974859310610223134520,
    color 0x41a988596945712a32a4789483a216780a8536295603165023140,
    color 0x370966540974478a9843a584a52a1789023598a75612123023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3076] treecertify1216_3076 (by decide +kernel)

private def treecertify1216_3080 (α : Type) (reject color : Nat → α)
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
    color 0x97830a615a2741a2676978546837560944a538926401312925310,
    color 0x047625985a9a6867a164205a2347065a878451391923131034720,
    color 0x8a3471a42091628a59286745635467890769835a9701312524310,
    color 0x4583082947a54773960769288a3263180455349a6912119052470,
    color 0x694385aa532367174656704884a8279317a381494102125095360,
    color 0x8346978436750457316a79a582690534818493259102121526470,
    color 0x497a2088a359076460159426804736a5835849177813221513a20,
    color 0x738809a1764194860645a75466a5740394567382a921312025310,
    color 0x8420a7565096651224915794a795843a03647918a713231034620,
    color 0x60378a461690879358a497465398a7450754a9829021312512360,
    color 0x484696582870795130759a976072a3948a2843565613125023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3080] treecertify1216_3080 (by decide +kernel)

private def treecertify1216_3088 (α : Type) (reject color : Nat → α)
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
    color 0x2748a49a8610a7655079978260396457849753866531221014320,
    color 0x294788960839657aa0474a9267046a53913874a65631221014320,
    color 0x683072a297a60954a84581759623a516897753469810324147320,
    color 0x964187375989a447862065312a76932a8a2485695603115023410,
    color 0x29407565a76801398a78126458349671a42783a6a610352124350,
    color 0x39a2350694a467648a79527187846a05145879160710223183420,
    color 0x793472a3845015a309588946aa0587394643851a5621921014320,
    color 0x60526546538082794a577941638a74961a4978169710232134850,
    color 0x78339486207aa594609839a760486397a976a8435612112023410,
    color 0x379866344085247190a6a85390a9457688563a275612152023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3088] treecertify1216_3088 (by decide +kernel)

private def treecertify1216_3104 (α : Type) (reject color : Nat → α)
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
    color 0x05a744891239389460a87695a835a6097a9483516521721014320,
    color 0x5483079236652a9406487174a598732906a9a643a912851013250,
    color 0x879135898527a4496a3075a176847a9523592a685602113023410,
    color 0x868207474a96735a456120a9507583469a3956283912132058710,
    color 0xa9741533852460789678196a583476a9565849725602112023410,
    color 0x76a2869897833517804a92a46439a6785a4537965601221014320,
    color 0x4a03908607159a267458538767861495084176296512332924130,
    color 0x6a9948562075463670a89a836083a745974a58925712112023410,
    color 0xa31766584098891320767985a079a4528985742a5624153023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3104] treecertify1216_3104 (by decide +kernel)

private def treecertify1216_3328 (α : Type) (reject color : Nat → α)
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
    color 0x8692343575a8385a074691a27565a316078674359610224174320,
    color 0x743683971293a89724598085a478a4537973a5865601612024310,
    color 0x57a23a564689974609281a645837190a63289a176810352172350,
    color 0x8472572903a7985aa059697183098a547a5389425614132032410,
    color 0x3786524a8a4264437860964a1072186595286971a910523173540,
    color 0x1433a7a956a7398940612594a64a73985916753a5608221014320,
    color 0x4592463408a78973915a625a70875491695a76188610223135420,
    color 0x308659a04789a527918578293927a4860438729a5614135032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 3328] treecertify1216_3328 (by decide +kernel)

private def treecertify1216_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x38a647292935240756a90716863a8904568793473658a1121053420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6146] treecertify1216_6146 (by decide +kernel)

private def treecertify1216_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x731a9645a494280215a39278658639a86795879615a650142023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6148] treecertify1216_6148 (by decide +kernel)

private def treecertify1216_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a436539a473280967a2061875460847653a57268a4791152024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6152] treecertify1216_6152 (by decide +kernel)

private def treecertify1216_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7327a1483464295589789761a56896a0574289243a5650113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6160] treecertify1216_6160 (by decide +kernel)

private def treecertify1216_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x620675394a7a08654390185589a424805967934582a871123a23610 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6176] treecertify1216_6176 (by decide +kernel)

private def treecertify1216_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x96291356a47847a4837208551897487a52698235796650113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6208] treecertify1216_6208 (by decide +kernel)

private def treecertify1216_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x499520186061a8437637458a286778a945103a67549571223039120 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6272] treecertify1216_6272 (by decide +kernel)

private def treecertify1216_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6385714273746a14818259a9a528249a80577982456560136032410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6400] treecertify1216_6400 (by decide +kernel)

private def treecertify1216_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x38a47943807262a417093a86258995a0748289275a6561153023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 6656] treecertify1216_6656 (by decide +kernel)

private def treecertify1216_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8231a773520a967240935681a786a8604592958467a564113023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1216, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1216, 7168] treecertify1216_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1216 : Classical.choose (branch_form_goal 0 4 [524, 560, 1216]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1216] [1282, 1284, 1296, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 90, 0, 66, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1216] [1282, 1284, 1296, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 1282])).mp certify1216_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 1284])).mp certify1216_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 1296])).mp certify1216_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2066])).mp certify1216_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2068])).mp certify1216_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2084])).mp certify1216_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2114])).mp certify1216_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2116])).mp certify1216_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2120])).mp certify1216_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2128])).mp certify1216_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2180])).mp certify1216_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2192])).mp certify1216_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2306])).mp certify1216_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2308])).mp certify1216_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2312])).mp certify1216_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2320])).mp certify1216_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2336])).mp certify1216_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2368])).mp certify1216_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2562])).mp certify1216_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2624])).mp certify1216_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2688])).mp certify1216_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 2816])).mp certify1216_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3074])).mp certify1216_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3076])).mp certify1216_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3080])).mp certify1216_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3088])).mp certify1216_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3104])).mp certify1216_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 3328])).mp certify1216_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6146])).mp certify1216_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6148])).mp certify1216_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6152])).mp certify1216_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6160])).mp certify1216_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6176])).mp certify1216_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6208])).mp certify1216_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6272])).mp certify1216_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6400])).mp certify1216_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 6656])).mp certify1216_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1216, 7168])).mp certify1216_7168 ht

private def treecertify2120_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0358776a27b4a3b6a8435628409b4180769b16876423112012350, (packedPaletteRows 15 0x5608268107402894024901e240b11078842c24160a09044482154092e024ac20)) [(0xb5236914187a45632597097b524658307a67a8946734112028310, (packedPaletteRows 14 0x2f8017a00bc10060416808b402998054902a281310888825430020a11014))] [color 0x5106248b2567b0434b5a318789467a858543697013221361420, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x045789a7385896a64a7361097a629750142b828132123013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x763482459273097486a11856b980568475476913a901223135420, (packedPaletteRows 9 0xf8205c0135201a811710898481b082d8050a02)) [(0x31586a92b6a0b7835784728a9ab43769b287b3566402115052310, (packedPaletteRows 12 0x3d001e0806a0034804a0254482a209510278480411120292a02)), (0x786641955173094823a74792b48056748a9382659802113235610, (packedPaletteRows 14 0x1f0051420ba0434a02a4057108a88124240e0a15042480933082d8048a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa2648973ab495b93a31977b2056874879a16261102361042530, exclude, exclude, exclude, exclude, color 0x71b36945a845b693a2748456b67a40a487b369a053112017350, exclude, color 0x8434318a572732796179a7a9064985928154656601532021430, exclude, color 0xa97633b906a286517b8a52ab508746782b5938b102123563910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01567729364293a7ba567094a4b8b409a943a5b14832125015370, (packedPaletteRows 14 0x2700434201a0234c01a480d2027884444116121104428214409220294a02)) [(0x025b746587a7b329a4963a403ab5104b714927656832116015230, (packedPaletteRows 15 0x5e802702114802a1024c022501720298882442221811090a8124c05258048a02)), (0x03587a63579b819a6b9614801ab72049a24957634813226023710, (packedPaletteRows 15 0x4e040e8111300b9204480aa204b0c058485c141e089704278122b04118048a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8147635a987923a9a2456456689a702763a4859023112078310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073b952aab7348094853278b3a6978147901a8b95642115012430, (packedPaletteRows 8 0x9c803d081a810f40299801c901a2105012)) [(0x0759462a8362879ba74339a841165610587b97a65812354016230, (packedPaletteRows 16 0x4c80560803020f4807a045d00a2500524048a024408a0855024b8095b40118414c10)), (0x0348678a9a7459087815152b6ab92a79640264795612335012430, (packedPaletteRows 12 0x3a801d202e810d300492034481a21090c018285409060296c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x85a909634627045a621735849760897238a6970123145123640, exclude, exclude, color 0x36850368140274574a92b9738ab8492097b6449126113023680, exclude, color 0x5106638a65487b9247574329b73590688925b78032114243510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0169284563476b78b3572980894b70864a2387966453112012350, (packedPaletteRows 14 0x2b00434041a0124a00e4815202b8825440960a15042b80a5404a98414c10)) [(0x6849a2257b057a13764a35917b806485735a41685701223134620, (packedPaletteRows 17 0x11c008a404508264813202b8a054482a2115104b86024242e0a1704438210405258412c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32b837410597a4a199a349826048575794a2ba4102123783510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37583986407b1a9462457a8569a37078a326906105214245310, color 0xb59a224b40a57798b8159197064857847531a57301223183420, exclude, color 0x81428b68765764305247a695170856a253718573a3412012340, exclude, color 0x74a5b910756398a8a3149ba9074856489573b9b201223184720, exclude, exclude, exclude, exclude],
    shareMany (0x815b3796a2463925b28a0a7b644657b0a68934b22653112087310, (packedPaletteRows 10 0x2340018101a800d20128115280389004141a0853012)) [(0x0b6745985417592aa43716708482b3a108995a832812324031570, (packedPaletteRows 13 0x15820ba405d102e84174108a045d011a600d2806920348092204f0c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05342891289403ab5367605a8b40ab987958486113225b41320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09847519b73387b648a316a06baa2049727614a95631225021430, (packedPaletteRows 10 0x2690134404a104d0222601128089013c481e2117090)) [(0xa59749282958360a187b6ab17a6065748b68a1973b01223175920, (packedPaletteRows 14 0x1320158204a802d02168049300b9012450122209108488144301a1217042)), (0x71632034948a9b76b6a886704650798343487a29582a112014360, (packedPaletteRows 10 0x1f04174201a020d00a65015240289054140e0857024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x468571a1b72304853863259a75564776ab854ba002113237810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039715a45162436aa8b670488b948706a746a3b26823112027310, (packedPaletteRows 11 0x4e802f020b48059404c9026405711058602c24120497014)) [(0x96ba7648276815ba45073a82593180765315726bab23412013640, (packedPaletteRows 10 0x2740139000c084e00ae500720278903c42020a11042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x296163536b8ba15ba1809425ab41896a72465a4050332820631, color 0x5168a3996224568453082597a87a6b86531b4a9023114043620, exclude, exclude, exclude, color 0x42a68b217335869508164795803719394876297052174142350, exclude, exclude, exclude, color 0x08765b6a579046a25139aa94749b5094a572b48121342021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0387b627474b8598a3562089a9418706442139676453112012350, (packedPaletteRows 9 0x138203a204480ae2417110a8845c412e2053024)) [(0x8297b4a5303a79394545726b59a183470731296a6462116012350, (packedPaletteRows 14 0x2340118208c084600aa9005408b98004502e2417108b8825c40921209012)), (0x02b548a73934053957574b9a892183740731a9626462116012350, (packedPaletteRows 9 0x17a00aa405ca026480f20258882442122053044))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x91340929b38766b58846746578a9408675342b5523112042310, exclude, color 0xa9b6045743764b270a94546531807615796a257239112019340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x57327801a9659467a85242981a4605847364175a4a01263831520,
    color 0x485032a319872403681470569483769a856a7984a012125675310,
    color 0x0517598a3469474961378056635a2408924786a18a13221023450,
    color 0x246504a37960198489373870a2659a06749724569511312826430,
    color 0x01237836892759a695745960a8a49a067468a7326423118012350,
    color 0x4230509a6a88076438747a68515547a60a7865939611223135420,
    color 0x483a75141459702a3a288a9476950684729587366002113935210,
    color 0x07a3692a2954180654938675a67538760845739a6711224043120,
    color 0x4387939024a04786a2602a355740568479a15864a711213653920,
    color 0x49a72379a2603567586a301894741650847985a68611223041a20,
    color 0x8106743834a965278552a194a696508479524a764a01332721830,
    color 0x78a50459649827631790315a526a780463947a682612123035410,
    color 0xa690411894057a7638382059975056847854693a5722113a32410,
    color 0x023495a6258a82764a685932a0894640978673547813115013620,
    color 0x342910a46184856985377a9250a59574656278a39702113632410,
    color 0x5367462929a74105a96890537a50876513174a968a14223013420,
    color 0x9a57689487a34106a352014518a06574846187937421263038920,
    color 0x7a5423988670596454a0359762a47086139417269612123013450,
    color 0x389014a773859686252a1654a5356084742768a96501732421830,
    color 0xa62809546579246541702a5189738607441378699712331038650,
    color 0x05a79584353906386496785449718379073146826422116012350,
    color 0x9537803274601568648a2674394a756947029578a812318012530,
    color 0x2a95173481749a0556824896a590658476478a257832113063210,
    color 0x34977a684716150a540581975a982596a269a384a813224023610,
    color 0x3978141799638aa7862547805a2853749432a9566402116052310,
    color 0x2370a89634869536750854a7a4681304917942366452117012350,
    color 0x47107691502a8328456a897456489a53079a8362a634112029310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2180] treecertify2120_2180 (by decide +kernel)

private def treecertify2120_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0253776a57691b8a8493a3b068416408759ba9584812312092730, (packedPaletteRows 8 0x2a8015008e500f12018425405258416c04)) [(0x02567a39b417a4651465870998436189074493855813225073620, (packedPaletteRows 14 0xaa005480a98034a01a4055120a88854422a20970c0b8423c10ad8416c04)), (0x015a72948b552974647a78b0ba836407859938a44812331031520, (packedPaletteRows 12 0xad000d201a8403410298054a016280512028842c109e024cc04))] [exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0256743aba2749184b76ba46761048593956418513213053720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5207983738961647a3a748b44610a798a658918012312452630, exclude, exclude, exclude, color 0x14a52383698ab4046895916b5a7641589245a68002332152031, color 0x064782378997a06354669a85a159348b2a813b8142312012460, exclude, exclude, color 0x1846765527386a93425176938049a1733a84997024502102861, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5432691319830947b8670568a8262359779b58648b02114752310, (packedPaletteRows 16 0x4e002e081f00494804a1055020a405712098884c421a1087042b8121b080d8054a02)) [(0x87a45197a4653a48976805676853296582618a94b901221021370, (packedPaletteRows 11 0x26801e900f40858601c21020a0b042381253082d8046a02)), (0x397b45326ba209487a280567a491a73b88513a644b02115815320, (packedPaletteRows 16 0x9e001e0823004d4809a104d04268093402b98034a02e48172027890342119840ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x426585a9860746b8749a3757983b48699a73665101221031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025b71859b269a7841860b5a6763450893476a15a821331035720, (packedPaletteRows 14 0x2f40054404a1015040a811730099405c809a180f08478124404918048a02)) [(0x0a597628896462a52b3170b847630485954739181812341037520, (packedPaletteRows 17 0x15c009d005520128815420aa0855022a809540299202c809a220d10858813c21118054a02)), (0x04597a7686413b956938407ab562074892418567b831221027530, (packedPaletteRows 15 0x4e80128409408a9804ca0264043140a88854412a20510c058125b012d8054a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x021a5b4789b380a958a46538795ba017a485b56734221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1537843554a16b8a7538936329a87128604797b060224120651, exclude, exclude, exclude, exclude],
    shareMany (0x024b8759a7896a347384416859a183057693a2576562152012340, (packedPaletteRows 12 0xb9805ca02e481110888814c302a109304218125b402d8416c04)) [(0x91785a4965a0347b34ab4906786b0237a6526157a631221021340, (packedPaletteRows 11 0x2e40270413804ba022cc01a501124058902c422e028ec20)), (0x92557a3848a06493b495a40b8a4301b5a79172566b32112012340, (packedPaletteRows 8 0x7c805d081e600f14078883c420e0495012))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5976382946ba2632645548b7731094b613ab7b9042115017320, exclude, exclude, exclude, color 0x0457614a655b1841489630989772905827b6498331226023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa45268b650279837a2594697a1630a5b88b1653a7832114014320, (packedPaletteRows 11 0x2700129009402b94044809a240d108b8600414158416c02)) [(0x982b011946374b34b926584565b473069a5768247637112025310, (packedPaletteRows 16 0x8e004e00a290114208a0445012a8055202088854409a180b084a8215404898414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x627a11573907a89b55086ba9b638a7783925490032112862310, exclude, exclude, exclude, color 0x43aa792bb9375435087b91831470961b539a409201825851320, exclude, color 0x9370178548ab4a94b5059a20579b388526437ab131224027310, exclude, exclude, exclude, exclude, color 0x28a3417993854592a1a4568569a017639587270076142126340, exclude, color 0x68146b357163719047889a297580b6942683575531224024310, exclude, color 0x7443658364a56b30587a1613054986687b154b5201227871320, exclude, exclude, exclude, exclude],
    shareMany (0x039725a845b765488479a270b8616407958563a96813213013520, (packedPaletteRows 9 0x13a00ba0414c0125005120b8840c111e0855014)) [(0x082735487b959674a462b5a04a916208a799a6826813213013750, (packedPaletteRows 15 0x56080ea00f4808a10450422810528059205c440e204b0c0b8280c112e0297012)), (0x02873596ab27a9866452480594a163480795b74ab813215013620, (packedPaletteRows 12 0x7a2035080a8207300a94044808e2107102786054211e0a03044))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0237639b5880a847a460b5b8150479689b24aa8712312412730, exclude, exclude, exclude, exclude, color 0x54720a61759427684210581a94658079793b668312331095720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5937b324b72940a368a0756ba8169378651a9748902115615320, (packedPaletteRows 5 0xf9004a4015101e2109084)) [(0x4728854738b925345a620567b9a1056786713ba4ab32114018320, (packedPaletteRows 13 0x98206c013d201e811324069014c5022211110298600414260893042)), (0xa49773ba3ab6509816780657b842641385826134840122512a370, (packedPaletteRows 10 0x27400b8023a402510128407280990104441e210d0c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x82473a8a76149053659065798793785a93b6479601225148320, exclude, exclude, color 0x037a8a44712680a986179a968967a0972634856143123023410, exclude, exclude, exclude, exclude, color 0x5a706475328496a48057698a156078861937478232114015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78952034a2b398b6b96a8046708469a7b13b6a595614221014320, (packedPaletteRows 11 0x3e801f00514808a044500aa500724038601c11060843012)) [(0x09b71456a1564a7b8a27803ab453078b678643255623112023410, (packedPaletteRows 12 0xbd004d402690134409a084d02268093402b9013430121089024)), (0x4163806573bb782a39047628aa89460b597b43585652117014320, (packedPaletteRows 13 0x158049c01150206808340269015c5022241705098211c092a0293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2596a3b980758317368296465384169b0738b2416b05142142350, (packedPaletteRows 14 0x2740174805a1054c002480f202a8a054482a2215108a8823c40ae180f012)) [(0x5289b1a347438964a3057698a36147098176a9544a01225751320, (packedPaletteRows 16 0x8d002e080f00854809a045cc0225011202b8a034482e2217108b8825c40aa1815084)), (0x96b51737459836743b08244562345809787134b9ab01261291360, (packedPaletteRows 9 0x13a008c015ca022204b0c028422c14160845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5806a73284394267386a542a9179083469613587a902115715320,
    color 0x73650082946a9865895460a79a73850a425741394a12132132860,
    color 0x0617528914654a59874a60a749730564834285978612332032910,
    color 0x02a58496a7975304974883a936549175830384a7651122a031420,
    color 0x4739a9141868430565a30567598063a483728564a822117072310,
    color 0x6940932728a8069357364a87538709a157568419a011224154320,
    color 0x593164738a9a47263829684566085391a27158397902142015340,
    color 0x03984a4645a2a908865197a85762895a092753486513123023410,
    color 0x0157679396538a89a527a05463a804679a3291766441241021350,
    color 0x07a54352546237898429680496a179630a58176aa632114015320,
    color 0x3678541943a9a895a30467a872650937879238658a11224024310,
    color 0x94a7136a15092785796508798203584a7a6857340832116246310,
    color 0x01483586a47683693772a09a635907a46a7831545621251041320,
    color 0x382596a4a97748265728630a8670a754968463574912113013520,
    color 0x54764832895a2396238a056797590a5683a697846712114014320,
    color 0x7984467a6375a918a359083659820a46725468393a11223027410,
    color 0x0397347889375a2628a950a266510793a1985a375642114014320,
    color 0x643820a952709a54549781786a137986089513744713224013520,
    color 0x6335492a264653a8975708846048397567a581949711221084320,
    color 0x755a04296872654967981a2a8369540876137a95a812331031620,
    color 0x572613758835706a9896a13851829a65343a7698a904204124701,
    color 0x308725499257806a54a1068167aa65019849a3574813223173520,
    color 0x3663204897a4a258a429057659a13506819876348a72114017320,
    color 0x40073594736218655a870968756a890749465271a812331214530,
    color 0x4a90323640164976895087a962970534663275848412518572310,
    color 0x8697424a502768287365a9a95193065a875168345a32114014320,
    color 0x9719353a607a29a86784057864098763a5614a396521421041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2192] treecertify2120_2192 (by decide +kernel)

private def treecertify2120_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0258a474963987546316708a9a53719a084b8a497831226061320, (packedPaletteRows 12 0x2a8015202e8057202a8900c241a084b024b8095b0815820ac04)) [(0x0a5258a144960b7429863297b1497b3a1503798a6831218073520, (packedPaletteRows 15 0x5700270095440aa10550216600924058a05c4222120905048222410998216c04)), (0x09572a8b264905a47916347a4878715a3b0564793831226061520, (packedPaletteRows 14 0x2780158209a404d0226808b202b8600c2422109104488124405158416c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x57062a298a7641487365810a437361594695a98031228153720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba5358472973b9583472894a017b903857683155612412012340, (packedPaletteRows 12 0xad005d202e84174106a0154c012500f24069013410a6048d012)) [(0x02139b74569a7543673a3816707a3801b59b9a655641226021430, (packedPaletteRows 13 0x540249405c80a62813120988444412a1811084a8284411220497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29408219430384258b9706578b30b94865ab4a4113625651320, exclude, exclude, exclude, color 0x52368b981a05794b36573268a673b8a06b935ab192182072910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013375a59695a4b4736781930b20165a6248556841229021430, exclude, exclude, color 0x05771868439a72679942650465a016371862a8a353112025340, exclude, color 0x06878523384a7a67824a06b4567b104894567571321120423a0, exclude, exclude, exclude, exclude],
    shareMany (0x518727443a975a08a4b96b1494306382975b95323801231251740, (packedPaletteRows 10 0x170411202289034441e180d09068283c10aa048d012)) [(0x42b79548b1a0697465981358a86384075ba7a53b5a01221321490, (packedPaletteRows 12 0x4c101e010a8085402b98044a002481311098841c210e048f012)), (0x07954b8379a85b3668471059a152489105ab26a75631227021430, (packedPaletteRows 15 0x4e801e880d420aa0424c00e501320248a034482a21110c0882844109a0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5607b443257430884a32a1ba58637ab89786338102162162740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x750865931349a86a42a764563a75802494785a8013291215360, exclude, exclude, exclude, exclude],
    shareMany (0x0567a292471814067636945a4a515679b40b45389831223035120, (packedPaletteRows 12 0x8a205d00aa6011240690144502a241510488604411060497012)) [(0x07b784394566140839a63572567458619a0295781821312025430, (packedPaletteRows 17 0x17a009c4056042a820f40489804ca02e481720288905444222113090a8283410920495012)), (0x04975383471164756a250968b56a6149057896247821332a29130, (packedPaletteRows 9 0x1a00ac02250222804b300b88454212a0895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb73592427586038697025b69465103694b7a18746943112012350, (packedPaletteRows 12 0xbd0046081e811540299805480a2241310858605410a20495012)) [(0x0547896a8265ab64831570349a5763420a934a78b812321071650, (packedPaletteRows 11 0x151016840928039014450062211108888254241e0483012)), (0x735629a936a478a9580a76b94651b80a37584952b523112012360, (packedPaletteRows 11 0x3e800302074201a022ca022404910868604c21020a11012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x067146a5572348556208a7b8857940a3ba38798412312036410, exclude, exclude, exclude, exclude, exclude, color 0x04756216a7589845963806177580a1643486798231213043520, exclude, exclude, color 0xa386642590782975048a64650589b3679758276134112024310, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3248779a1853648949a3516a63590746a58a86575601221021430,
    color 0x0684784353a7580994a63a9786215279a80a29455611326021430,
    color 0x04528a373659830174987a945141625a730374a56981219025380,
    color 0x3857023462a08798464760356a909154678a76495411223983120,
    color 0x36276151973a397295a3204968456a845675986a87041120a4310,
    color 0x0216567379a7a931a379894520598305647483565612412042310,
    color 0x5200819134a4570674967623684967358a03a69889a2112372510,
    color 0x586900872a664759a5042681a9418375049374a54921332138760,
    color 0x53008232357a9894671685a7a48679a138087a647941225165320,
    color 0x5208680437639a78846a0753947a99614203836aa912125415670,
    color 0x0258694436a10594a876859a57a1743862083794a931219027350,
    color 0x629774a865098443a68510373790a537694a85399011228351620,
    color 0x01583936584651349a46207368427a94058572a9a971213027560,
    color 0x96a545831246790a8a9307319828a50a982466547812321061530,
    color 0x0578263639554691342596847083770438247283a911219087560,
    color 0x0568975436a193677413578014426485093824a9a931221028670,
    color 0x058743613a998457746880466793647502959237a921251021380,
    color 0x736805934879457264897350a98402198565a4612512123063470,
    color 0x04973768531a09629a285947a6449a576107245a5611332024130,
    color 0x0498a74378350437594a685978525936780523a76911221021340,
    color 0x843976a9852603a238206a5945605794a689a4877613112024310,
    color 0x18847259a766430832a459684245639576a29a57a503112019340,
    color 0x158a3a9643729485a87425879864967105a745a65601332021430,
    color 0x608759074a2024894a9672511573584179043958a821336136420,
    color 0x20677a09556418a4758643209183584796a458a90812312362510,
    color 0x692381725806493479935a87a8748a53160547367a01229165420,
    color 0x591738714097832a596840524657084653992847a436112026310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2306] treecertify2120_2306 (by decide +kernel)

private def treecertify2120_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x53b67248745057b9b49a29736846918245ba15349820113012570, (packedPaletteRows 14 0xf80074803a1055009a601128069203c481e2101050a8215404a99014c10)) [(0x213989337650586a78ab4582b75baa79b36b273a6460112012350, (packedPaletteRows 13 0x58804a080d0106805324048882c4222204909008282405120254c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x42683a6ab7a5376573403718b71884659458a6511022a021430, exclude, color 0x7a93420b8708568b7503a96b49063794873419a161225163720, exclude, exclude, exclude, exclude, color 0x315587a6749656735402b839b67698b58497628024113034710, exclude, exclude, exclude, exclude, exclude, color 0x6a3476539778a31846a084169523a67592847a7150224025310, exclude, exclude, color 0x2996827356759187b0b4986463814297a278156340135014230, exclude, color 0x4a576b74046b9a789296a387b8192a478147b98320113013460, exclude, exclude, exclude, exclude],
    shareMany (0x24aa917170354675b8582649b8a3928a78b5937a6430114052310, (packedPaletteRows 13 0xf8202c01250812805524089014c4826210105038122c0519840cc02)) [(0x39762a4430876b8a47b9236a5b97194b81465837a820113019420, (packedPaletteRows 14 0xf04178105a044d008a2805120b88814421e1081050b8092b0815820cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5367495a04615948685abab36249a32914ba68b130221023450, color 0xa35951740ab7ba8086359b9a826794247b98149130221825730, color 0x426a58785a972823a987250b1639a8517b56365110367031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa24936935b863a5051876b8a8594b248b32a956120146042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa94202364853486978698754b0b7a2a37b9198565635116012340, (packedPaletteRows 9 0x15a00ac4056082b021340878905c420a1085014)) [(0x815734a9b386a472b482027ba84657b53a6a98b42a50112065310, (packedPaletteRows 13 0x138801a800d200e600d24038901c40a61813090784204141a084f024)), (0x4a9a784835609754657a174396b3956783a256383610221021540, (packedPaletteRows 13 0x13a008c4026082a9015440aa0444a026404311078843c40861201050))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3156ba67593baa5790a97254658ab9369467b7b220112016350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3450432968b56745396795887591304616872346428112012350, (packedPaletteRows 14 0x2b4015880ac105600ae8817240b8a004442e180f090b8284c112e084f014)) [(0x814236923870564b65b79857792a29386b7385925640115012340, (packedPaletteRows 15 0x5e009e81034041a011cc012501720238905c40aa1081050a82254092a0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x46791a1a32345078659074892759a697a3465a8523114062310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8b246b9241ba86493860a797a6389ab7a895415617221013420, (packedPaletteRows 7 0x1e0426810f20238881c24120487012)) [(0x38a7236657b9547a450a64317ab124b655841a6bb410223013870, (packedPaletteRows 14 0x1b10078028a80452022881140499202c80a6280510298600414260893042)), (0x328b186697ab97a1450753b89a77b85695839b6aa510223023610, (packedPaletteRows 11 0x1e201a90054042a010cc016404912018880c42020a09024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x425a361349a38759808b4797899b728972b1565110234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86354a6307834912a1759458a8763437a462874120162025310, exclude, exclude, exclude, exclude, color 0xa6887993a709524767386265456819398147556140123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7953189b437609a9632057648a404357845372896426112052310, (packedPaletteRows 10 0x2b04035009a044d012e5015120b8605c242e1095024)) [(0x8257674963b9a5a69b09a27646515a73b721b945b530112012360, (packedPaletteRows 10 0x2340118208c08460092810724038a04c21020a07042)), (0xa8953964715873673509415a5a82760837324a98b814221024750, (packedPaletteRows 9 0x15a006c1006041a8407300994004440e2103042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x45a84274267a8b2960627599a537b5417354865110336031420, exclude, exclude, exclude, exclude, color 0x67739654245769518836470b8545986183295a4120123013970, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x79256243397a387465898652456a1593713a78598a00142012340,
    color 0x9235a8535790879a4897a26485746146716a82396430112012350,
    color 0x89a7135464a03918431950766782694a85923a74a410225825310,
    color 0x97603284a2807584514193765473a4895673594aa510226163820,
    color 0x4a158843947893a69357063957765278461726586510229021430,
    color 0x2138543782435a69497a0a675899a3784a6879426450112012350,
    color 0x236102567a340678948181595468795647954832a503172942310,
    color 0x321549a68514678a540a36759a77849618679314a710223023850,
    color 0x7163539234794559a2a02796456986a35687a52482041120a7310,
    color 0x71385498a240567946a325986a97aa63894286476430112012350,
    color 0x67a895a396783aa29725018454683571a13258974700162125360,
    color 0x015998334374a6a8945760a982673906846a8752642211a052310,
    color 0x7198582360a7353a69254a79586a79846932a7486440112012350,
    color 0xa334275482650197975601935864a763a14574368610229a14720,
    color 0xa77503a362898465586929574a845734043a28766412116012350,
    color 0x38a56439732876057a59509a64501836719678a24622114012350,
    color 0x766a139947354086a32497124563a5716289753a8500152129340,
    color 0x2648a29398764a72540398a55a687496174315869710123013420,
    color 0x02561987a19a76257a68504946598506787a3652a933112028310,
    color 0x9a35a94370687547366158437452764a954261978610221021a30,
    color 0x726a528738379656879562a0456145a983498a57a003142142360,
    color 0xa56798a53193984684650641a77362745a9247a34810221021560,
    color 0x98a52076238870493428a95645671a5641a63527560311241a380,
    color 0x36a8297942670915450356786a38734615983a644510225183920,
    color 0x73a7083948497668a490218335646702a24169575615251021430,
    color 0x29783426797a4337560649858a513a642a3142876450119012350,
    color 0x67178941a0a356264a52947845676593a8a25346a530112027310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2308] treecertify2120_2308 (by decide +kernel)

private def treecertify2120_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x482607b37b8a4726189ab6502a8705948b1916b85653123013420, (packedPaletteRows 12 0x4c101d202a48150c0a828541126084f024780a4c04899012c20)) [(0xb475316148793486796b253a8a9062457a9695b4a820113025610, (packedPaletteRows 11 0x5f002f10178044a10250226480712038814c300a0a01044)), (0x463a82437460873518572789b96701924b69ab615625135012430, (packedPaletteRows 12 0x4c1035082e8111300a940549002281110888824440820a16c80))] [color 0x01a48b23a76437b37569380b6a806a477b28656245115012430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04b87a383b69a05a9743698215a294509562a56141326021430, color 0x324541b673a367578ba5898602a38b6786524651a0124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96a523684b8746a498752a37508195364162475345301120126a0, (packedPaletteRows 14 0x270057440b9205c502a24170c078485c14020897042780a5b082d8084c02)) [(0x8b45236960a784a6893259795691a854713547684a20113013620, (packedPaletteRows 16 0xbe005d402e9017440ba105d041e8117404ba0114500a2405108384804111d840ac02)), (0x423b38567014a8a54989571567a6b498098a74565691223023410, (packedPaletteRows 12 0x7c0215010a8057240b90104501e208710268603c092d8406c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x92348b6a01947ba975483759805647317ba89ab150223835120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4931ba0b6581847a21986965829a3b275983456320154042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67582978a2105ab795363b98b811768b9a546537a910223031620, (packedPaletteRows 10 0x1b100f4207a042ca012404910208222410860289012)) [(0x52b7759139894a35846a68a73a606347892a28634810251021950, (packedPaletteRows 13 0x17a007a8015082e6017280b9205c809e240f10878810c24020893042)), (0x693513973a6078648754a8194b52407856357834b810221421790, (packedPaletteRows 8 0x9a404d08268105404092054142a028b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0474863b7a6ab04973a3567215ab9240a145b56121326021430, exclude, color 0xa3210649b6a874829918068a807b46a2798b656143273023410, exclude, color 0x4a8664638b095743ab812a695a53984b52938b9210291051460, exclude, exclude, color 0x85963514922b823ba7863a6b6579b480376544b012713076520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x860379194b7a4082514654655628a37ba26b7ba031281526340, exclude, color 0x41a795328676a97188a79672096a5841a945656230123013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x862379447a60295b125a3b5aa32b63791957a3465640175013420, (packedPaletteRows 13 0x11a008c40460823004d4401a1035020a500f108b88204112e0493012)) [(0x0246a92b75336b085873786a9a4182964821a6796435117012350, (packedPaletteRows 12 0xbc405d200a820540849402490124055120a8825c242e1087042)), (0xa154723324a9578b659ab854465098a47287b43a8b30112012350, (packedPaletteRows 13 0xd820ba080d00a6480d12078844c30260a01044982134092e0285012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x815927a362705869a89ba1465b7935a6871869356a30221017320, (packedPaletteRows 11 0x2e802310178044a041ca0122117104b84204112e048f012)) [(0x43891a4a86174a6b2b9831b590b28495a659238b5610263023410, (packedPaletteRows 12 0xac4026009e881740879203c5006210f0c098483c1402088f042)), (0x2b79a151ba4926378b579a4560a845b96374a9526560112024310, (packedPaletteRows 10 0xf0053440ba085d020e804f300390144482a2101044))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x247a358163a79b49431a56a8042976ab7542656180321021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90ab89746789a3b37513756ab246350983a2816b5810221421970, (packedPaletteRows 9 0x13802ba1054a00e405112068842430121217024)) [(0x6418253540976389a4b798a3874018563378b9419a10229671420, (packedPaletteRows 10 0xf0045500ba082ca002481510858485c141e0497014)), (0x56377242814689b47a8b3aa3b06a37b8493851764810221063720, (packedPaletteRows 11 0x2e081700938026a10350226805320298810c14020893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9b432156058645b898a53a948379a43a4987274120112032b50, exclude, exclude, exclude, color 0x849473760978357b93685a86ba96846928b41b6210221041970, exclude, exclude, color 0x52375876a43843967a5a86064387594365a8198110221046320, exclude, exclude, exclude, color 0x36622a07963784b19b8b8394018563a9b17468b410227391420, exclude, color 0x8394a89409653a7b3567863b395764165724374210221061980, exclude, exclude, exclude, color 0x86a1b7a48069b73087a46a304687ab72a38b656234112024310, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7289484356a83697a19564456037a95683a157896510221014320,
    color 0x421580797a495248796aa860891035a493a478656512336031420,
    color 0xa743521472a487a356a3566980365498781367549810221061320,
    color 0x57340243925076681a9568a898490a57336a85470a11221673420,
    color 0x24a79358173a2894976831a565a049756a858a795610321021430,
    color 0x04982272635563a978a6a748958718042138a9766435116012350,
    color 0x31568948a25037a494a778656a7459682427a6835620113032410,
    color 0x763984386240a587a817a9456a41953783591a245220162014360,
    color 0x72a361a1387389a27989a645609486a3598653276550112024310,
    color 0x206919a75a6574389387824a45668349017a4829a730152126350,
    color 0x32586a4843a479a718967a7850a79684141973685610223013420,
    color 0x8614a45637298449a7357128102965a84537a9689710523023610,
    color 0x23476732807a5969138a14a97958a637248532675610154042310,
    color 0x733562426585817a987389344a90148795a47536a910226016720,
    color 0x2a6589aa943038473867726945673869a93712a85610142012340,
    color 0x394a27868a2a4539745952375018456a9853961a9610213018420,
    color 0x738034a26795849a941847465189036a5a5216396902162512340,
    color 0x756a83456a8267a4453715a8602417968432178a9810123023450,
    color 0x97361392584a69834a72a8465a058176958972316a04152172340,
    color 0x27637484782493598a936546506935a78385967aa510112026710,
    color 0x64873a8253945695375a1845619683047238a1747002162142350,
    color 0x753721a932883674a46849a55a906437958854a36810221051720,
    color 0x2839437867a69804936a1a57546583a197a16938a702142012340,
    color 0x83753212469076814669355a996178a544758a91a810223053720,
    color 0x2367418940893758a976a5356a97564288a457619510231021430,
    color 0x93376854aa59867a640a74289182097366718a355642115012340,
    color 0x78294932a68104a465837935607438a1549a3871561a229013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2320] treecertify2120_2320 (by decide +kernel)

private def treecertify2120_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x923b5b9879a782a44508476b3a8ab1350691749a6452114013520, (packedPaletteRows 14 0x302158042a4015040a811128079202c50022211084782254090d9006c10)) [(0x025a18b94168b4757a57308a49a36792084b45296832115039210, (packedPaletteRows 9 0x138809940449012210704488211c092e024cc04)), (0xa28b73a8342598b74507b4923a89b15a068179436452114013520, (packedPaletteRows 12 0xc084e010a810f300b94004441e210f10458604c0919900cc10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4376a58862b4a07b809345a708163b751645775232114013620, exclude, color 0x025736aa796b103838a974159384ba70a9786561b1226024310, exclude, color 0x295508b614a4b656874259087440b7a896a9808173112627350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015892a5a49168a7273560b6436401a59748635a6831247073120, (packedPaletteRows 11 0x5d0206805130098844c4092180509078215b042d8096c02)) [(0xb273149a6985078b09185a45650378694789b5266543172024310, (packedPaletteRows 14 0xb8017810bc0255200a840541019801c900e40530c0a8422c09298094c02)), (0x025a13b81562a469468057b743748205994a57837832116063210, (packedPaletteRows 10 0x2700574082a014c8096281310298215b042d8094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x72381a931938aab24b84655084b63a985a34664056112025310, exclude, exclude, exclude, exclude, color 0x510724b74609aa536479b9ba7932ba64a5b3228023116367510, exclude, color 0xa72348910367b8b867245657803964269758a65143152024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063787514567890ab4463a815a9259674809a465a813221025730, (packedPaletteRows 11 0x35081a810540489801ca00e481110888813c10ae0493012)) [(0x072793b342584a076b15a49ba585697a240b4a984812331015230, (packedPaletteRows 12 0x8a2035081e820f408998044900a405310858824430060a11044)), (0x074734b94a262a0758150968a9826b789a489ab7b812331614230, (packedPaletteRows 11 0x6802710018043a802d081e810920268a00c141a084b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x529a410234a638b7a3452908b9806547b574807193112852630, exclude, exclude, exclude, exclude, exclude, color 0x05262b84a949a57b874239641579604a35ab9a8613213016520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa542808bb0814870743a2769405637b8374566b12531237a510, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a7078b53272b4a452065986b913806789146535642115013420, (packedPaletteRows 12 0x3d005e202300534409a104500aa601520278605c242e108f042)) [(0x51a4376689574902450634b886b9875622387569ba02113213740, (packedPaletteRows 8 0x5c080d00aa6015280a9205480a62093024)), (0x537868027650962145a67b3892a178564834a571ba01423143520, (packedPaletteRows 8 0x2c401d402a820d10868815424020a15014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7638b7167523094a2549845694351782945b15a003162127360, color 0x6294171763859890875244565087b9794b826a5332112046310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01254a738767285494802665ba486507bb7643a55632113013420, (packedPaletteRows 13 0x15804bc014d08068083402b90144442a108f050b8214c092a0291012)) [(0x8317215a64896b05b97b1845605783469698a4755b23142092310, (packedPaletteRows 16 0xac4006012a9007440ba101d00a6480d20278881440aa180f090a8425c0902028d012)), (0x07b78341389451b7a490a869128a740933428a975615225023410, (packedPaletteRows 7 0x5e801e840d408b9401c80a6220d108))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085746aa817492943528606a17690458a2456389b812312076410, (packedPaletteRows 8 0x3a08450216600b280a8601c241e0487014)) [(0x0a278747a431689615406965a56894072b4265733813283025710, (packedPaletteRows 13 0x17802aa204d082a8215404aa015c8086221110888812c212e0857012)), (0x05b72919aa340b7b8564794a8164a3790348965a6813225051320, (packedPaletteRows 8 0xbd00154016841730039014424220a03014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0b472628581097a859473a7864378094537ab38113225054120, exclude, exclude, color 0x05a7313896784756890986167048a2642975128412335051430, exclude, color 0x08716496405596529b8b5846358ba034b5a61a8212331031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4238535918471a7976986aa7890a465876794a835601223023410,
    color 0xa240639783586a099870524157450874662a95484711332162a30,
    color 0x048896512a693024715078a943420978657639a42613125785310,
    color 0x387094365640879a74193569a284596705a27846a011223523810,
    color 0xa28060885a254a7146941570754309642787346a6912331738250,
    color 0x924388a76390a26845506927a9337a46885167936712115053420,
    color 0x813474aa965629739a267580504897a61759864a5a32132018430,
    color 0x413956439522768a8972857a9a0857469684739a5602113013420,
    color 0xa1789479836a37287025464563568a4795694a286403112025310,
    color 0x0626394a5372a5018497856475659174860478624811332027130,
    color 0x46978399a83576a408761931525a07493732548a5611226023410,
    color 0x02497a886174654965109a8539a354078a7854935631226023410,
    color 0x074763952295a7689320a88a9a518409718397455642113013420,
    color 0x06249466758523094a853a27397a8734690375467a12115018420,
    color 0x769839585170817a45103a96a76a0356853a68976421224023510,
    color 0x925429863a771a0245a04715a057394681a865938731821043920,
    color 0x7549038389752674a469282658476591093814a76a12153013420,
    color 0x056958a7841827164170a9a6434a7905897346a22612332034510,
    color 0x285a837a3296274537a05469a7045896114786a99601523143820,
    color 0x2005a49377326556349560928697048a2485639a8617113a24710,
    color 0x53308924a79546a8172a5045668731a492a671348609162172350,
    color 0x2057730348649a6164857a20a61065478a1a48269812332157430,
    color 0x388696a63922790445a723587a41785641a478695902113013620,
    color 0x391681a9a532a798a786144657540639a68247595403152026310,
    color 0x206736034459128795a46779aa647981054829a10812335156230,
    color 0x63156371849a058a70839297808294765a5497865624113023410,
    color 0x84187451aa5903977095826a4083a9754374598a5623112024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2336] treecertify2120_2336 (by decide +kernel)

private def treecertify2120_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x048a539b78a796033854637295268164870917a85624115012430, (packedPaletteRows 15 0x56402f1015500ba4025102e500f240a89054442a2115104b86034242e108d012)) [(0x0689487752bb93584953284096a7612608731a755632115012340, (packedPaletteRows 13 0xf880ba2035082a810d40299805c5026211310498815c142e0897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08254767823a695485330a8936a8407616a7256724115012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b475aa4b83a9677543926089b18602497619ba5632115012430, (packedPaletteRows 10 0x2b100f4202a0424c00e481110848811c30261215084)) [(0x07b473623486592a859a3b70ab918a05749915ba5624113013420, (packedPaletteRows 12 0x6a203d081e810f4022940245022240d0c0682834111a0847012)), (0x03a27b882971a504758496ab659486a5917b2578561433b012430, (packedPaletteRows 13 0x18043a801d201e840940429800c900a220510828824430060853012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8483a7342285b6356a72b09b71b60a378b16a45627114014320, (packedPaletteRows 5 0x99009a0444a026210f0c0)) [(0x0a82a93b4291b547486730a897b3947805b78591561b221013420, (packedPaletteRows 12 0x3c0255101a8215408aa0255009a220d090384234141a028d012)), (0x0a8496b78352895637674a209b2157093b8b18755623114014320, (packedPaletteRows 13 0x9900aa405510268115404aa013ca00a480712048815c109a028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x592328a8591b5937a408b2ab477a48b98357136014231014520, exclude, exclude, exclude, color 0x584723736839594604921b98287596a31567836012471012540, exclude, exclude, color 0x02a6ab57735863967b09a947198340758751456413226014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0886a74b16a78496a703b98334ab60787ba4156213221013420, exclude, exclude, exclude, exclude],
    shareMany (0x0b19576873a4066431576491a9b2643a79075a9b4813225025310, (packedPaletteRows 9 0x13900ba205d080a809330089401c30161211084)) [(0x07a1534578ab066457362a45498276934a0b46799813215023710, (packedPaletteRows 13 0x11440ba0154a022480314018845c40a21811050882244108a0497012)), (0x051b57436a6907843a4796a194126a39470729b56813225025310, (packedPaletteRows 14 0x2f20175008a105cc02a4811120b8885c422e20870c048485410a20489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41b0a537583249318a946509085369b1834ab7b626124016320, color 0xa26b40371832585131a699a5536940b8498a5b0026441516320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49b74278a8a703384a0372b563b1028497aa19b85652115012430, (packedPaletteRows 8 0x9a404d0826820d40889201c481a210f102)) [(0x3178427890439b483764b057962a07b3892b93585652115012340, (packedPaletteRows 15 0x56010a90034041a0144c01a2211108a88234242a108d050a82254091a028d012)), (0x91576658434702873420657bb7806ba38544ab58a423112016370, (packedPaletteRows 8 0x9c4046082702138041a020d008e2805012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x016a533b9088495485927a47278394a09785b56723115042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1853206a97264785a8943a5873949173a56673195604218013420,
    color 0x435a79137460a46963759a805386a024786298575611225021430,
    color 0x4288361a5379a5846a9475065790247a35876524a913126027310,
    color 0xa547316997896a97a80814354872630a849625478513225023610,
    color 0x0254a3731757895494686810928a65694a027465a912331021430,
    color 0x63554767324247a587a34098639829186521698aa802113019570,
    color 0xa8420a5413731689786996745050593a7285274a6913214025310,
    color 0xa865436379404792785a37656a7102856949158a4522113013870,
    color 0x732684a83514690749091365a87907542682a6875615123023410,
    color 0x3a654161524576783940927368a297584a6947a88702113032510,
    color 0x4982068a3277a8895407a396315713940a864791561a226013420,
    color 0x4297a452583a04978305a986a783016a752162575663119012340,
    color 0x314522837078a579539780a4896a06793826a8955642115012340,
    color 0x596315946319a7052a4707689287aa02674914657812335021430,
    color 0x86609151374347859537a0936245a768045584977422113026810,
    color 0x48a276839240a597654a73905859054a6818734a5611223013420,
    color 0x0729253698a398a473648037a3645a870128275a5614159012430,
    color 0x298052a38454598264a437907a69083a751579a86713124013520,
    color 0x47a0396384797a8964923850652701598a618a675625113013420,
    color 0xa364753670458379a138904187a20695a875269a9411224026530,
    color 0x56a348739458267485281a49398124607a3679a59a00165210782,
    color 0x137382965434560794a52784a986a972386a76855602115012340,
    color 0x3792358a84686a42429a27956a974105968186735605113013420,
    color 0x198408a673974628a50357293299863407aa76585624115013420,
    color 0x49353843771604a869075a688a720765943621399615221025480,
    color 0x25348a836482a767928a7526967731649801a3595604115013420,
    color 0xa096367a54578298451a9780372708439a581a635624126013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2562] treecertify2120_2562 (by decide +kernel)

private def treecertify2120_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x027b5a26746b89a4b936804584617348029583a29813215013760, (packedPaletteRows 13 0x17900ac1015201e600924079015c442e2117104b8810c11120855024)) [(0x045257bb5768a184b63798209811630895aa93566813217093520, (packedPaletteRows 13 0x55004a4025101282094084a0214c02a404512078605c242e108f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0486509ab507634687843592267384b076a82b8112351312650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6177365a5863b792a6594b9898ba735085b73a5023112012760, exclude, exclude, exclude, exclude, exclude, exclude, color 0x968601a64a0283a05891359b2045b98a37456ba124123536410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064372a9a79584a25628b07a83b158096b5184635643117013420, (packedPaletteRows 11 0x56082f004d4807a2035022e4047104284814141e0855024)) [(0x09325678a68a47b843472069a7819205a7219a355634116012340, (packedPaletteRows 11 0x5e082690134209a0414c02e2405108884844211a0857024)), (0x04363722b8569aa83495807bba87a80b617685325624115012340, (packedPaletteRows 13 0x158209c0825101282094081a0134481a211309078223c09260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x826ba47968056784031a5a890347a8375a64b74113225053620, color 0x048935a776b089457271a5339b6495b052a48561a3261021430, exclude, exclude, color 0x3804a6564570865717319748a576b81a25736b6202143132540, exclude, exclude, exclude, color 0x06354aa2b7378a22b70584169860148753ba156134265014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03217a69145708a594683987978436a20b3695275624115023410, (packedPaletteRows 11 0x56082f0047408ba015c80ae204f084682824109e0497012)) [(0x04a37b89316b47758160b8b5a2896a04783265a95614223023410, (packedPaletteRows 6 0x1e840940219201c4406180d090)), (0x0294763a3186b985716087b5a38b9604a734b8595614227023410, (packedPaletteRows 8 0xaa4015010a804324048a00c300e028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4850161ba573869280479749b94078386472597232113054b10, color 0x72887a390a361653b4067b90437b8aa36b48956114226024310, exclude, color 0x79a8344b278064807153a6806974a3634ba9856129162023410, exclude, exclude, exclude, color 0x037115467389578802ba2678b590366289b5756243114042310, exclude, exclude, exclude, exclude, color 0x0985a1a774b189b7015b5932b7504a47853ab56234128023410, exclude, color 0x05566448703369a87597a42859a640a9643529a132113082610, exclude, exclude, exclude, exclude],
    shareMany (0x0b7257b6443a989a168095a64879650b434598175813221017320, (packedPaletteRows 10 0xaa017480ba205d042a811740249201c409a1811024)) [(0x04695788553104a336847976a17269a80249a185b813225026130, (packedPaletteRows 8 0x9c80250212809330069014c48262103084)), (0x913479b8a03a296a745028278a083759bb34957a5625114014320, (packedPaletteRows 8 0x9c0856012f00434041a0134482e084d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x06845a692357429752aa9836405a89547139678113247016320, exclude, color 0x04a683b63841559b9078a5297a40b6b62849a9a113221026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71526a90578b96b7307b8a42a8b6019a56584132b832113052670, (packedPaletteRows 9 0x13820aa40250226240910828821c241a0851024)) [(0x839137ba6b8949560a49256a7b49063a8237a5465625112042310, (packedPaletteRows 15 0x46080302178048c011d200e8413202a8a05c411e180f090784204142e0497014)), (0x09b1951287067438a547294653756849089743ab6823112045310, (packedPaletteRows 13 0x158109a405504268117300b9204480aa221509038221410aa0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x83b2a80245772a9207b599b74710983a597a356141385031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x037548167a67086a49493598a892564702654738a311223025610,
    color 0x2178482390675453a97056a998a940a68a6347826435112012350,
    color 0x45a62875206715871a9364a493580794a71943a89613221043520,
    color 0x579621a526709648078354a574039685a38146598a13221043620,
    color 0x03887a69479248a45965207a2654a186029279685611337021430,
    color 0x7195356a63a7488479682a30942a8956425348674602113072510,
    color 0x083a5762196807492867a293571945a6038479515614253031420,
    color 0x4a9558661237483a7262a98697841906513547689702113035420,
    color 0x785683559467a264041968a2730a2895729786539213124043510,
    color 0x365541618276a89780a9739482975a8647634a954702113035210,
    color 0x02a82479779834a53668195046539806a1775a625613142012340,
    color 0x58a2365a3489172976908247a940756a1385617a6002143143520,
    color 0x3674119406578a472639589a65028496aa5842377802113532410,
    color 0x6902075a246a8938a973845053a9501874a473568711226461920,
    color 0x89613a595587047a49043672a6704a98535742684622113083910,
    color 0xa6923a06947685754637298055087a196813749a0914213513420,
    color 0x385a7968104729963805767641950687a65741384a22113035920,
    color 0x425a0968705a89547831a49a72983576037485296a13124023510,
    color 0x7390867484a6a9453a295865125a4978084923575611263023410,
    color 0x94060a780a34567978316936527945680412987aa513221821430,
    color 0xa9536640674347a930529a9757420a95626348578512113072410,
    color 0x205751086a56379438364a194966789a450a94870813221721530,
    color 0x8351526913470568a74a6379a987a685227549687902113042510,
    color 0xa2914754124a8678695387396853079466784a525603112023410,
    color 0x3046528289107a4357a06489a065473897465981a813221715320,
    color 0x149966a427a82857327890a657583496a873a4655603112023410,
    color 0x937956a74608857608542948a106895a7a9172365624112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2688] treecertify2120_2688 (by decide +kernel)

private def treecertify2120_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8923263b5704585b49067829a5715849a7347635b910216316420, (packedPaletteRows 8 0x8c10352026810712038843c30060881014)) [(0x52489736b346b864b51704a5953a687403bb86a30810221321650, (packedPaletteRows 13 0xb880ac023d200a808f28049014448062211108a8823c30061215024)), (0x9a23987460546a762a5382971686804319a47536ba10215318420, (packedPaletteRows 9 0xb8107a1055020a500712038842c24020a0f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4287885404b53379b6530ba9710b9847a946856113225021430, exclude, exclude, color 0x05772714a6b093b859632a8b438a94576065448129112062530, exclude, exclude, exclude, exclude, color 0x745b653a247ab652073891a9b95a4176376549a012613013520, exclude, color 0x4a5b17293182b97796042679930a571b37465ba012534534120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0263b978b798538459487650b64102b69a5197625632117012340, (packedPaletteRows 14 0x2710158024a0815022a804d280a9011c480e204909048285410a20495012)) [(0x01ab523467830538964578968a2978ba067b83a25624115012340, (packedPaletteRows 12 0x3a100d008a500f240b8905c442e211310478602414260887024)), (0x07a93356b6154a87b6185720b952078594127ab65642336012430, (packedPaletteRows 9 0xf4408a103d0212405314088905c42262043014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x08a47369736a568a33510799b6b098279584656141227021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x267557a20839a730396415a48a6745473596838101923425710, color 0x08475b3850695b3789624a45698b70126389556234112012340, exclude, exclude, exclude, exclude],
    shareMany (0x0341a8712a750365982758b299852a43072895ba5643117042310, (packedPaletteRows 13 0x138046a105d020e8051280a92024809a241710898424c111a0493014)) [(0x019b574a864a0585b937b9a76489a326027364855623115023410, (packedPaletteRows 15 0xd4006900d4408a103ca00a405714088905c422e209710268603c211a0a09024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x08a4b3799178568375079635208b97275893b56141224024310, exclude, exclude, exclude, exclude, color 0x094484ab1b987b58a25a5b3825904a273594856712337032410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0872247615748a58bb6306b8805647476a59856313221013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3697a168aa01b446843159b7928947650592638a0510223423610, (packedPaletteRows 11 0x1e202e810b40299402c809e280f12078882c40aa088b042)) [(0x0a923b78584a96487360a5697157a4098381b6795624113013420, (packedPaletteRows 12 0xbc405d202a8115402994044900a280511028845c302e1217084)), (0x0b9254523697388aa8607b1a73789a014714a8595634225014320, (packedPaletteRows 13 0x15810ba805d200681174047a014ca01a480d140686054141a088d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x068338b57590245237894a92a4786b9b1476a57126113043620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013227459780aba573b7a8435b817aa83754956814229013420, color 0x0965a59258372216a4087937408a5948a639556134281014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x802a5479487379231538605a463795a82378a159ba10241921740, (packedPaletteRows 9 0xd8040a021480aa241511068824c301a088d024)) [(0x529156b405a33496b7a346a7b763459b083ba9710810221471520, (packedPaletteRows 12 0x5c105e041700455008a0134a0224051102b82824109e0491012)), (0x5781569a0b47349b264389b894728b36093b27850810215325710, (packedPaletteRows 12 0x9c0155101e840d280a9200c5006210d0c0484254142a0895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x73485609265a6723a48249586147906487a3995120153134620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x264a911854826779a8527389a3074a52847385a65603116023410,
    color 0x05a47384389247a7283215a0269970a489487a566511395021430,
    color 0x497831923064285389607524a623549a875a6834a810127567310,
    color 0x6314783a7086879a0943255719462875a2a56947a510213243610,
    color 0x0318a5987245064679a89317768972648a0259a66514321021430,
    color 0x0139486a775693a79859602847a82906a25836a76432115052310,
    color 0x467a452863246993a87901a85189a40658a395760620123135420,
    color 0x04368952139a0887159567a762869a43074a93685612145042310,
    color 0x832a743512a906690916a7589704a958397635486514126023410,
    color 0x23a61184a2498974769a58456908765a454698a2a703112026310,
    color 0x213a2784507a8995638790244566089a3759a7565634112012340,
    color 0x4390482768a9a8671726a06a2701936589a518345623194014320,
    color 0x07316513a45897584980276972843706a8427a6556a2115042310,
    color 0x72a4798a660825839539482725a5a837960476350510114314620,
    color 0x0838723566984a94a5496075a49738062752a6385612115012340,
    color 0x5748421a996a1734827396805a80964756957a320610213235410,
    color 0xa6872528a6750935917a1445610397a4829478359803162142360,
    color 0x4372798255a98656360941a846195a048896134a0710223413520,
    color 0x95717a815906378980a647465064873a55236a896423112025310,
    color 0x35549678031579a8247639987a82347506a325480710216426510,
    color 0x8467985a2043369827a5164561037685952671989503142127340,
    color 0x67a2943a27058954879824618530531749a476353910236156720,
    color 0x1383862a9476039a5627495a7956a7538a9237865604112012340,
    color 0x62920468739a45a91879a85467835906115a87628703142512340,
    color 0x25791398606a8746a037158a46a7049585794a164613221053920,
    color 0x6350847418a397a18a756975626935780382a751a514221026340,
    color 0x812985659783768a29407646534761098a2397416703152142350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 2816] treecertify2120_2816 (by decide +kernel)

private def treecertify2120_3074 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x079865a75396509424637028a8486302794348694911251218650,
    color 0x0367415a463a748989a79513702868902467196a5612325021430,
    color 0x543a04173967385a86a9756097a20635978a58646812124024310,
    color 0x596870a1469306a349465837384270384198459a0911225728160,
    color 0x7498a75349a25306538906387a863601458a9645a512112027430,
    color 0x0287579935aa3468749356a24014a8671a3638973941215015820,
    color 0x037867413696850aa45357a1499254a83609a5484981221021370,
    color 0x05275284396963a5a43984208a416708423643893971219017650,
    color 0x07a862323574350646158a4939467498a50945875981221017620,
    color 0x08386706347648a4322598a04a317042a6375a345991219217680,
    color 0x289349a48737450a6518076298a5790a563716955613148012340,
    color 0x0a88579639a467745a56328096417802a392739a4931215018760,
    color 0x088456749a748673a996537063a1720834a5a2983921215015460,
    color 0x07865832a68395546337904a94a15a46098a97454921217017620,
    color 0x0481547a37698a65643a865310769708359538473921221021a60,
    color 0x0738754389643967a96395a028a12894a76682575624115012430,
    color 0x0579582a36975604847386792471694285068a344932113012570,
    color 0x078934224a53560997452a78a7617958a306a8795681214014320,
    color 0x05914788a13a9527a6659072465735a60489436aa632112028310,
    share 0x7b35890b50b8a7257ba603829366087359b374658912112623710 (packedPaletteRows 4 0x4d002608130209804),
    color 0x03861436565907547317459873925971360964a3a981224021680,
    color 0x642a8239a8534706857427a649795197835197585603116012340,
    color 0x843a52624981450791571836739386459a7693855607221013420,
    color 0x98528a3a927741066960175a3750a5489734a6895613226013420,
    color 0x62730143848a72847556a970a58059246a896a517812331061230,
    color 0x9252357a81097469387a8426859347598a047635a801216415320,
    color 0x43827843997405679a02657821670a92641a64195615335012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3074] treecertify2120_3074 (by decide +kernel)

private def treecertify2120_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x289730a66452942849785273a6914976878135695603115013420,
    color 0x01823657a4346a0595a457296879a8760a8762346423114012350,
    color 0x0853491aa979783474a86570265305a98a5396246812124025310,
    color 0x53a98194678560486a20853771607582667253499a14213023410,
    color 0x025374a38677340a49a6867315a989548704586a6511226021430,
    color 0x7195a52236849735397650a496a87a84786439a26402116012350,
    color 0x4397045598a7a381a573086945526308763287918a11224024350,
    color 0x923573816597804352768976465894531a3461256400142129370,
    color 0x038a3566791967055458173a48978a4602673a89a912125023610,
    color 0x215802a6743578a59309865a4658490673a798627693112012350,
    color 0x077263535649568258a989107a49aa78014a84736412123013590,
    color 0x219035a478276a78629028656a987903aa5364975634115014320,
    color 0x419037676984a5385470a596842a9306865978325622115012340,
    color 0x439348753086a478a6107529a6760a718951783a5622145012340,
    color 0xa596592846a23047725a3780299a8475a86673540310113416520,
    color 0x089386474a267309975a2a97845193a80a3172865642116012340,
    color 0x042287385a9968543196903a72a6920a7a7564125614351012430,
    color 0xa0613476783928049a28569a46559a31732a98718570142126340,
    color 0x0677a191483567325896405a5648590a7457a392a923112024310,
    color 0x703513a578590329a498764aa8937648246928716a10251421350,
    color 0x0968a879332805a9732a576446569a75052a76987513112026310,
    color 0x547756093766134a84a3a649203982a4973392750810215215760,
    color 0x287493a9452146073568a635a8772694862745895601315012430,
    color 0x2583976859404917546430a84657815699387a61a610223123740,
    color 0x265539047058437431368a57968476981a8746198910223126450,
    color 0x1a89486a3389a792582a76404656794a575463295403112026310,
    color 0x927a8a5236759489640a5368315409a51784a6195613226013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3076] treecertify2120_3076 (by decide +kernel)

private def treecertify2120_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3794403785628a692845a7692195847a6a7169435602113013420,
    color 0x926137198370648a8275a49249a6507487a456915410332821630,
    color 0x284790a156803679397658658a324758078953265614129024310,
    color 0x70203614a45670685a4528579a492657095268478913213a73610,
    color 0x037694a91a558274a896806a2584a658027478656512331021430,
    color 0x53787a32956845674a6594a0a78314a7816842376402112012350,
    color 0xa3740639378091a5658784a652845673047268395611229024310,
    color 0x316a785849324736967a5945650347a86756498aa802112025310,
    color 0x08434597841978a6763790a366590348a29a73585612152023410,
    color 0x491732828a48a965493657a65805a641979354185601223013420,
    color 0x91702347328a5684457665a98672a89603789a725634115012340,
    color 0x0874839945aa787542356969a197034a8a3186575622115013420,
    color 0x293068a53a7854571441793698457609379a53686810162423510,
    color 0x93834869a285741579a670465570839a16a571387002142126340,
    color 0x6a7027848628a5633925245958a7459a068563479310113417620,
    color 0x7632a3889270615415743957a9680396a945a7865641225013420,
    color 0x0786789847219a45a9422a3054350a6899a643855631261013420,
    color 0x0836a94376a2765852705a983a817406314a78965642115013420,
    color 0x0a7428398a4957894a105a6797496301835187495623125013420,
    color 0x87146804604815635a357997327693a845924738a510225327610,
    color 0x530479674259831a837a864658731a064a3486716802152124350,
    color 0x938537aa527640182638421976987a03516564370a10254167820,
    color 0x132742a97a8875024856295aa684539a865893475603117013420,
    color 0x764304785a24286998a26095a08154769176a9585623113013420,
    color 0x8a66495475a903426a276175307315489397482a9310832127460,
    color 0x2684aa4831a95775963860953436758a987349655601221013420,
    color 0xa2587982a49607845a695a3160764319879483515613225013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3088] treecertify2120_3088 (by decide +kernel)

private def treecertify2120_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5279183a6a954861453874a543470896a86a39719701221023650,
    color 0x7940391a4360496a65a1087286458074626a17845a12332721930,
    color 0x0843951a9482376aa847096a73754609a78963525612152024310,
    color 0x497a2843324580a609658783a3071968467819435611225073120,
    color 0x0a8a3754183316979628346079a6720a8154625a5615274024130,
    color 0x058737a34651a648456a4870a3958a76398236517621221013540,
    color 0x9784286a623207944563a0716073495681a457695031821913420,
    color 0x956732825431a9564667847898064975a3a95781a801221013520,
    color 0x0473598a8712896537506a9a36a1730598965a125612442023140,
    color 0x57908272743956451a63948a6390457686354917a401221813520,
    color 0x0942578a729145a8497a306986339a64078384715661221013420,
    color 0x79330268465789a72184a561508a973164938a675615294014320,
    color 0x065761a48a4986542a90574351953706898762538732112093640,
    color 0x92673354178496461408a5a7480917a565369a176a01223523940,
    color 0x7844956a637075345a60879294835608941892642312132018570,
    color 0x07943a2843a263793668702a985a86579a7569845612114014320,
    color 0x08a3962658349682a7725a90513a0458698154a35624119013420,
    color 0x583183a69a4a40977447824653780169a2a976319602162128340,
    color 0x0789482a52453967279086856416a308539a65845613219014320,
    share 0x578609a3585674b32604799b847859063a469b28091211242a510 (packedPaletteRows 1 0xb802),
    color 0x068377945259484656803aa653478605985349629a12112023410,
    color 0x90730a9a4316154748250768875765190a4486295812332629130,
    color 0x345842727989465a6913805776a734856a8536195601221013420,
    color 0x965274aa9271840646a3878393a78459674685a15601221013420,
    color 0x757902a543691a48854620a1406a7842964925732813213035710,
    color 0x784323a87469a595681927256a9486015179648356021a3013420,
    color 0x9298aa5246a573760764984153a407981845731a5613226014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3104] treecertify2120_3104 (by decide +kernel)

private def treecertify2120_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x97456358374375869aa316a642780465914269855801221021730,
    color 0x038725763a6984649a5643a09a481032913549274972115017260,
    color 0x573740a85a3029948180942560613a875639157a8912129475320,
    color 0x5974027966a4a74680215918536a840974938a766a21332038410,
    color 0x0758429a2834a797482a97503a6438095a195a686511237031420,
    color 0x0458523278690574399674833977894506354871a911226061520,
    color 0x07a8693455374a2485972038485a26074635489a3911219076510,
    color 0x06986a4a718a73542375404718530247a73428563921216056810,
    color 0x690172629518074639056485a704916584a85397a813223743120,
    color 0x07687535a649a42996804334a85a4706243972852911219085710,
    color 0x07815a78468943a34956237096847306a284567a3921215025410,
    color 0x24665033737658a9a7614892a7a84523013748a58001421521360,
    color 0x038257340583845957164a694164059a37381a69a992127617820,
    color 0x078522743a69846716905834a6784a05353a6174a991221081720,
    color 0x0a92a483765304463994756858671635980867a28512712012340,
    color 0x0786543953a924a4178631a02897018344361a75195212a085720,
    color 0x046174998a9287526a68725057450a68939876418a21331031420,
    color 0x5072049318346a6491856076a4603897a9356874a912125875320,
    color 0x06895475426a834a863097a724783609173a16453912125015420,
    color 0x57820a46a069345706917347997035a841349578a981221381520,
    color 0x953a83629705a28660547846506738a5987349627514112024310,
    color 0x587406365789a49478253970a15069781344a2683812312012650,
    color 0x758148a973249525a6695087465176a94824936aa703112028350,
    color 0x32715484570638a462296a9868650a4976394a515801231a71420,
    color 0x84730569869a246a054168a797624a08914a98575821331071230,
    color 0xa9a17137263a58392905784568374906a37658946504112824310,
    color 0x715a34964a9354262730a8984a698503483627593801217527610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3200] treecertify2120_3200 (by decide +kernel)

private def treecertify2120_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa2653772893896967186214561348a759879354a5900142142360,
    color 0x7a893aa37694082587042961458605748987162a501133262a730,
    color 0x94852a724a09437a6105765a93470519861935740813226165320,
    color 0x036459365586874a2594a09a8462097587a82346a811213023710,
    color 0x03489a91568a03739591a38586a27564980526475614221021430,
    color 0x8149895237965a3a46205a845693a4896a2874396407112012350,
    color 0x01827a82447a9395a8574a9063a90784279834566423115052310,
    color 0x381a7a4937354696785a29456691570a827693a15802142012340,
    color 0x23869598307a3676652a194569a457830a3952487810142142360,
    color 0x21689a7946a396877024894563948675a5473a268a03112024310,
    color 0x728156234847a559830572a9456936870a1a9764a630162192350,
    color 0x02745748a495856a63a8103979a703845a8543675611226023410,
    color 0x0671551a5687948649a720829287093a57298a465633114042310,
    color 0x628954a069a7a37852971845617a58390893712a7a30162125360,
    color 0x203a2697494852479831278a7898456a039574365810651631420,
    color 0x89770548a245863259162a904655613a769731a8a003142127340,
    color 0x0974323747368aa856654a80581a0653739857125612412012340,
    color 0x38670a9876a943943856274651a794058279a3845002112412360,
    color 0x4973659687401a64a83749279639872508a235610110521523640,
    color 0x058637596a04945a2647a946519a435708314975a732112012360,
    color 0x8967857290a4a37952643845307456389392567a6a10112325710,
    color 0x8a32658247408964790591a63a4465a3187675349a10229175820,
    color 0x19a35235658764a978754089497397a468764a326402112012350,
    color 0x7918639844157aa421a51616a65407982275a4835603273023410,
    color 0x89a25a923647a55446a3187985731806935689170410224163520,
    color 0x8072528673a4349856a470951754931a8a3647894810226165320,
    color 0x289a2430867579a4107a6469538607a5997156325643182012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 3328] treecertify2120_3328 (by decide +kernel)

private def treecertify2120_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x583a920433478a7696719a285465789a63511256789960142012340, (packedPaletteRows 5 0xba008a1045022a5003202)) [(0x8973540181384a736792a269a645a43679852a56784560112024310, (packedPaletteRows 4 0x9a404d02268047202)), (0x174562039472394a8896531869a73a869547a857469650221013420, (packedPaletteRows 5 0x38201c013d08165015202))] [color 0x6210a3879435940a72650a1984a50674897514624915332821730, color 0x02183786463745a998a5a7955637950a84649a786513221021430, exclude, color 0x37256a87473a549289468136990648a5714a85696520123013420, color 0x98243a3837169a744a67595692054a698a8456236510127023410, exclude, exclude, color 0x430a388697a943927a95715461769a038782316a6502142128340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4176 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4176] treecertify2120_4176 (by decide +kernel)

private def treecertify2120_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2398374595a408a379671a7608254680a6344a26891601152124350, (packedPaletteRows 6 0xb0407402798004901e210f102)) [(0x05247318643579a488a499610a2a678a50672971a58651332021430, (packedPaletteRows 4 0x5a102d04168109202)), (0x59278403a364a53988a7124089764598763a37a9621061152124350, (packedPaletteRows 3 0x4d08268109102))] [exclude, exclude, color 0x3859724a613576894a379a84a26093a8778649356402115052310, color 0x0538521696a479837a76208564548a0692a937649831112042350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4228 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4228]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4228] treecertify2120_4228 (by decide +kernel)

private def treecertify2120_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x53a04937185726304a71460584286042a9878296a74791125865310, (packedPaletteRows 7 0x2e008e84074043a014cc0262413108)) [(0x98178237a4296034836a95607495a04135785a31894071226561320, (packedPaletteRows 4 0x9c02450822810f202)), (0x203763019895a5084897a52676459467a35057a34284a1142826310, (packedPaletteRows 3 0x16082a4807120))] [color 0xa23680195970547686a246a85469785a340971a27231152089360, color 0xa53762848799637537a1029464559386a29183a68401152062370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4240 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4240] treecertify2120_4240 (by decide +kernel)

private def treecertify2120_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x851473a903a60852486703486941056247a9a675842691213273510, (packedPaletteRows 4 0x8c022d082a4047102)) [(0x95647319048608525a60834a771a8a4256796375842a01213273510, (packedPaletteRows 3 0x4e80270413802)), (0x3566471a05870858a940832474199048267a2975346a71213263510, (packedPaletteRows 3 0x2d0816808f108))] [exclude, color 0x3126793a59445828a490578a46568a374a4786925a07112026310, exclude, exclude, color 0x430a57486897108562a5487698196732053172690912a342341a0, exclude, color 0x7594288650866a7913459782a46a175809536748a002123143620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4288 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4288] treecertify2120_4288 (by decide +kernel)

private def treecertify2120_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0a69384a8971438655a933710697852159408a427a5651226021430, (packedPaletteRows 3 0x55202a8109240)) [(0x03482a74915a72584a9855710892a64869702a697a2651331021430, (packedPaletteRows 2 0xe9013280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4354 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4354] treecertify2120_4354 (by decide +kernel)

private def treecertify2120_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x21945a38968375694374580725a5678a7394a327489640112012350, (packedPaletteRows 4 0x2c400d00a65015202)) [(0x9167a534a2798462358a760284a4563985473485a79270112019360, (packedPaletteRows 3 0xd00a24807202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4356 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4356] treecertify2120_4356 (by decide +kernel)

private def treecertify2120_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2187503489233798a475a0a4256996a74038a368947645112012350, (packedPaletteRows 5 0x58021a020d009e5015202)) [(0x3185a068a293749a596a347298050975638a8432765652114042310, (packedPaletteRows 2 0x6900f240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4360 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4360] treecertify2120_4360 (by decide +kernel)

private def treecertify2120_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2a468914138583a797a9552764569073458a3769824560112024310, (packedPaletteRows 6 0xb0415480aa0455009a5007202)) [(0x235a381719787293a8a944658546608a347997a4562460112025310, (packedPaletteRows 3 0x16080e8407402)), (0x23497914187372a396a855a68456a06845378395764560112024310, (packedPaletteRows 3 0x16080b0051202))] [exclude, color 0x2156735786aa948a7192185466084359a4398a259430142026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4368 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4368] treecertify2120_4368 (by decide +kernel)

private def treecertify2120_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x280a8530367109465456314974a87a2948605947a28971123623510, (packedPaletteRows 4 0x8a4054a02a480b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4384 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4384] treecertify2120_4384 (by decide +kernel)

private def treecertify2120_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa1564348289375437a656297a4659037a6487289a34890112012350, (packedPaletteRows 5 0x15a001a020d009a500d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4416 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4416] treecertify2120_4416 (by decide +kernel)

private def treecertify2120_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x072485432a373869598a26710824565367401a69a74a91152014380 (packedPaletteRows 2 0x1e840f408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4610 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4610] treecertify2120_4610 (by decide +kernel)

private def treecertify2120_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x019734565a23378a682826a404a978406a399374865652115014320 (packedPaletteRows 2 0x68083402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4672 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4672]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4672] treecertify2120_4672 (by decide +kernel)

private def treecertify2120_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34790536a8928a376a12817905648059643aa293865641142025310 (packedPaletteRows 1 0x9402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4736 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4736] treecertify2120_4736 (by decide +kernel)

private def treecertify2120_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x028a59a7356a904794684629547a135768a0921683a563112012340 (packedPaletteRows 1 0x5480)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_4864 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 4864] treecertify2120_4864 (by decide +kernel)

private def treecertify2120_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x099a26a54756a740351398547917686384a97047356381221016a20 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5122 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5122] treecertify2120_5122 (by decide +kernel)

private def treecertify2120_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6839103a43788569a2496724890564a7531697a4521a50152127380 (packedPaletteRows 2 0x1b100d802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5124 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5124] treecertify2120_5124 (by decide +kernel)

private def treecertify2120_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x038932a7687449502a7491a583667415a86095814a7562123013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5128 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5128] treecertify2120_5128 (by decide +kernel)

private def treecertify2120_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a49103a368765384a42776925648579a031934857a780152129360 (packedPaletteRows 1 0x5802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5136 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5136] treecertify2120_5136 (by decide +kernel)

private def treecertify2120_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x624a031915a7a4386472976405649085376a8796a25783112025310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5152 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5152] treecertify2120_5152 (by decide +kernel)

private def treecertify2120_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0a83243a972658aa9857140594763859407a5694738651221014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5184 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5184] treecertify2120_5184 (by decide +kernel)

private def treecertify2120_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x973441503704a856539a807465a6209367858625a317a1221621340 (packedPaletteRows 3 0x4e80270213802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5248 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5248] treecertify2120_5248 (by decide +kernel)

private def treecertify2120_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x538643689a2876432a8702159465175930689a75236a90142175340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_5376 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 5376] treecertify2120_5376 (by decide +kernel)

private def treecertify2120_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x60780534534a310a794a6265784498a78926307628a891215215340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6146] treecertify2120_6146 (by decide +kernel)

private def treecertify2120_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x12892537647a4a683a75973608939a46958a9a85472560112012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6148] treecertify2120_6148 (by decide +kernel)

private def treecertify2120_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48a9256376383740a14972958654531a498792a7851870162012360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6160] treecertify2120_6160 (by decide +kernel)

private def treecertify2120_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x68a93a255698016745470493a4a82430796593746518712210136a0 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6176] treecertify2120_6176 (by decide +kernel)

private def treecertify2120_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x70684510845938aa43927639084a06a23754935a648391219276510 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6272] treecertify2120_6272 (by decide +kernel)

private def treecertify2120_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x178654458a9270324a9a06295546093a687462937a8783112016350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6400] treecertify2120_6400 (by decide +kernel)

private def treecertify2120_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x642789892449a05a57408a536316703a61899a56381561225013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 6656] treecertify2120_6656 (by decide +kernel)

private def treecertify2120_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x67143aa698823943a5729a8704659380571652796a1750142126340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 2120, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 2120, 7168] treecertify2120_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2120 : Classical.choose (branch_form_goal 0 4 [524, 560, 2120]) := by
  apply from_cover_form_goal 0 3 [524, 560, 2120] [2180, 2192, 2306, 2308, 2320, 2336, 2562, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6160, 6176, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 2120] [2180, 2192, 2306, 2308, 2320, 2336, 2562, 2688, 2816, 3074, 3076, 3088, 3104, 3200, 3328, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6160, 6176, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2180])).mp certify2120_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2192])).mp certify2120_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2306])).mp certify2120_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2308])).mp certify2120_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2320])).mp certify2120_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2336])).mp certify2120_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2562])).mp certify2120_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2688])).mp certify2120_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 2816])).mp certify2120_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3074])).mp certify2120_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3076])).mp certify2120_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3088])).mp certify2120_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3104])).mp certify2120_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3200])).mp certify2120_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 3328])).mp certify2120_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4176])).mp certify2120_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4228])).mp certify2120_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4240])).mp certify2120_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4288])).mp certify2120_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4354])).mp certify2120_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4356])).mp certify2120_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4360])).mp certify2120_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4368])).mp certify2120_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4384])).mp certify2120_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4416])).mp certify2120_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4610])).mp certify2120_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4672])).mp certify2120_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4736])).mp certify2120_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 4864])).mp certify2120_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5122])).mp certify2120_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5124])).mp certify2120_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5128])).mp certify2120_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5136])).mp certify2120_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5152])).mp certify2120_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5184])).mp certify2120_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5248])).mp certify2120_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 5376])).mp certify2120_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6146])).mp certify2120_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6148])).mp certify2120_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6160])).mp certify2120_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6176])).mp certify2120_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6272])).mp certify2120_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6400])).mp certify2120_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 6656])).mp certify2120_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 2120, 7168])).mp certify2120_7168 ht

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
    reject 0,
    reject 0,
    reject 0,
    share 0x75029a896534296081576a483718327aa5478937456680121413520 (packedPaletteRows 0 0x0),
    share 0x76302759652409a638a39548a725811963a85037456a82114017320 (packedPaletteRows 1 0xf804),
    share 0x85072562a64132807958a493a6748939a4567847356a60121314520 (packedPaletteRows 1 0x11880),
    share 0x5467a9267a894830136a058328271608634a9737456192115057420 (packedPaletteRows 0 0x0),
    share 0x45378a012365827a673906184278696a59438737465890121451320 (packedPaletteRows 2 0x130409808),
    share 0x795265884038a16a94384902751a94407a3965374566a1212072310 (packedPaletteRows 2 0x1f040f808),
    share 0x520234726169873a984785a926478a93a68074375468a0115415320 (packedPaletteRows 1 0xb880),
    share 0x5896a92967412850aa52448a7232738943578937546740116016520 (packedPaletteRows 0 0x0),
    share 0x50a6975472310642a75a88403593a8a340879137456962126813720 (packedPaletteRows 0 0x0),
    share 0x8a379282a45170268325aa4936835995703a6847356560114914720 (packedPaletteRows 0 0x0),
    share 0xa49941a5741803562580387917692a2a70894537546651223037410 (packedPaletteRows 0 0x0),
    share 0x8392795924628a563541a6087a5764560873a947365740121a19320 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x736452534145829a789689a7092a8759678a34476358a0121016320 (packedPaletteRows 0 0x0),
    share 0x578469a72126904238aa923578692a34a9687047536670115315420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 4 [524, 560, 3074]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3074] tree3074 (by decide +kernel)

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
    share 0x6539247785901348a4a75a520694653a476829a8367871012612350 (packedPaletteRows 0 0x0),
    share 0x348048786a9a195347a560927297585a7046974a268651231012430 (packedPaletteRows 2 0xf1007808),
    share 0x037826969a4745a383a2580391a356975086a825417564112012430 (packedPaletteRows 0 0x0),
    share 0x38a40366849478a9582179530a96710a596872a1956562143013240 (packedPaletteRows 1 0x7802),
    share 0x8269560476284735a28719a50a7349436a9839a8152031031521670 (packedPaletteRows 1 0x11808),
    share 0x4397828961367047a398042596584a063587927538656a112012340 (packedPaletteRows 2 0x134009820),
    share 0x586258a7a94a9450234a60731866279847618967435981023137420 (packedPaletteRows 0 0x0),
    share 0x48534795897632081978a72506a654a639182a36179061042125340 (packedPaletteRows 0 0x0),
    share 0x8276438a39431460719651789957a849658a78592a6560231012430 (packedPaletteRows 0 0x0),
    share 0x6a5038934a6792415548a47904796a2578615278a63981023123540 (packedPaletteRows 0 0x0),
    share 0x7a248366749a3282a599427a5896a13056781398576560114014320 (packedPaletteRows 0 0x0),
    share 0x605375846528703a37146395a842a624796179a46189a1023124750 (packedPaletteRows 0 0x0),
    share 0x769982854438a599734a42670154a737a6898267315560112012340 (packedPaletteRows 0 0x0),
    share 0x708a3452890164387961965a7a4875627a103157982562349012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 4 [524, 560, 3076]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3076] tree3076 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 4 [524, 560, 6148]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 6148] tree6148 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 0 4 [524, 560, 6208]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 6208] tree6208 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 4 [524, 560, 7168]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 7168] tree7168 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1216, 2120, 3074, 3076, 6148, 6208, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1216])).mp certify1216 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 2120])).mp certify2120 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 7168])).mp certify7168 ht
