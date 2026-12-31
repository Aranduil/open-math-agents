import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1072_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1207887b45703863695903656a3175460397ba6bb924112524810, (packedPaletteRows 15 0x15100e440f2107901444826221110448485410ad9014c08b5804288292114848)) [(0x30a15297a6994605784b063a721ab60b541a94658b13223413520, (packedPaletteRows 22 0x1e8103220b9085c442e120f04898213409219010c4086044301256010a2084a04a482121109048442221221088e824)), (0xa13405b778b0596b23a6b397965832470389a89439128216412b0, (packedPaletteRows 24 0xae0056801f1015840ac040d2002880b3004910248422404b12058884c4216208d0900828340511808eb00b4a05a42150888824))] [exclude, exclude, exclude, reject 37, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4578b189a91065267b067486394724078574995312321031260, exclude, exclude, reject 38, exclude, exclude, exclude, exclude, exclude, color 0x215798b94a7bb68a8045aab754508739464a86a019221415920, exclude, exclude, exclude, exclude, color 0x273490868b0596b65359b4789513a498707b443112812072650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2736a9138790586a94758a2718543468a95b65493402112052610, (packedPaletteRows 21 0x178027a04250126600d220b9010450262109084b8215c048d9016c40b6045ac0254414a02b4a05a482d2116848)) [(0x29a10045568b9374563738a53759884a30763829a811242721450, (packedPaletteRows 21 0x178409a405d1026809714008883c242e0a17048b8223410a2048d01266405310298116b00b5105a80ad2416908))] [color 0x368720b8a692a5b56914a598a7369568ba45659102331018230, reject 73, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 74, exclude, reject 38, exclude, reject 38, exclude, exclude, reject 64, exclude, exclude, color 0x8475a3961b029679845783a68798754b2475656101232021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x310785606752b798b445a820946a1087456ba641a212332416730, (packedPaletteRows 18 0xf20078089a042cc01e440f20258902c422e0252c80b6202a8421405294094485a142d0914842)) [(0x3295a9b6167a047748629058b86350854674572a8711332029130, (packedPaletteRows 17 0x9802aa205d0216441514098844c412a091504448094b20118812c08a5805a50112208908))] [exclude, reject 73, reject 73, exclude, reject 37, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x37805204ba54b6465a78130826975a768b9766b113223183520, exclude, reject 74, reject 74, reject 38, color 0x396b55a875628087b047aa943b07645848a7b7b212332019530, reject 38, reject 38, color 0x9873b6a23b5068a632857b1953107694657497a082112592630, reject 64, reject 64, exclude, color 0x35a76021277491465583aa64982078649842189013253143750, exclude, exclude, color 0x48751b493a0ab862530a9b6826a40698a962756213413023140, exclude, exclude, color 0x26643088a901495b50498534960874569b14a8a11233256b130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0x7a44918551336bb2370586476ab352746899b7a383021210a4250, (packedPaletteRows 16 0x7c403602169015404b910248086280111098215c09118112b0065103280992210908)) [(0x34aab1857165369637058947695a8274986b46138702121034250, (packedPaletteRows 16 0x3c042502264415210a90104442e0845024b8095320258116b00b5105a8411404a890))] [reject 37, reject 37, exclude, reject 63, exclude, exclude, reject 63, reject 63, exclude, reject 63, reject 0, reject 0, reject 0, reject 0, reject 74, reject 74, reject 38, reject 38, reject 38, reject 38, exclude, reject 63, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude, reject 63, reject 63, exclude, exclude, exclude, reject 63, reject 63, reject 63, exclude, exclude],
    reject 73,
    reject 73,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    shareMany (0x6847059429307657632958341864ba3b761409a6ba12182012780, (packedPaletteRows 9 0x7440aa0254412a108704838212c092a0286c04)) [(0x1963059a376a47286342a8508954350a69273b197472181019680, (packedPaletteRows 13 0x114082910248412120b04468212c0912028901236405b102d8116c04))] [exclude, exclude, exclude, reject 37, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x182a57998a6247530a98473685b9723065a1765463121013240, exclude, exclude, exclude, reject 38, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a906049b827584573596a76ba91835a06b825b7ba11232621390 (packedPaletteRows 14 0x1304078027a0444809a280f10858480c2112049101246402310118108c04) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 64, color 0x0659a84468a93787430513792470b3a98a976b7322116062810, color 0x6ab72081750b6457315ba28497785469a96879b041221541620, exclude, reject 74, reject 38, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x904335827804a959716207a8764a38a109745654a812312542130,
    color 0x2963429975718a34865628308a47265837415a97a803141015920,
    reject 73,
    reject 73,
    reject 63,
    reject 63,
    reject 37,
    reject 37,
    color 0x580596934267a463305879879459346108a267347a11282021650,
    reject 37]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_1282 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 1282] treecertify1072_1282 (by decide +kernel)

private def treecertify1072_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x47339b649762048ab63085466ab1585391758b731810212527340, (packedPaletteRows 21 0x58404c10260226900f408a91004842e2815120b8884c2422108504288125302256012a20a4842a2129090a824)) [(0x537832b6b891043694707546926854679b8ab9477410221518320, (packedPaletteRows 24 0x5c402e081700874801a201d0082421120298845440ae1215042864053101d8114b003510525025241490864425212290894824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x742948126b93064a5877985197b8849b2856756035113032410, exclude, exclude, color 0x5968928a63801614370654772a497568a34954a310221518320, color 0x397657838962401a740854768940738623468a4511212026350, color 0x586901b76372a3b738654a859b3918672b8677a010252129350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x685021b693a657640874528ba44a8b96a3598b9310221451320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x275560474a838698146a8394b745a637a19a38269301212025140, (packedPaletteRows 24 0xbc043d200e88174087a012c84164041140a8885c421a108704888122b202d880ac02b5805a88254056940b4905a40a10916842)) [(0x1279b04643578b5854ab3869a281667423a68b255603115023410, (packedPaletteRows 21 0x13a004a405502266013220990104502e120f05078243c109a0492c8076043b00ad4414a0294904a42112054842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x193a8706ba442a56494735b29b477b3752b9665021a13023140, exclude, exclude, exclude, exclude, color 0x239a15748703868634903177a18456977692860140252421530, exclude, exclude, color 0x3526508874b634b4273a87a9650ba84183275a8147612052160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013563787a429a4846657093a46979604429316ab815212025170, (packedPaletteRows 19 0x3d2016404712038841b202d8806c08b6015ac02d4216a02b4a05a442d211690254485a142d0916842)) [(0x4ba739866b8205489735a049a96b805761295a685613212023140, (packedPaletteRows 20 0x4e0026801301174401a0144881e420f20218811c242a0907012764053101d810ec0285801a8095220e890)), (0xa307802596a279bb975948704576365ab1b6a9538431212b36170, (packedPaletteRows 15 0x56402b02158081c012502026009108984224120a084d0145604428089204c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa148370435728bb7a69a84748b6a6527ab16356013212023140, exclude, color 0x793508231a75b646548762b6916b7336a7149a9010224143520, exclude, exclude, exclude, exclude, color 0x35965077a40284b467865487599ba02413869a6113212027350, exclude, color 0x3a968b29571645624b93a7ab42567016238b5b7023141013640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x254761ab9ba076b9a7678035a86543078598b54a4512121083260, (packedPaletteRows 16 0x2c101e01169011402790134242a091702446401b020d600ca2094901a420d1216884)) [(0x21367a41354086469570a395ba624896714574969810223573120, (packedPaletteRows 20 0xbc040d202e8115140a8905c422a2051084b8244409220296c80a6045ac01d4400a10b4905a442d120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x853652439a476169847806532694984a78459ab011227073120, exclude, color 0x736104a863575a476953885274529684986b2b8010123413670, exclude, exclude, exclude, exclude, color 0x926802647908558a9a9867358464a725a3574b5310121713290, exclude, exclude, exclude, color 0x794b237b97065564a0ba78a564324875a254345610121a13260, color 0x24831a9a59075945780369b3743078648a439b4712121083250, color 0x473626510865894907385276848a971439456a9110223573120, exclude, exclude, color 0x438b58ab59662491a604596a3430875928943a9012b21513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1937bb43a9b268426508973a8a469687b37a89165602141013240, (packedPaletteRows 18 0x228117140b89004442e211710268421410959006c085601128815420aa025490224429210a890)) [(0x17835b97a4925442650b46379348b6b7887b23195602181013240, (packedPaletteRows 19 0x56201e900f408b9805c4802221509068424c120d8114c029580528815420aa0294905244292114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27817308a93454a964a785694a968583259766501a123013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a5517a84356964a04691779148497839842671023230315a0, color 0x138b09624a75a56942798a768b9675837251665402131012340, color 0x7681039354a54454908678a961196a52a679396202183713240, exclude, color 0x067927843783b3465510389985466974b2976a5120251461780, exclude, color 0x15782a934976945035468ab3868529928631756406121013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x234697011b8078b873564a73465876b40a35b6489512123046210, (packedPaletteRows 21 0x58202c011d202a804b210a9015c481e210f10258482c142a084b014a6404ac0214412a10950152442d1214884)) [(0x2877410965a09bb35a49a7259463a9740a83254b561213b042310, (packedPaletteRows 16 0xbc10352022881140819803c881e404d0906842541095900ec0285011a4821204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6751045a93067587a284589247682993a68472a310123413650, exclude, color 0x5731987a7489256306a94453263a758a2346764019128053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435560178397a427456835ab7959873641243867ba02121069250, (packedPaletteRows 12 0x4c4026022700914803a04544206085301496405b02254052908)) [(0x193560473242b3b746485985694685793a9532867b01212085140, (packedPaletteRows 22 0x704038029a2045022a8057220a9015c482a204d08468225410ae0495012a6401b02296014a2095015248292114884)), (0x9a8560376191343246b854245964538b98a431927b02121085360, (packedPaletteRows 17 0x13a009c1035202a8815408b9082c80ae220d090b8093b201d810ec0275805280a9204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48921a39b7ba27839786749a03274a783a29456106168043210, exclude, exclude, exclude, color 0x78491a361b85ba743ab385b90a842692ab57865203157043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13985783b69380a7694072566a2170a8924796585625114042310, (packedPaletteRows 20 0x3a401d00aa4405202a8905c24120a13048b6204b02118056b0055105a842d4056940b4905a44212116902)) [(0x23478a099617584a2565b480b1839068989b16235632145013240, (packedPaletteRows 19 0x5e0226900f300791034841e4055140a88854422a205704818223b10118112c02a5105a841d2816920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x350b125467649678489765087b98ba5476831ba210323135420, color 0x8b70326429a67510a89b49374b57462491b67a6110332472130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9647b12a450638a5363075278915a671b8376594b010224134620, (packedPaletteRows 15 0x4f002740138209c0246009e441120218811c05220250c08b5802a882d4050940)) [(0x2b865a493a463797b308655a72b836a471b675847010221481320, (packedPaletteRows 20 0x9c105d20168103402a9803488024215120a8880c40820a0904888124b10218112c0295802a88112116902)), (0x938601324a2a5457980756b26a7a4796886157347510281461320, (packedPaletteRows 20 0x9e004e402701138023a405d022e2101050b8242c092a0296c4086045b008d6016a20b5015a500d2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4158a56a28372969b2b02798237b6986b14763450610315435120, (packedPaletteRows 15 0x26201304178104c045520226011220790154242a1087044b8092b20254400a10)) [(0x415822b5767039b896630548a97423b86499874b0610215435120, (packedPaletteRows 17 0x15808aa044d00a2600d21078a054421e0a1504878221c091a0254c80a6204b02294406a10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x314095579ab5472460a19952788a435748375b8210321731420, color 0x817b04794569848627b8045673936415326b40a210312537180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x355978827a464b2902b684869717b684b863506210313435120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38956689a272602745087235ab8b0596a1b539a64513112073980, (packedPaletteRows 14 0x22900f440aa045c211e090f04478215c092e0288c8046202300914416a02)) [(0x825ab97b38704b369a5260a9465049ab7197463b6a13112042350, (packedPaletteRows 16 0x8d003e102304118108c0246008a900540239102c842a404b11058483c1215900ec02)), (0x093a276b7615804a58687a2425b345ab08ba43655612138042310, (packedPaletteRows 16 0x9e004d202688134089a013c501e240f102b8481c091a028ec80b6014a88254204a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4839a851078967a0785245263a7589724539a65216134042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b75687389a5831345685441a9b04678a7943a219a01212046750, (packedPaletteRows 14 0x2f80058803a405d00a2211110238481c2102088d01276402b102d440ca02)) [(0x9543614b320587a8767046417938b794527358496020112952810, (packedPaletteRows 17 0x138809c105d2016810730039101c842a241709088425409299014c40a6045300a1440ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x21b56889687934737a4478236a798074936a8a5013221041620, color 0x2765473b86759b946961351b2404687583ba483101223051720, exclude, exclude, exclude, exclude, exclude, color 0x1556378367ba24648966a3590b7a1379b3a5294209712023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1435638b8260848424703b7ab190b4a69976352aa927112067810, (packedPaletteRows 16 0x5d00250212804b22059084c808e2807108988134141a091102456401b100d810ca10)) [(0x3b5560849728469480743a17ab96480a9a28395b7a13212023510, (packedPaletteRows 15 0x5f000f0117480ba200d0216600b220a90154409a108d024680a2b2019420ca02))] [exclude, exclude, color 0x15380797b6085ab264987457638349707a825b9421312034160, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x168b773a572942563489678a31609387a93a28455602114043210, (packedPaletteRows 13 0x17a006a015cc02e441721099013c421e204101456405b022d804ea02)) [(0x193ab7925b8a42753456a96a517073568b948a275602114043210, (packedPaletteRows 17 0x134808a2035022a440721038885c409a0917042080a1c04a19006c08360112882d4210a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x274307285a10654376695b7aab249ba275095a325613146012340, (packedPaletteRows 13 0x118808a403d021e805310268484421060903044b8123404a18810c08)) [(0x63a580794b058a734518643bab62729a4604536ab211223061580, (packedPaletteRows 10 0x1f04134803a202500a2601112088840c241e0488c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a4726b694370294578191ab9690a564364a56b011323531270, color 0x3a96138a50569455204971b28498426a4b7a8b7260115423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1438a792953890b57308756a71490376b72865b95642115042310, (packedPaletteRows 17 0x178206a042500aa6011220a8a054482a220d108a88114241a090704298125b20298106c02)) [(0x1926289397a7b045830785ba61880637973856925645112042310, (packedPaletteRows 16 0xbc041d202a881340869103c80aa2817108a82854112a084902426405b10298106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a45b061384953250574988a69b98604132b48a67b123230a6250, (packedPaletteRows 10 0x69017300b8905c4412091302446403b1011810ec02)) [(0x3580267b466a1445a0839712a988ba96597368b17910223413620, (packedPaletteRows 15 0x2f000f100b4805a202d02168055210990154442e121108448125404a1900ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x83a69b561b80427609a734a4b86708a562348a9b5612123043210 (packedPaletteRows 15 0x460823020f80449103480a6241310878420c121e088902456403b101d810ec02) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x250893ba67934767963506b9784873517842b50110242321460, color 0x1880427703a5937a75896a1993a480364a98265246117032410, color 0x1a8792302587604597aa761926a7933926a5865435114043210, color 0x6b0522084347673a9b58a6b948735197453b8b5110262981460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b0a12797a5684843920836745763784a696589aa910512452130 (packedPaletteRows 10 0xf1013480ba205d021a404312028482c111e0485012) [exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0238195427756bb746a378608299b5382643978b5614516032410, (packedPaletteRows 16 0xc80560403008540239105484062403110a8484c212a0a0f04878224c09260295012)) [(0x1b3780b437692778562a8950a1804659792865b35653112023410, (packedPaletteRows 7 0x25201a8813402990154421a0a0d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x48563289a3a0b547107a5627a640347a8786345b6915221018320 (packedPaletteRows 13 0x178204c08452022810f402b9101c500e241309098425410ae0483012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7a069a11618743753082948936a5483672573896b820152432510 (packedPaletteRows 5 0xf8086a205500a66009120) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa203379498763828a16482a0956a18a3961764535010924164720,
    color 0x289403a87352974a29307594a6781507879a12866516163013240,
    color 0x856037494708212a785289a7654495a367395a61a610432125380,
    color 0x97431493625086798a0397a84738579646a572480120112a82630,
    color 0x350a267476987164a0839552a9489a65763958a17410223153620,
    color 0x34192a5789584287637954a5846812790972631856061a3013240,
    color 0x5aa32866049535978071436249149571676354899710228136520,
    color 0x68973a37259a4265305784795860a587684a26795612114043210,
    color 0x8a5969674860349770245aa248903876927583166512135012340,
    color 0x392384a908a4754990a527547636759a4a2471588610312572130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_1284 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 1284] treecertify1072_1284 (by decide +kernel)

private def treecertify1072_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9648628945383a101a707546a5b644a39b8b23a97b21321018260, (packedPaletteRows 14 0x2740138085a404480ae204b084382404051d900ec405604025021210a848)) [(0x1807823a4b7206759685b038a46734518966159435a2412962170, (packedPaletteRows 17 0x17880ba40450222804f22079082c2412109504808221b402d8816c0835805a502d2116848)), (0x4193a075483a208669aa837b78694b786a0936155612412023140, (packedPaletteRows 14 0x131005440ba025c412e108f04898212b40259012c40b6043ac01d2816908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b547304b89327aa29587289159875b27295456043113023410, exclude, exclude, exclude, exclude, color 0x2489037464957087850768965431076aa35928a191232621340, color 0x8945602423a057673aa694a173a354803598467192812092510, color 0x2348750b4ba506756045878569ab8619b863206131232124350, color 0x8312396747b5a7651ab576a219973a20a594656042915023410, exclude, exclude, exclude, color 0x789562a8640181670754663749540378258a39a321321015260, exclude, exclude, exclude, exclude, exclude, color 0x3025a0697865746507842a76347a45065986a98121331421530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a64369187a9b57346b07546987a41435785b9428701212029360, (packedPaletteRows 13 0x15440aa02550096404111068845c142e090302466403302154416920)) [(0xa87396438765147534907548426b59a2376b96a32501221016340, (packedPaletteRows 22 0x238015a00ac4056082b01114801a20450222809140259105c80822213084b8212c09260296c80760442c02d4416908)), (0xa3b93748bb7a24358490854641765861937197a86902112027340, (packedPaletteRows 16 0xad002e082b01074802a201d0096441321008885c2422108b02456405b0219440c908))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x1069807815b4ab83351b74765324b958b549895206921761230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb85a91a7397b734546b075486a9234089763946a4621251021350, (packedPaletteRows 16 0x8e005e802f00835006a044500aa4415210984804141e0850b0085104248012086884)) [(0x748946197b35230395a085471685a039486a73488052112a26310, (packedPaletteRows 22 0x1b200f8807c103e012e90054404a0434c002421320268815c242e1095042b68043202d8096b0045105a482d2094884)), (0xab045738019a95168b40854786b24395076392ab5b2123172a380, (packedPaletteRows 16 0xad003e401b04158041a405d011a440920268903c421e2053050460232c0154406920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x176499a83375046a82567485a14309766274585223118023910, color 0x368247a15a7b0595648704ab760986b59a83656121213023970, exclude, color 0x6952443151987b876a57048a488395463b879ba021231065320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa69851873ba203997b607546461a5750418386475b31212028390, (packedPaletteRows 13 0x15a002c20560813010d4804a04350126441709028214b02114410908)) [(0x23a5678b98610439534075466b7254507a8b8a69a731221018320, (packedPaletteRows 15 0x4e0806880740259013c481e205704298125340118812c0885803288112410908))] [exclude, exclude, color 0x853ba7939716ab780654747829620348345b826452121015370, exclude, exclude, exclude, exclude, exclude, color 0x78ab4387a652510135475465b4293b4aab26849021231017350, exclude, exclude, color 0xa48751b748a63237a55604764b851ab826839b2031212068350, color 0x487189036b992a2b54075466413b70987698165512132028340, color 0x9327406414507b578958665834a658308967118213132026740, exclude, exclude, color 0xa7b896826917a093b707546286ab59685369245321231018370, color 0x4306756024027389377a86b6545b4a10a8b26b81312821a5370, color 0x92887139a63674b4a76451b4a84960876a3895a0321120b2310, exclude, color 0x8207a9344579a458307656571a1a5498543a891032112823470, exclude, color 0xa80534a1451970978b764b325a2b984559a8b7b012337425130, exclude, color 0x847a28a5163094650864525a746049877659850331221917320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4397227567810648a6908645a54899a2857b59a25831231017360, (packedPaletteRows 17 0x9a006c402608068807402790104440a2117102984254122e0841014964033102d810ca20)) [(0x9681557472b8a12438b07645a6587346b7829634b701232016350, (packedPaletteRows 15 0x4e802710138404c104e022a810740419102c482a21010508821432029880aa20)), (0x4239a7845ba0765b539a7b98817a315897339b1469021120325a0, (packedPaletteRows 12 0x4e0026201304098082a8015201e2041050b8125b2019880aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2155364b763407b94a0754697b2a756846a39ab301221915320, exclude, exclude, exclude, color 0x72334589b40567b864568495a317893b6971481902112032750, exclude, exclude, exclude, exclude, color 0x86756a07b3011a9b0784525b79908436a9368b9321221816370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba3577b49672410159308546895304958a745ba96a21231017320, (packedPaletteRows 11 0x4e202f0817820bc0255202a881140878814c24199012a20)) [(0x5896a2433b5143948ba08647b26a3b86095769589672121015340, (packedPaletteRows 17 0xba001c2045202281154047a0124881e4045120088814412a1097048a8220c10aa0292c80)), (0x54ab763a73b2695896b05847a583b8490761649398121120243a0, (packedPaletteRows 16 0x4e002e2017040b8047a401510128111220b9085c8082221504838125320298812a20))] [exclude, color 0x064327ab423849978517850a86806a497a94556512312032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa85483457b3798247667497a13a08b955b394b9012112025370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31006859a489a242365098456737836509a59837b912412725140, (packedPaletteRows 16 0x3c403e012a90034041a0144421a120f08468284c121e048f014b64053102d8116c04)) [(0x489635699b730242b0874575b8618403796a1439b712312028150, (packedPaletteRows 16 0x6d00260216a0114808a012cc01a440d202a8814c240e0915042a6405310158114c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85465970398308a108546471a90245672a7347a121323915280, exclude, exclude, exclude, exclude, exclude, color 0x321b793598804568790b2465735679489758ba8124312047130, exclude, color 0x1287a354979b415b45034a9505673849b9847a68231210b3720, color 0x820963061534b73a470a798b05673948473687412912189a620, exclude, color 0xb574325259a9b0467a676491106874599a7656a012332142530, exclude, exclude, exclude, exclude, color 0x683a2a7a72596446798404b80346975a874939b112312032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27664815589b4358a076484b897103469759b372a931212026380, (packedPaletteRows 11 0x3f0016900d202088804142e0883024a6403302298088a20)) [(0x149a3ba98a72335480854767845580394769b7687402112526310, (packedPaletteRows 17 0x38082a203502128057300a91004842a4057120b8885c422e208b08498213320258116a20)), (0x63893196b5a27475307548a9485815734b6768435402112026390, (packedPaletteRows 16 0x6c4036022e900544049104c84062103102b84844212a0911024080a43202d8114a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x268978115954a35607546645987461989763248301232027350, exclude, exclude, exclude, color 0x2346778b1a598385463a48b705683947679ab37901221016920, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6589743aa9710484608546b76952a9053873a5298231221017360, (packedPaletteRows 17 0xbc006c405e0206881740879804c842e210f102a8485c12120496d0086405b10218116c04)) [(0x790a2a1918bb9a7450b4a5825b435704869547836431221831720, (packedPaletteRows 16 0x7c405e102690134083a024d0082420b20208285c112e08470146680332001880cc08)), (0x5349896478a1093ba08547a68752a703486657284231221016390, (packedPaletteRows 14 0x17100b8041a201d00a6420d202b89054122e0496d00b6405b1011810ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53402a71298904456408a76a8308976395762a8131252631540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8391422a76159765a086479548ab38760455a734a402132652310, (packedPaletteRows 16 0x8c4046101f0417804ba025c412e108d048b8223410ae049701476405b102d8112c04)) [(0x6439713ba2873b7590864519b54a5689017856a95a41212026340, (packedPaletteRows 18 0x1b10058406c044500ae4413210b89004441e210f102384254110a0855024a80a4310258106c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x275410986694546875489b6730491876a39726b031252821350, exclude, color 0x0566819b78233b7950647859b394806797865a4221441071320, exclude, exclude, exclude, exclude, exclude, color 0x14378a8652246908746567b989a6b0356b3579b302112528310, color 0xa9b58637280939ba08645b1a768631a4575b315702112627390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96b8348656b1047473a075468279520795875923a531221018340, (packedPaletteRows 10 0x2f40138809c100d101a810d402b98024882e4217202)) [(0xa89b19745892043643a07546471b570b9183b587b531212028340, (packedPaletteRows 14 0x2b40158802c2036082b010b4808a04348826421320268902c210a084d024))] [color 0x7985a9573b424605a263ba5b1289197b179386803211a023750, exclude, exclude, color 0x79a4293063751b1ab406547b24a965785b3744b301221516320, color 0xb851395698a560468a0945749b62489121a84a2103223413650, color 0x196736a045637958378577924a283546a392182004121416370, exclude, color 0x30401789a76843746a705b612784b016a62b95b221313a62470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b683584937264714765206979547915028859a3a921313028460, (packedPaletteRows 8 0xba805d202e8817404ba012c84121085042)) [(0x0498859772637526451b60595a616749038a83642931212038450, (packedPaletteRows 12 0x4a400d012a8053220b9084c80ae221110878481c142a0857014)), (0x093865a1a352713b4a85b0681ba86b490124829b7921345025430, (packedPaletteRows 12 0xac405e081aa0134404a0134c01a280d12068843440aa1211084))] [exclude, color 0x3787193465a049ba582307aa5202a38595a6756418616023410, exclude, color 0x0a18254762b68054637b65aba1719a8047a8b89331242017460, color 0x56971042829873745908735546a87039386a9a9231241061420, exclude, exclude, exclude, exclude, color 0x082751313b3657b4a6a68507ba8a6172568a269421345028430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x927304864568a67a3185733a79456923780a3576b812421015640, (packedPaletteRows 10 0x2740019009c404e080a810b404aa010450220911042)) [(0x45a68a1798720b7460854775a9410435986395486931212025370, (packedPaletteRows 10 0x2f0411500a91054840e405712088844c240a0843024)), (0x0a64572a457347a9817068938b7284930b5b953a8b12321015470, (packedPaletteRows 14 0x1b40138085a8055202a8115404ba0134c01a440d20258844c122e0845024))] [color 0x3157428679a20843985649a41353a47165478a8061212035790, exclude, exclude, color 0x2753648a87301a8b0654848b76041567a673296351212027380, exclude, color 0x49b5708427aa1392794a87653945b87a83ab756021531014320, color 0x209037565989638b570467681593405847582a8141232127360, exclude, color 0x928435a458577164670a13a769074816a5654a6102332128430, exclude, exclude, color 0x8967a534565413b85737642820873946a78b632014221017950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3145803960695597a934577a563a7429830278b4b481221071860, (packedPaletteRows 9 0x3500aa02248822240d090a8425411160495014)) [(0x086835141a790b4989b2455367246795820752a62921331061830, (packedPaletteRows 14 0x2b0817820aa20250122804d22069083c80ae2413090a8285412120897024)), (0xb157623490695348b83a47257934a60587975a84a381221071620, (packedPaletteRows 13 0x17a000c205e022f00835004a0234c016440b21068903440820a07024))] [exclude, exclude, color 0x74360325a98b8279981b065743209857b6b9758114321064230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a578141609785b3986737932a3684754739836041221051420, exclude, color 0x9b84023a05766794739789a326ab983036a9443112821081670, exclude, color 0x4135279b788b65a4856264a5506483ab6583478031221061320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a4176873052627a0296865745908a37986345a231491041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73439659720438a7108746b864714803965695b8a651212025370, (packedPaletteRows 13 0x5840bc045d020680874029980248812405112098884c422e0905042)) [(0x293789b8a145359867046a4532806753948a85766301221417920, (packedPaletteRows 11 0x5e202690034409a011c880e4207202a8813c242e1081044)), (0x143824695b4a9a675857b397b150586374973ba85302112982410, (packedPaletteRows 11 0x5e102b04094804a011cc00e4417140684804112a0481014))] [exclude, exclude, exclude, exclude, exclude, color 0x28633b4864a9b18a045a73260576384991a8b5a106221413820, exclude, exclude, exclude, color 0x8676b39a0578a4874a37697143a849b02b9a4b0121912462870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x91284370a2a46075a1687268785636845935691445039123921a0,
    color 0x7a6634237987104854908546298a5450697895635a31221017320,
    color 0x9744103a58716282587a76903a6956081a795564581233202a130,
    color 0x21557863a6974a04369085467a648041587a83729831212025360,
    color 0x8a67924806a301313490854729a35079486943684751221516320,
    color 0x687382036a5641719547547259a439a85769a4835a01221016320,
    color 0x8730a42899510939536580462745860a5476a574a431221617380,
    color 0x73596129a3160754a87409246830943a85658364a881221041520,
    color 0x058253674a1697871898406137a42a42580674659612331024530,
    color 0x3a8867499561093593a0754642765a57468635877421221018390,
    color 0x7a84635a8a6329095310874641510397485275485961212027360,
    color 0x91086439635057632a50a9482735a904863763a4a721821481620,
    color 0x2357398a86a401646980455a92808649a5364539a711221053620,
    color 0x297654898a306768107548581691340579645372a931212024380,
    color 0x795aa28783a103446530854629765584069a76986431221017320,
    color 0x6a5710935a7320893645467486a481a3957238748901212427360,
    color 0x0194856768592437a58047a684543a19086276987a31212026350,
    color 0x27576459813909a480854664a258039a457465a8a831221017320,
    color 0x9638245a51a65907346051978a473402968a3684a712821031650,
    color 0x4670894267928151a6358046957643a29873847aa201231517360,
    color 0x953aa6397360284647858046759804153972957a4811212025360,
    color 0x7a3829469630754a30754862985a3508496469a38511221016320,
    color 0x5846273a910983a740854792765a3507486745938461221016320,
    color 0x4795277a61098563408546298656350948784693a831221017320,
    color 0x78864a63a39174034970754692a8532796825a936951221018340,
    color 0x86473945a8390282436580477a603a15476659737a12112025380,
    color 0x06a06524395238a295804748a7584912076716399a12313784150,
    color 0x2765094a465833a755387a98a2584963720a68747312121016450,
    color 0x8346582159046678a0538a25971a9706824367457412123093610,
    color 0x1375a2a72427638646854a56483948760522649589019910317a0,
    color 0x752689679140383540854792a754830a976367a850a1221416320,
    color 0x58a423236067545963a0496a913904758a1857947912812082530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2066 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2066] treecertify1072_2066 (by decide +kernel)

private def treecertify1072_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2471b04356ab9ab854676a54b9675a5276b3289b5610123013240, (packedPaletteRows 15 0x16081290134404a043c8402281112078284c1122048701236804320218108908)) [(0x2391b048365297b7365459b6b7465a6793b8b9275610142012340, (packedPaletteRows 19 0x1d202a808740279104480822815104a8424c122a089502488094340159012c08a5804288112414908)), (0x95ba7124843a0656a5984357b586432768b236a978101210b3250, (packedPaletteRows 15 0x4f002740098806c104e022a4201140884824212e091101246803a8809240c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82967123b9a80753b9745628b6a7a9b68a3b28475610134042310, (packedPaletteRows 14 0x2340054082a020cc01a440d20208a04c241e10950423812540495900ac02)) [(0x236150b2747597589a35942b796a48936b3869476410182012350, (packedPaletteRows 18 0x2304058023a4055012e804320208a054412a1095044a6803320218056b0055101a80ad2414902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x314758052296a64819635a9b93ab56678341956021248013420, exclude, exclude, color 0x086737493819a8a9262806bb5342a90847b6965121346021430, exclude, color 0x43159ab3986059ab282a456a827ab373486ab65120914024310, color 0x3271683aa295474ab698a96b7a9403895426b64015132052310, color 0x681275945367504638b49b4a4b6985987534aa9120213083620, exclude, exclude, color 0xa93b820a48a0657584357287b4978a371564854110223713a20, exclude, exclude, exclude, exclude, exclude, color 0x03486792a42571982537035b8a0374957348156129661013420, exclude, color 0x3174805a307515b69a146b592976846782345a9420213623710, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a67b4a83102899b3771396a97631986a42697a5610242021430, (packedPaletteRows 13 0x11880ba805cc01a4401140b8885c422e208f09056402b1015810aa20)) [(0x43967b4a9370258ab36713898a1561895a42a9755610242021430, (packedPaletteRows 15 0x46022ea0074403a045cc01a420d20208a03c442e211710418422b1025810aa20))] [exclude, exclude, exclude, exclude, reject 0, color 0x04a6878334923109268a469972a6798aa698756112374024130, color 0x3496a0a7956853a759724a9842672357a679656120141012340, color 0x4157b04a9367363a5986315a275bab546b9a756210241021430, color 0x283a504948549b79351b3a871a9b7154b742556310272021430, color 0x4396708a8a1849a28713793a671746a97246856210632021430, exclude, exclude, exclude, exclude, exclude, color 0x51403078956835a8756a49684a3a869442973a7210921631250, exclude, exclude, exclude, exclude, exclude, color 0x9354396a820675b19823ab84581384b59aa466a120512042930, color 0x2734a5669405349857783a68369a859a4a92556110272021430, exclude, exclude, color 0x246bab8903948a397138b9716a1a7b854892a56310272021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16b39b7a9740a34a4b8249a74a97932b6832761b5620161012340, (packedPaletteRows 15 0x46009a81114023910148422404114088213c0922024ac8056202b0095440aa02)) [(0x08aa9362b8214b747656b9a527a75b60a9538a645612134042310, (packedPaletteRows 14 0x2f10115008a20450222809340238901c411e109304246201b009d440aa02)), (0x387960a854b28066a731a967465a5784b7231498b910232421360, (packedPaletteRows 10 0x17101140809804c88061215084a8223b2015440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x3248903171965865a7459a765762abb786542ab120134042310, color 0x29ba9530b7a41216b976945630867463457ab7a015232645310, exclude, exclude, color 0x53103064a87895b784947136baa587434a56889120221731520, exclude, color 0x27456b7892408535498479361965b76753892a8013112032540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x926325a70873a59b759b44658465935b94768b4310112082310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa34570569377269b4183454617b8b4a3725938476b1021202a910, (packedPaletteRows 16 0xae005680271015808ac011d0222808b22008a0442122089102486404310218112c02)) [(0x8352604aa39b2a745976455a628179246791436a6710213053180, (packedPaletteRows 17 0x11c008d0046202f08174409908148082281508498285c122e0897042b6405b02158048a02)), (0x1693b035a2b5706b9762394657391b74323a418585a0412742160, (packedPaletteRows 13 0x98086a401500826013104a8484c2116088f01226404302258048a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7391582ba2604437662a85b85769837a524a65875610134042310, (packedPaletteRows 16 0x7e0056202f01174083a0144c022241310498425c1226089302496404b02258054a20)) [(0x384a9126219b64275738696879a03782697523845605154043210, (packedPaletteRows 19 0x56800f1007808ba200cc02a4415210a9010c421e120f050b8245c112e0854c80b6045300a54416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03524754989b7234a7032681b782670574b8656131969021430, exclude, exclude, color 0x4375667652799a4889483a150497831283ab7a9201512042650, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2457b364a9a575410847336179a57919a352693601212026540, exclude, exclude, color 0xa99b25138335745679a687a908347672a3948b6101252081350, color 0x3b56882a95174b07398a891b674ba9b41376279201612062580, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7431096b6598b57b85327486a4b21385297978355620146012340, (packedPaletteRows 12 0x7c403e022a8101140a8841c21220917024980953400d9014c40)) [(0x7341059369ab387985627486412a585279aa68155620146012340, (packedPaletteRows 19 0x3f002f080f8207c041d202e88074043a014c88022805090b8285c122e0895042a8095b40299016c08)), (0x7248028938b1396695b4ba95ab6489a36b8b35a65610142012340, (packedPaletteRows 15 0x3f001f200f8807c203e081f01054802a01348822420114018240c1115900ac08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9785370a643052445a4659b148a25178613a69788620113923740, (packedPaletteRows 13 0x138809c0435202e810b20238885c422a1217048b68043202d8814c02)) [(0x2a88073995610547536a8969127476389b3918655641225013420, (packedPaletteRows 19 0x57002f0055480aa20550212809540239085c80822201104b88124212e0857012b6805b202d8810c08)), (0x713404b63a7964a8565387b2678a8251b25a78b15b10223013460, (packedPaletteRows 15 0x4e10268803408490104501a121305098244c1126085502496804b20258106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3288b9ab4046a69474986b17b497a321b913b6875620136012340, (packedPaletteRows 14 0x2b10078202a043d010a805122008a054241e108f04456402b1015810ac02)) [(0x02b687b58174a4376a50697a52b963a8534a256b5612134042310, (packedPaletteRows 16 0xc201520268087402a908444822221110898824440a6108304898124320258112c02)), (0x347706842b193a834247a892a846893a7193827656a0161012340, (packedPaletteRows 13 0x17840ba201484022817050b8245c112e084d02456402b1015810ac02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43ba7829084b9ab42987a61a97786b137253656130162012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17975440a5b83a07b9339817a30b8783527ba56242115032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5602148aa64b7a0436574b18389729b68572896589102915216a0, (packedPaletteRows 11 0x2e202f080b8083a043c840e210f09038245c1092048f012)) [(0x18b90576435672a7b89253789a61bab4695378595640113023410, (packedPaletteRows 12 0x8a40450222809730029085c80822815084682834109e0485012)), (0x5384930a27506857134452b76b483ab139816749b820612962150, (packedPaletteRows 13 0x139005c102e022a808f22089084480a62413108484854212a088f024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xba5938797b0639283b38617756a887265a6456a120921051230, color 0xb9354687a3297043655178367a9886a78736aa6110242021490, exclude, color 0x598a74226702b6436573a796b4653a9739a76a4110251091520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6740269187734365a81392547a59a6479386439810221a41620, exclude, color 0x847302a70695796aa9247b4683649381387469b1208123621a0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x732b01b44366829b958a837517a98657282795465650113023410, (packedPaletteRows 14 0x1f40098807c102520268087402290804502a2215090484234122e0495012)) [(0x287b147643509b8b749a93679a53657486593b285610212023410, (packedPaletteRows 12 0x4a401d012a420f20208a00c48062215090a8283410ae0495012)), (0x1a793a9b43507656b28ba67981b2b468a95367a25620113023410, (packedPaletteRows 8 0x4c4025201e440114038885c240a0897012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3756a58489204994268106aa380641589246565112339021430, color 0x127a85443605abab8692756812b782628ba7356370116023410, color 0x283939aa87073891854579a57a64935a6742865140212024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1943859668078a9626584b4aa52493364291745020131a12380, exclude, exclude, color 0x72813a56b70894a7830abab60b64a83a8642756412617023410, exclude, color 0x07b4643767b82157a83509b284a65b38a254756152613023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69b41a53857062b97a7498314b5589374736a8424920112023610, (packedPaletteRows 12 0x6d0036201b040f8023a044d00ae421720208a054242a0a0b024)) [(0x798524a3b8706167ba40973a475459a8252398416913821013270, (packedPaletteRows 12 0xbc4015402e9013408a9082c40ae1209084a828041112048b012)), (0x1957048669473b647a8534487b93b976825631898320112025640, (packedPaletteRows 12 0xbc100e020e8097220a90804502a221509078283c108e0485012))] [reject 0, exclude, exclude, exclude, color 0x493702487936186a8a7693a5683a74a57198356210249013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73b80284489ab5a97175632b9a5a7954b94b31786510221031420, (packedPaletteRows 10 0x1f01074083a022c882e4201140a8424412220893012)) [(0x2675068a5a49b43651b793b8497952a8737a41588910221041ab0, (packedPaletteRows 12 0xac2016020b004d4406a0435010e804720208a01c40961209024)), (0x9457023681b7aa347285b664289b89746719348a3650121015720, (packedPaletteRows 9 0x13a009c1035022e8095220590104502e2095024))] [reject 0, exclude, color 0x2484316ba5705769b5748685249157686894379130223083120, exclude, exclude, color 0x598a064972a74365b343461913ab472954837a7610252021560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b5716a49754b684548029397488a9b0721538679326112072540, (packedPaletteRows 9 0x158803a0445012e804310818825424221087048)) [(0x736840b4606851537a41279156384379629a58465320912792810, (packedPaletteRows 14 0x2f100f8087c011d20028807402a90824482a2209108a84844212a0a11024))] [reject 0, exclude, color 0x60578435407524a6a07687b634450a6883694ba123121813270, color 0x2357067658926945183959478367838543967a3410212047610, exclude, exclude, exclude, exclude, color 0x079568912367a83968a3037a89490786287a956141242021430, exclude, exclude, exclude, exclude, color 0x9656713aa58546b839628b9738259a7293581ab010221081560, color 0xba60554961798946473b82748b7648abab74998120123013620, exclude, color 0x47506a36328998672548645a5a4871175436898210313075120, color 0x04ba933a9885a32905b7165465ab0998a4b5656124162042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x437895013a380a6427876a5996a782967219a6536518415023140,
    color 0x25107893a3a40657614650789872440187559374a413226863120,
    color 0x273410a89984957a486365a465948a26587253a95610123013240,
    color 0x537a102869823a9643a79546954867a492a943784610152012350,
    color 0x2a37830949a745645a8576198278654a96741a985601223013420,
    color 0x17839024a69a3579458429785726935678a673156520141012340,
    color 0x069753756649871514a80a82a45a8290624139674a13221083650,
    color 0x031767a44a594285829a93102385a890754948766512731021430,
    color 0x139784839a2035aa7964258765498679382a57195620141012340,
    color 0x04256a83931897038972745a4567a9635a7316296511642021340,
    color 0x472653a736480692a468935918a9357481783452a801512027460,
    color 0x7a16364839502694587a454a857597a4625743899810212023610,
    color 0x78391072a928434762a5895a6870a973542983a76516164042310,
    color 0x489307586a7a13995a3274867842532658726a755610149012340,
    color 0x1382094626a74955a97a58a76819238a683512696540135012340,
    color 0x9848036a3655a09547954662974421786173682aa120113723850,
    color 0x03a286895518743757602a267a4923706a7482656514135042310,
    color 0x236086919a8576034750834975a48a0754684a254911232521630,
    color 0x0297416334585a97a6828067a8354a705698572a5613412023140,
    color 0x1972058a345a746984789362a1942978623a84575660113023410,
    color 0x182402639a27aa9753a4796539889732673598165640161013240,
    color 0x79a6925040381659a3845628a6784769141358a75a10223734120,
    color 0x3a56174280965654878463987648395a71453a72a720112032560,
    share 0x863778125294320b4952b9a6957a8a5b791463576a10314047120 (packedPaletteRows 0 0x0),
    share 0x024ba3875a93740789695b82546b3549a257398a8910112a25310 (packedPaletteRows 0 0x0),
    color 0x644a7510579280654a396586a3797a84632568970910212823410,
    color 0x624509a38a547a76498546743893726a9239765a5610121013240,
    share 0x0b97768a43460ba6424157487ba8a2691532b918a910323138640 (packedPaletteRows 0 0x0),
    color 0x9387453480567583a493a81a563a78594792a1456120112092730,
    color 0x240236358a397687949578976457589638973a125610142012340,
    color 0x650493437a84729a578152973a63586978a276535610612023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2068 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2068] treecertify1072_2068 (by decide +kernel)

private def treecertify1072_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3579028374a90658a664b037b219410a7897a5b8a915223813520, (packedPaletteRows 18 0x1b02178084a405d0226440d21099013424121097048180a3404ad900ec0845082244212114890)) [(0x254109734398075a868390a67a124b0a68169a844815223613520, (packedPaletteRows 19 0x2d202e808b40219104c5026241310898825c212e0897014b680232029810eb00b5083a442d2116890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x423395a9b7b6468a7574ab6a356508739b826a7012121013240, exclude, exclude, color 0x38120674a4650948b0978166b238790b4246598125331521430, exclude, exclude, color 0x25419a303780657690897a81649074866958386415223713520, exclude, exclude, exclude, exclude, exclude, color 0x354769197985a9175248a28a37b175094258b80012334624130, exclude, exclude, exclude, color 0x49a603212a4a53797043665a871697057825a80312194764230, exclude, color 0x4b73589788a33b729043ba869259b406b562760012151214530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02617937469354846584507aa8675a8093598276b812123013240, (packedPaletteRows 17 0x1540899800c80a62813120988434210e0256d00a6405300ad6016a10a5011a442d2048890)) [(0x75a851630a97b9746530a48296860a48723879a60842113423510, (packedPaletteRows 23 0xe4016900b4405a021500a24405202b8a00c420e120d084b82834112e0856d00b6405b00ad6016a1055015a442d2052890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x87a49345a731879a85189633ba2518644925765020207124031, color 0x324b59377a6674465569ab0a96598717a32549b012124013260, exclude, color 0x86779126a54198b84358495a5a960724835764a062124075210, exclude, exclude, exclude, color 0x39578635697780564493bab21075982841b5740012143213560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x382547a624a058990624874606589a675483189121313037520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a6503b8a4517a4b5917b8712bb6478a7b8a6435601223013420, (packedPaletteRows 19 0x46020e900922069083c80a6220110498480c10a6029301296802320258110c0285802a80a52112902)) [(0x83b736480295127465a59bb57a6903a5651692830602141a13240, (packedPaletteRows 18 0x1f40118808c041d200e811340479103c841e4057108b8244c112a0248d0096403b022d8048908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x3a8870631a6b97465629b91b4a7a84294a8177b102143023860, exclude, color 0x0297483543658ba39386996b4384056bb769465121512024130, exclude, exclude, exclude, color 0x48961547a863785736527b95950b6a56382b4b2103224034870, color 0x8a49a30756926b9256835ba9065487b2518a97b101332825130, exclude, exclude, exclude, color 0x2698631a8507465a79383a21378690974a16870041224143620, color 0x4a87024a63b973365b1852b3917968b353784a6101224014720, exclude, exclude, color 0x54877b14936029a4398a6934075486192b857b8321512027130, exclude, color 0x4576b363934019a5a97ba675075486a91567b97212321016230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a65784967329b094bb813387a665398a12835a643512120259b0, (packedPaletteRows 14 0x2b80154801a014c882e4211120684223402d880eb0075012250112108902)) [(0x01357b4967496a224a38056851b473a09a5b37418921612057460, (packedPaletteRows 16 0xbc805600ae600b220a9015c482e221710438284c1226085501236201b022d8050908)), (0x435a9721368809494a07565b463b7045817658242831212097130, (packedPaletteRows 15 0x56802e8095210a9013c422e208d08488245c112e0294c40a6043300a5404c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x872939a5362013627a60847b65054867584ab561413ba024130, exclude, exclude, exclude, exclude, color 0x8372b61854a96a517b4a18479a7620726438545034213023610, exclude, exclude, exclude, exclude, exclude, exclude, color 0x299870518b0186a7965b7645548790457b328b7143232024310, color 0x278b10636554b4a47897849b085476541a72ba9331212028130, exclude, color 0x13ab6738674bb9490252571356390a4a569237004211425a610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348a7065157502998484b36a26378658470ba6427a12131026530, (packedPaletteRows 11 0x25022e80553009910442416085101286405b10258108a10)) [(0x0a44938b15696708a7238475573a26594a0b27897812131024630, (packedPaletteRows 15 0x57002a9013440aa01148412404712058843441260917042b8095b202d8808c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0147386ba7b923b84382a1096378a08b284a665412761021430, exclude, color 0x048849301569053573647672b4756480592b8ab212131726530, color 0x49378062ab8629b6830ba94a98b1570624a5865112134047230, exclude, exclude, exclude, color 0x837260b1560b46973357254b8a657480a247870412131925630, exclude, color 0x653a5683944a46570238b28b47879a65b872a17012113023640, exclude, exclude, exclude, exclude, exclude, color 0x9b4535a58a104676b247018a3287745687b29b701233192a530, exclude, exclude, exclude, color 0x0638ab7384205b3a3582b457636ab870784a629121412046130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa683589497b0147465247036728b3659819782b55632121013940, (packedPaletteRows 17 0x15c00ad005620030815810ac0135201a810d402390144482e2081044b80a43202d4212a02)) [(0x04367a7b85a29847a518203536a923607b25367a5614b15023410, (packedPaletteRows 14 0x2f00494809a0225009a440d210988244210a0917042980a5320258810a10)), (0x02437b84859715646568597056a93068a1a78243a632121013250, (packedPaletteRows 15 0x5d402e600f140b8905c442e209710278243c111a0248c80b6205300ad4212a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x874900835b321941668506975048672936754a7113242528310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26b56a479530956745384713a94473689849312bb701212023650, (packedPaletteRows 14 0x2300434086a0154c0164215140a890544122204104486405b1021810ca02)) [(0x28a5661794b0794743387a4b7a8b486391863b24a901212026170, (packedPaletteRows 15 0x2e8022900b30059102c8416404d108384804112e0286c8056201b02158046a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x642597a88a705694206583765428037a83a97a4135121013260, exclude, color 0x98361265b5a7934a95836654a1890b38b97517a102723018260, color 0xa318b19069860846b9198ba5065478b42569a50232531a21630, color 0x734516b7b90a51465235bb52a9a379937824aa9102124043750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x398a0a364727841b97290a81698b6a9b267a856412617023410, exclude, color 0x2957826964a5b49a824458a7074863786312964301512078150, exclude, color 0x725676a309a8943289438967a694351483a2683401712026170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12b37734a969546506594a6a42b89ab635378612b502121013740, (packedPaletteRows 13 0x154808a023c481e209108498244411260841014864023022d8050a02)) [(0x923b13841745646508976285961671945a4529737602183023480, (packedPaletteRows 17 0x17a00ac0115022a8057300b9105c842a4055102a82104052a0246c80a6045b00a94202a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x21360583879047a8506b6795056487796812495341212426130, exclude, color 0x2914a632650a5690758896a2370a967389164a5178231081320, exclude, exclude, color 0x78524376879a456036495a245984673968572a6102113023810, color 0x1385668a979584737b667b380953787b2391ab5202121013960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9513278a764653406b9ba39779036a56473a260012154243510, exclude, color 0x14578967368460869ba69a784ba8977a93412ab202121017460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a4217846597a204655b738991368369a4087a52b832115023410, (packedPaletteRows 8 0x6c404e022a810d09038423c121e0888c80)) [(0x18902064953a74b4653b794064b85503b98b27157832121513240, (packedPaletteRows 14 0x2b080d8088a404510228055140a82834122a0895042668053201d8812c08)), (0x53972384a8697a046504a73b16495b7651962a858b12123013240, (packedPaletteRows 13 0xbc00ac4006042e808740279105c412a108d042080a3404a59014c40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4533a857190723284867039a97686478a265498125141026530, exclude, color 0x2706543b818930987074896465589641a962546113272521370, exclude, color 0x6573036a5402985917486896574879502b93578143212024360, exclude, color 0x78026933a7695046554289348113a8795a723b8012145213740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x195a034bb9340677863578287156b85208724ab65624113023410, (packedPaletteRows 14 0x2f10135009a204d0226809140279105c241a1087012a640531021810ac02)) [(0x28b50943a73b8074651a96349b17685a363a71259501242123740, (packedPaletteRows 14 0x2b100d8028a4045021e809140208823440861217050b8225c109d9014c02)), (0x79a504836931567465b9a2234a83b6507a1572938602141213540, (packedPaletteRows 14 0x1f800f8807c040540268113404a9015c441a1217050a8215c04a1a014c40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x96270185ba730aa8687956542a98b1389b27a5b107323139260, exclude, exclude, exclude, exclude, exclude, color 0x0417493a93386529a60895a7827605975a62456123714024310, exclude, color 0x081b35a58964a9437a0a924b240689973562446125613023510, exclude, exclude, exclude, color 0x986a9a532851465647014a86503879327569a70031242123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385b642a9196246556973aa873573950894a38720702141213460, (packedPaletteRows 14 0x708114808a205c8816421720268843c2106084b012b6405b102d810ac02)) [(0x6347ab986210646553987bb5927853b9019834520702141213460, (packedPaletteRows 20 0x6c0836022aa0074803a043c8816420f202a8a054482a2215108a8825440961211044a6405310298114c02)), (0x39452bb85810a46565397ba98757a839016374280702141213450, (packedPaletteRows 13 0x178803c044d201e8093402288814421a121708468283c111a028cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x3845a3b791594659572808ab7083ba19734ab06202141213450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9841783435204679a0954a7387596a0983b79585621612023140, (packedPaletteRows 12 0xad0056102b01035003a0444882e4043102684214142e0857012)) [(0x750360389a6280aa9135a4874675318956085749b914212425130, (packedPaletteRows 10 0x1f400f8802c204d201a600d120688834408e1205042)), (0x32a5490b5769052b9714062a8643708546772ab96812331714530, (packedPaletteRows 10 0x2b40134402a0424c02a441110848810c14220913044))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x630406779a2a08465571489b5496965098376ab113232521340, exclude, exclude, exclude, color 0x41273b989a5474a30a547a874995872bb518956021813023140, exclude, color 0xba4279059683044650647954ab6b185a3786b08112323531240, exclude, exclude, color 0x06a19b7945428a7583780b68b745580aab67556231413023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b78314645a805a9a507283919b690b2aa983b455634115023410, (packedPaletteRows 10 0xb004d40479803c881e4047104684244121a088d014)) [(0x3928147545aa740698b039728690ba9867924b585612517023410, (packedPaletteRows 14 0xf2007880ac205e040f004d220b9080c48062217090484254142a0915042)), (0x24b8a15375a80249ab07583919669085a39b46a25634112023410, (packedPaletteRows 12 0xbd0056401290114406a024c882e42151086842441222084d014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31570a6946536450b835aa1b498b068273461b6781212028750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29473015b58a869703647989ba775690818739ba5641212023140, (packedPaletteRows 9 0x178802c011d4012440710838825c242e1095044)) [(0x530894a3b9712465679085235b78b736aa1478b37602141213450, (packedPaletteRows 16 0x5d002e202b00535008a025480a6281312068884c42262093102684844112a084d012)), (0x39144b288766aa5675902156a340854762816754ba01332712830, (packedPaletteRows 8 0x2c01254026900b4089a024d00aa4409120))] [reject 0, reject 0, exclude, exclude, color 0x1b5734a098784650932a5a47739ba8a398b1785202141213b40, color 0x496a7639536023b0417154a7075486a917452b7321512026930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31724a9ab850b2807247a4b907548698b413549821313037120, exclude, color 0x23734a5b814656ba7159a5625a83701472ab37006124b123460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x951230787a891465649a8086a470869272a17963b731243023140, (packedPaletteRows 7 0x4e0216880b4085a022d009a1215044)) [(0x03589746b14806482b7396a3b2545b39081235b47962121013860, (packedPaletteRows 12 0x5d00560226a01540899802c8816421312098844c40921095048)), (0x7169a84b5209398636a0854ab9808546782a51b9b43121202a130, (packedPaletteRows 9 0xfa007c803e101f010f80239083480aa2089048))] [reject 0, reject 0, color 0x094128a95670b843976b56581476518472b3884132123073290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a245b8482b5a30975a8754b7016585b8a3729a032413723140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62380b973b49a5a870592845763847a0b12a9374a913612042160, (packedPaletteRows 10 0x1b400d8806c205d10228087210589044212e0917042)) [(0x0863952967254b8737904845763a3850616942a55814212036170, (packedPaletteRows 12 0x8a4025022a8091402b9104c50262413108988254212a0287012)), (0x085618a8393677434976206b1a53906ba25a3981ba21512052870, (packedPaletteRows 8 0x4c08450112220909048284c120e0289012))] [reject 0, reject 0, exclude, color 0x27a3186987959468063544837269373512a8956041215023140, exclude, exclude, exclude, exclude, color 0x9732b43a08635872058b787265ab0826687b465141314024130, exclude, exclude, exclude, exclude, exclude, color 0x897056b436a77464062192468ba7490b3b94aba112323031760, exclude, exclude, color 0x67a5ba12974650976359368a83490b25891baa8301282523160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x94874213a3760755178390466259401498aa9865a516223083120,
    color 0x1a47a6083589751465235a698537a7938396248796021410234a0,
    color 0x08479312893773665a5849a05644508972a96753a612123054210,
    color 0x250751690973974465a835a36853a76848413a296801212423150,
    color 0x8a9042137787a64465538940654a8709616238579032121563240,
    color 0xa54712634860719468085695a146904873975a248213232075310,
    color 0x0247896343a3258a575794809a856870596694726511312024130,
    color 0x7249136765780944653682a718a9684a9a9348155a02123013460,
    color 0x937750294a563478a4a2489046508539721963855816112062340,
    color 0x834472982a850679655368a1543176594762514a6903112032780,
    color 0x057248474963a29581605795168685a097398a54a612313034210,
    color 0x6732419885a72465a05348986451476a93957a425a02113023780,
    color 0x64757216a48903a5438370642a6950547899a8753811223056120,
    color 0x85057493a9362704657681134a83a865926871939a01242123540,
    color 0x92580374846a138570a936674a9496a081a892745632121014230,
    color 0x13678a935690246525438aa47185876408a496577002113243610,
    color 0x597a014898a236934a6095478476aa03748267534716212528190,
    color 0x03791894978546a4263a8042864397389a2135766521515023140,
    color 0x37a89147569402679a8230a9a570837a529348576514616023410,
    color 0x36201537978a6564a48961427a989052769a58737801243123540,
    color 0x566a405933271a37084a7687469783a0994372a12911252084350,
    color 0x0667a33952508a974805a95476389064392384767311212426150,
    color 0x3528794a87290824560a93565398a670458a6547a612131017230,
    share 0x0b697634352a07287a240b8998456048797485634812113593610 (packedPaletteRows 0 0x0),
    color 0x239841533485760a7662781978370a69462957438605112492510,
    color 0x87143897a3645564268057952a84a6719713526a6a02123013480,
    color 0x298706894301aa1548a15795a7475468063742595a12323039210,
    color 0x179a576527306a62392a014298a26385758a19268601440319547,
    color 0x5a23848741960465653a9798372379640a1976827602151213450,
    color 0xa7801698449577946453a03569a03a78913785625621812023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2084 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2084] treecertify1072_2084 (by decide +kernel)

private def treecertify1072_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x03712765a2b9845832870569b585a07b6a3b956431146012340,
    color 0x1674b2373804ba495827a7ab19ba973492a8b56023116042310,
    color 0x9583414579a60466079848a369028b5a27835b62311210a3240,
    color 0x659a87a3b8340784906584a6271249a72795494231168012360,
    color 0x0a7925473882ab8438079685b41b307573b9a5642115a013240,
    color 0x023675b7892a576483960174a63a074596a3756124159043210,
    color 0x80a9367456180736a902874456b327952479a67245131512380,
    color 0x182709abb9645877053983871a6a872b93b5656234114043210,
    reject 0,
    reject 0,
    reject 0,
    color 0x3741a20696b9a9b2848b7a6a9347a379826b356021148013240,
    color 0x05971372a8a76652ba43590ab92409789684746132146013250,
    color 0x1479830827259697a4365b53462657898967b56032141013240,
    color 0x04a5662736a51384a5706179849340588219474213182052360,
    color 0x3975a469ab78049b720189665a3b01a957465b816233202a430,
    color 0x3a42872a67986b56440b9877958a3576869ba56021141013240,
    color 0x04ba2a789a763843b6974b079b12097838b6256231146012340,
    color 0x467205a972351a64835845a43989203698a6719012167347250,
    color 0x753806a3b761b463a70644b657904a5bab17805112252423160,
    color 0x02837546b696482439850a9735930a568529756721141013240,
    color 0x843a37949a0256b72708a64a45b71b06a576b562211b3013240,
    color 0x823b04627aa4b695a07691a9579830ba37a9b56421136012340,
    color 0x3549173ba296a547a506446a91072568b9a6368212173053240,
    color 0x07438bb8a27958449a370673983a0978897ab56221141013240,
    color 0x63a072899ab9a3574496028186b58b306ab1707214132462390,
    color 0x398a6042465a72795061952782368047954a8a5121335018430,
    color 0x6a877369b4480a45808627554693a76437a5959221131012380,
    color 0x39841043ba945720856946a38595ab63582baa6221161053240,
    color 0x854953269a07689207158a498508a4363627967121431042350,
    color 0x37598646297a6821b09589583b65b0978b75270021331215630,
    color 0x67843a52940b42568403b6537a7201baa816756132175013240,
    color 0x97752934846a743962874a45b9360875b285956021131012340,
    color 0x74482513a856054306a4886a74058a67637b597132212063140,
    color 0x34151265a768795437a9056a327985a696a4528021234074130,
    color 0x480b987592667b28954b7a4738167b803b75656231149013240,
    color 0x9530a2abb27278408a675835b6678a537865956421141013240],
    branch [
    color 0xba927134877425a87065894286689a3736594480211310a9320,
    branch [
    color 0x0a66378b9cb07a47962ca1532678092a68573421149019340,
    color 0x973523184159487a0468b9458309762945a46723162052310,
    reject 0,
    reject 0,
    reject 0,
    color 0x45639270b904976307588b7b394a6721a4a01123152462350,
    color 0x8253a7ab9690ab630768b4038a67568524b65123112052310,
    color 0x326175769ca3a4389c456809a3b6773596680152182025310,
    color 0x736cb421c809a4760857b763a04c62b6346c1821132472380,
    color 0x0569746bc4b9648aa35883535186079954c81213224031620,
    color 0x367292a49580957808577a20389a685634a81621135076320,
    color 0x893ac19b7057691c785641780c6a97a86cc532612230a3120,
    color 0x7389490860a4564ab7ab66078a941b4738561231223173920,
    color 0xa75383949b975806788a9b980a73552764cb212311205a310,
    color 0x629043a58908a8b50867b653ab04195a248b1123162592360,
    color 0x0767683a993b348506ca88519607bb5678581132252021730,
    color 0x01578b39c36a45a90bb3c56a910c779c65c86132252021630,
    color 0x46752ba98086790867a9b703896452c6b4c83123112072310,
    color 0xa803865537023674610595340931857873271149262491860,
    color 0x06275849b847b436460b7935b2687a5832683231151012540,
    color 0x9578836a40716b194578537a5b680584b6b61412232024310,
    color 0x7635284a79698307689c58490c7a552674bc4123112052310,
    color 0x74493b76909cb5806aac808715c49b358c5b1231223843120,
    color 0x543876745696a380277832b3a8076a6c84bc0132114248510,
    color 0x2c453b7a3574793c0658b8ca0cb57658249b8123112082310,
    color 0x459663aa901759740886530ac16455c316b71234227053120,
    color 0x75923b45c4387a08574988a37905628564a96123112082310,
    color 0x346474613a8961950ca97087539467c934b75216221095320],
    color 0x683957a3561784b2409a825307463598b17933921452104a620,
    color 0x95421a37b96284908578562a73b054a637564a7621131045320,
    color 0xb3527446582a45b0867862a96709ab359a63419021131756320,
    color 0x75ab0628468499a7b25a0627531357863867bb9031124315820,
    color 0x164630822b5abb58a07589178954a026a359278234113063410,
    color 0x0697328528713a87ba0a825945309a78ba89456421931014320,
    reject 0,
    reject 0,
    reject 0,
    color 0x134462b83a6799a8657088791a8a4376725a469023112072310,
    color 0x3782664a8a52987920758a97953087a6b653449521131016320,
    color 0x4b327702585a898a36b654a23984b75aa7b6456021131014320,
    color 0x0844a7325557bb89aa70937614509a7829b849b121332142530,
    color 0x0862537492790498537685739a6852b470465b1142131086230,
    color 0x29089713347a6b5a8a05856829438576165a748013221791320,
    color 0x6235904737085a8634897456856a13907938697121142062340,
    color 0x216654a3457068749755a72430486a5993a54a9031221813620,
    color 0x236585437105946a70469b87407b96589847687131221063520,
    color 0x5834904697b7b280758a7594389a50466a534b422113101a320,
    color 0x82761a493a450a536085791b7870935a4682464523112082310,
    color 0x437802496926a794580a51799056741a8a73956131253013420,
    color 0x6a783087455945b16987b462092567848692794221331016530,
    color 0x49367a1562039760857a549b5b73a946765b4ba221131045320,
    color 0x84200796579033674a387758ba4ab29850859b31122415a1470,
    color 0x96643825458705b84016bb34960b659428ba5a5121332012830,
    color 0x086796237539ab398417b5465430b71a24859a9121642012360,
    color 0x0778238485aa9671a9092ab76a4079384b35756341221014320,
    color 0x073824a662093257489b9678a58963708973a564211a1014320,
    color 0x025796933a04532287bb87a9639b78a07643aa4861121016320,
    color 0x64891023b3a59386a075891a6484a096295b446523112082310,
    color 0xba36197443260847208578a4a04378b6625849872311206a310,
    color 0x104976238504a7ba043943855760394837b1663218921891720,
    color 0x24755b4a592962a3467a739b83749a50b6a3968021131014520,
    color 0x47182395560347b0857a19647034b9862b59489623112072310,
    color 0x622b5486790a8b3187694b820549786b4876556391231014320],
    shareMany (0x038142a88b6670427b79b634b7498a92b809b3785631196013240, (packedPaletteRows 15 0x15400e810530028a024480a204f090a84254112a048f01456402b0209440aa10)) [(0x0781526a8a46b042b9378465b458aa278509375a5631126013240, (packedPaletteRows 18 0x2f010f5007a203d022a809340249101c8426405710828811c242a049301296404b022d4412a10)), (0x8491232a9730566a857364a8b479aa86729269855601143013240, (packedPaletteRows 14 0x231011808ba0455011e420f110b8841c40820a1704878095b202d4416a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5708143370b34654920688b96598537b63785a0221141572340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x0352a4943a6b397a67025b6a182760398765a56421175012340,
    color 0x079b3a2a5214b276ba97595a4a6597b08376456412163043210,
    color 0x0682943b7839074b62847964a8182750ab72556351156012340,
    color 0x8a7918650ba37a2465937b6923576890972ba6a254114045210,
    reject 0,
    reject 0,
    reject 0,
    color 0x275149623898a498780b479a4b7382b6627b356031169013240,
    color 0x972510368746b3549a82590a209a346768924461431a8012350,
    color 0x1875625a78b6949283976ba590235768a976565042141013240,
    color 0xa68120987b92649ba80346b748ba2089239ba56331146013240,
    color 0x7089013a474503a676758867a3248690b9264652211314b2370,
    color 0x02a955aa391788762794065489624970a867a56314123043210,
    color 0x23514a9b8684b49a270b84a6b57256b3a836956031128013240,
    color 0x3879596a82165498a2a5865920386a577a23656014134042310,
    color 0x6358b24a79078269037457642940367848796b4531121013250,
    color 0x0a59372278674b53980b7635482b3096b9a3556812117043210,
    color 0x347802989675aa54890a6246a91235a09893556241137012340,
    color 0xa5740687ba6193594079ab4396b540a34963589112252027610,
    color 0x0a78847732b5a4b3640879b46582a07b46b5a59212113068210,
    color 0x0753997a860b4a539485a649a82b64904b9a656212115043210,
    color 0x7860209a69047834619a4764659b1348701abb4312232781360,
    color 0x0648843643780937635b716a547b8350ba15459112252021860,
    color 0x958a46573b037a87364905853078965258397b7212114024310,
    color 0xa83b698973ab3a55604184561970836a8a63770012252124350,
    color 0x4a581591b363574763089968038795626928b892271410b2540,
    color 0x3974398b1604b89806b79a3802863a7464b8356217129043210,
    color 0xa223975b73783657a486059865568a3239ab756041141012340,
    color 0x47251b8839630ab37ba259a73a25b86775a3856024114042310,
    color 0x78341408590a965a0723652b9608a745438a969231121573420,
    color 0x299775130826a8984305a46130a68479a748656135165043210,
    color 0x8762ba252b7b5a80a856443674a3802b962a356318115043210,
    color 0x6b07975a136895b2084979b5a7982065b2a5656428141012340],
    shareMany (0x21397348689076a4655438756248b01a57648a97b601223573120, (packedPaletteRows 13 0x13a00ac100d20264413210a8901c4096121102458094b20298116c04)) [(0xa377862a46554814b3947683b4a02873965263b8b901a21017240, (packedPaletteRows 15 0x56202b008744069804c841e404b14068844c2416090104498092b201d810aa20)), (0xa45731a267b026b2878b35913572973a856365ba5604114043210, (packedPaletteRows 17 0x15a00ac10560226810f21079014c42221205084982404112e049101256404302258090a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x2495891665734817b3bb452707653948a8b7573106221085620, exclude, exclude, exclude, color 0x763218a8a2051a469483619a58896a259456a56302194043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05437294a6867846185630751398360945a938abba12212053410, (packedPaletteRows 12 0xaa402d101680532027884341222049301246405b022d808ea10)) [(0x073372a4a69950461b5648591b48a43b7506b873b412212053710, (packedPaletteRows 15 0x2e0223008f4808a023500a62811104a8484421260a1304488121b200d810aa10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1245859a739604630769b6971403986754b4886725112043510, exclude, exclude, color 0x280756a18b67059b07197a8506573948a1895ba313221358620, exclude, exclude, color 0x32b780479658946563a983566073ab59a9378b6021121513720, color 0x325686a578074b859a66a3b574936850a48539b421121013420, color 0x85317ab91b946374a20ba418290b7a589a73b70024153243510, exclude, exclude, color 0x04372b5958650468a463764b739ab4505a83bab112212073510, exclude, exclude, color 0x60740a7946598239b805a24b0587394687b951b321121563720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a7542b1ba10651679607828374304a97b5759348b31226063120, (packedPaletteRows 15 0x4f00132013808aa2055022a8049300591024482e120708418123404a18108c04)) [(0x02716283486a5479a5305793a78b539702a897a65641126013240, (packedPaletteRows 18 0x2f0089480ba021500a2404d14068905c410e121708498245c112e049701438095b402d9014c08)), (0x04737428b899a5a97b8930235a71530784a68a375621149013420, (packedPaletteRows 12 0xbc4056082e900940269013440ae121708428243404ad8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x3147908327b65a582b46824749765b3885b7656021991014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b89354614572ba14780a553728261a807b69b828921334074130, (packedPaletteRows 10 0x2f8017480ba043500a6601321028422404a9810cc04)) [(0x073b379285b420286a847ba84b61ba62850967a356411a3013240, (packedPaletteRows 11 0x45201e880f4087a02348426404d09098094b400d9010c08)), (0x0981254684153ab147836032b977650b98a6a98ba931224074120, (packedPaletteRows 10 0x26900f4046a015c48160a0b04878122404a1810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x289a4073983b5726a8974134b7758ba3327a556041129013240, exclude, exclude, exclude, exclude, color 0x8399065a47084b725789371a35564987a056447132112029630, color 0x5639840a658074504398637a65b83a6772635ba221141713240, color 0x641950b87a378b4587a604560a37148979134a9132252821350, color 0x015a64754298a618490b3695479012a58a95679221338084130, exclude, color 0x1a6742a5979466308a22835730476859986378702a141513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a587463905796b4588249647361a90b56a369131225034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08593263ab4724a949b850173b9786025b3ab3565612184043210, (packedPaletteRows 13 0x114087a0245008a4413202a8813c2106090f024780a2404a9900ac08)) [(0x0a5932639b4524b8893750178a978302a944679a5612185043210, (packedPaletteRows 19 0x57002a90174407a02148812405714038841c409a120d084b8280c121e088f02488095b201d8116c04)), (0x0852a397a146b4694937807365a68903725379865612154043210, (packedPaletteRows 15 0x5e08228811408b91054482a2215104a8813421060917024480953202d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0833a67b27698a4ab30a265b74108a6949b7656191243013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x84769a460a28903987a1a769209a38769862456317124043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x647b1394a85075275b5087369538430786486329b421121063250, (packedPaletteRows 9 0xda00ac403602129009402790154242a1093048)) [(0x7a154279635085b871843076296343a176553ab99a01228483120, (packedPaletteRows 12 0x6c405e081f0115480aa2055022e440912048822440ae0491012)), (0x56862710493085945a3a94767258419a765a9438b801223763120, (packedPaletteRows 10 0x1710078104a4035021a8051220a9010c21020a03024))] [reject 0, reject 0, reject 0, color 0x37182046653b5972a4b5387a46788756857ba560211a3013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x630587a57274923464a80b246583a6b7b8726ab101532148350, exclude, exclude, color 0x03a48562764457269304a8394619a0679723556721195013240, exclude, color 0x3462814b7856065979368825a416974573594940012237531b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b743976674180568420589745603a25476a62b49b25131012380, (packedPaletteRows 10 0x231007500ba405d102e808f20238901c408a1215012)) [(0x05982576a388b4742a36402ab8317a34068643b54921175015720, (packedPaletteRows 8 0xac402d201a805330099104c84264045140)), (0x5607783b2ab180395480a26745693a6457bb76a5a624131412380, (packedPaletteRows 9 0xb8809a0244841e211310488481421260893014))] [reject 0, reject 0, reject 0, exclude, color 0x3a752049ba368983a4b876a5819653706813556127124014320, color 0x83947902b647463a8ab6545620637598586a7ab021131512340, exclude, exclude, exclude, exclude, exclude, color 0x04a85745487b363ba73b09ba8630745aba78439221121018520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x59267043332438967058ab47a88b6a24a648989021191a16250,
    color 0x50a7109264b23b678359a4b73678b290839abb9921151837250,
    color 0x317b29b588aa237528a98245403659876583b56071661014320,
    color 0x07482391b65945a6790543b87995607854b828a121332042130,
    color 0x29140315a69689b6a2089274408675197368557351423043120,
    color 0x8426a279093348967308a79a48a078265965451132141067230,
    color 0x637a546a48723898b52709763245867357486b8021131015420,
    color 0x5ba7ba9803579b64057b84563a4097819764a68112242021350,
    color 0x7194078508648195687836543941657065734a6221332042180,
    color 0x247878559604606491539b2860937458b5a4385131221063720,
    color 0x03a8582bb537467b05494563864b70232643849721161018250,
    color 0x598108434b2739a67b390845b30647b928394a9221171068250,
    color 0x7659306458a8a450269369870817569425947a9121332712530,
    color 0x950380746b4a5258a60a319504a6598174a298b121332912430,
    color 0x09858a647539487306bb4539763b90243b46949221151618250,
    color 0x06a3287975ba7951549708374949b0582656b56241321014230,
    color 0x39a6950409a8564761258a87364865a02a57950121332812430,
    color 0x6a02a964705952809b35a84b1b4062a88a9b654321135816230,
    color 0x273407289a7b61b98a09a8b2086a7b346ba3756341261014320,
    color 0x05738a6501637826479957b434a59b207349a49281b21018360,
    color 0x734906862a48673096537a89764b9028b592447521151019260,
    color 0x6977093430854818506a44a906a48537a7659b8132212527310,
    color 0xb7b83642325985aa2b86257a45308976a83b456041161014320,
    color 0x384072992153a7b2840b284760438b754756156153661014320,
    color 0x5954aba62276863854b46b95748360ba8ab6938021131014250,
    color 0x6305840848639279a83a8479197635407362493521172012580],
    shareMany (0x26b339589734198a95a86047a28068539478457ba401221715320, (packedPaletteRows 10 0x2f400b4806a2035021a8057300b9101c480e2053012)) [(0x26981539b087a7497b6345ba58443a2865052b6885411210a3270, (packedPaletteRows 10 0xb04074806a0454881e421320208a05c421e1217048)), (0x8a142a69108696743790a5726b4b09187a6476985a31223073120, (packedPaletteRows 15 0x4680230411808bc0255102a81174044a010c880e1217084b8225c092e0287012))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x316a2784256a2839245954a240a963587935a56081691014320, exclude, exclude, exclude, color 0x43ba595b087a2697b934567584348650523a689261121013270, exclude, color 0x69537b783587a854a9089a3705763948439a7a8201121416520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x236a48045b7576798a4a93685897a329857987256501121013240, (packedPaletteRows 7 0x5e200b04074803a041d00aa4049090)) [(0x275a490276846a49b68a34b7b79343ab9253b2595601151013240, (packedPaletteRows 10 0xb10178087a401d00a6601522089085480a2220d090)), (0x27594a0b3b898289744a65373748b3a92b863b7956011a1013240, (packedPaletteRows 11 0x17000b40178802c103d201a8051220a89054421a2049090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa519235b176b4a197403526a94365a9b7958a68401227073120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x3465a2139a87509527806437785042856a9698a57912143063210,
    color 0x25a94408a7394989277834a865716728a59327656501153013240,
    color 0x24380691469570a7180573869a52440785a385a47811223653120,
    color 0x8374903625aa2464a707a9128979a487056798535621163013420,
    color 0x19a89245273a204876046798538a77068a9237256536141013240,
    color 0x0691a4398357404287354678a87567865909268a5621123013240,
    color 0x71358a9169a07896a7307685584a25016894693a8421223053170,
    color 0x6244a079173065928a96487356458a297408934aa531121083260,
    color 0x2569594aa39076468037193a82548307a567a4856711221053420,
    shareMany (0x06b147a37a49427638a4b0a938b93802ab7872b65621186013240, (packedPaletteRows 2 0x2f800d480)) [(0x1a57872369b6246a43a85b3a81780352ab6b45675602114043210, (packedPaletteRows 8 0x9c4055202681134049a011488264213202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x087a324798652a4956736950a4958165079a838a6521143013240,
    color 0x073932486782a5987aa739a51688490a71545a985611243013420,
    color 0x347902968a67854aa8372065a3910543689935865621147013420,
    color 0x3984275a3056467560a397276a475106894a46958911223043120,
    color 0x701352706894a63574869a20945870a834967a94a921152612350,
    color 0x2a563841649085974a73a0868572409a78543769a911223073120,
    color 0x364714399a7085651a896037874201846757452aa251223063190,
    color 0x0985243667a8a89573108a921a61a89574636a795641223013420,
    color 0x031438265a7062a12957a8479a59a156480758935681423043120,
    color 0x475951185086768463a09582694201a6794a46279a31223073150,
    color 0x651974952a3482827a37408993765a35796a23855601168013240,
    color 0x257a64929878a0a7684083a9476098a5126361575612143013240,
    color 0x4a78128a856570a75645a86957404237689236979631121043250,
    color 0x852763a8493790643057a49475a0a418659a14985812213023170,
    share 0x355604694971834779836067954b0185694487a5a812232025130 (packedPaletteRows 0 0x0),
    color 0x32879629a05a952773405648739604237a9a69585614115043210,
    color 0x4309576829a875628453a0a7946108695a7379a65621143013240,
    color 0x68023939a16525747a4860839a490278a63a83655647121013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2114 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2114] treecertify1072_2114 (by decide +kernel)

private def treecertify1072_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x82569318b4993aab3607581a79bba089673682545627112072310, (packedPaletteRows 17 0x118208c0425202e809522038822421020a13042b80a2340118108b0045104a80912408908)) [(0x8ba241746466729b8307587928539a746a38591451201310ba320, (packedPaletteRows 17 0x17440ba041d012e8045220a90104441a090d042a80953020d804cb00b5102a809d240e902)), (0xa28946143b3197765a07585b69a85079639782544523162082310, (packedPaletteRows 16 0xae0056801f0415802ba404c841a205708408280c12220490c0876010ac0114402908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a68b9483476a95a3097653a4275158a244759a5610819024130, (packedPaletteRows 18 0xb4005810ba801d0206809730069103480ae281712008885c422e2083024b6405b022d440ea10)) [(0x123380a96749b4b546746ba849536a75b2386ba95620121013240, (packedPaletteRows 13 0x178209a2045009e4207202088834211e0a1502478091b2025810aa20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x0387157ba74506b5285463aab49a867026a4b46132183013250, exclude, exclude, color 0x0236948a578a59753a20732596796a25a472956114631021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4769a8b87328b3603276892b46169b743475b56210918034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x862a4289b39175478a09576a3597a382495476835610126043210, (packedPaletteRows 16 0xad005e202302174806a201d022a404111028815c241e1086c8026015a882d4216a02)) [(0x74218035837a92652730986b985b592872967a855641143013240, (packedPaletteRows 17 0x15440ba023488064041140689004412e1095050a82434090e0254c80b6015288294216a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x432807a83691865237546a52249578798463256110976024310, exclude, color 0x0239aa5819b98577a496847565892082475a35631412a043210, color 0x2a0974a65385934654310769b756317a73629a6110242721540, exclude, exclude, exclude, exclude, color 0x9375918749862a70763a5856a86594346857956210123043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa27350377b61894365b9a6824656b23759158a325640141012340, (packedPaletteRows 16 0xae0056802b04118089c01152026805721088843c242e0a1701296403b021d8050a02)) [(0x17538b298390379a686a2542618286a39a7425685604115042310, (packedPaletteRows 20 0x9c105d401e900f4087a0255008e6007202b8a05c482e2117104a88134242a084ac80b6045b00ad440ea02)), (0xa82b9156389037654972b5417282b87399b4a3685604115042310, (packedPaletteRows 16 0xae001e202b0415808b9805c881e4205084982134091e0244c80760413009d440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5368419ba74986450b64977958427386561b3758b820121053240, (packedPaletteRows 16 0x3e0056200e90074082a024488062801110a848542126084cc8066045300a94206a02)) [(0x23b8656aa49649450a983b73ab81738659813726b910212023140, (packedPaletteRows 13 0xf8085a80248816280111058842c40aa108d04856402b0215804ea10))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x714255b3a939a4687413ba97970b53b3587198a012241023540, exclude, exclude, exclude, color 0x36597988a35744520436a794a8a569182a597a6021123013540, exclude, exclude, exclude, color 0xa565837b38914463b4097794252b615a2a9b568110223053140, color 0x364ba098737954698142654b187456957836bb8010223163720, exclude, color 0x1547739a6b946235678b691776425a8534b299b020113253410, color 0x7985687b8a2ba5b0695474a6b59746a846293ab110212096150, exclude, exclude, color 0x57309a76a96468ba471734b5a60b59261837519012241523640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3298043967a157427575ab48b84a9a728699b8a35610125013240, (packedPaletteRows 12 0x3c401e021a9005402491004441a1203048a8123c04a59010c08)) [(0x725894a23976b742750893a5b346a13b267a982b5610145013240, (packedPaletteRows 12 0x7c0435102244131409890044426211310468283410a9a00ac80)), (0x72810472b3586b427660357a3b49593825bab3785651146013240, (packedPaletteRows 16 0x7c04151026808540208a004412a204d0909842441226049301468095340219010c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x138032a2947a46798a689a47968976329651756420131012340, exclude, color 0x0789463b95a42768435761b987327850a63b956251146013240, exclude, exclude, color 0x46903867b92576879590a14546b316483758687110232421390, exclude, exclude, color 0x081a46349604276ab358434985839a50ba38656251126013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7429306523a08485a9ba8919b7a658970a8912b35641163013240, (packedPaletteRows 14 0x1f800f8807c011d4012900940889105c442e1205084681234050d9016c08)) [(0x76394056a240b8b5898257192b4283b70389275b5641135012340, (packedPaletteRows 16 0x7e003e202f040f8086a4035101a810d4046a015c88122411090a8425340298114c02)), (0x8426093a378765a53492b82196a1b869ab3a27165640197012340, (packedPaletteRows 16 0x8c1046022300494804a2025021a441720208885c408e108f050b8214c04899014c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x72383087a246b953469809a50b638a1896a3256441192012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03ba42799386ab26798340ba48982075a1795a865641126013240, (packedPaletteRows 14 0x1a88074083a021d009e420320248a04c211e0a1102456802b20158116c02)) [(0x0a2b38469374902585a74b675a87b95601b852795641123013240, (packedPaletteRows 18 0x2b80138803a8055202a880d408aa025500ae601121019011c440e205109048241409220286c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x934b87626a8924560a387a7246896413689ab7a021143013920, color 0x0379a4b4b8768a624a9608ba620a9889a632756123114024310, exclude, color 0x894b28a67aa790685432567831685771364b95b130224034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0251a898b890427663ab543b45ab32a507a653b85641126013240, (packedPaletteRows 17 0x138807c0155400a8043202a8903c409a1213084682844121e085702478093b201d8114c02)) [(0x7298b395814542760837a663597a6275934768955610124043210, (packedPaletteRows 15 0x5d402a808540289105c502e2401110b88454412e2043048a8125b20298114c02)), (0x924673b8615a42750a3857a37968a276b37956845610124043210, (packedPaletteRows 13 0x138809c104e042e90114042a013484022203048881243202d8116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1787a928565780496a8a93162596a3386a29756430114043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb64287a0358973143908754673562a41b69264b35610218b28170, (packedPaletteRows 12 0xbc805e082f02178083a404d1022204708498244c10aa0495014)) [(0x4a16670aba694329b8087546713988723a9584133b20124917260, (packedPaletteRows 12 0x4c105d202a88154088a02048416404d12068845c2422108b042)), (0xa93246a0b7884314b80865497539a2b1357657235310218726140, (packedPaletteRows 12 0xad0056202b04158109a404d0112600722048845c241e0911042))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x46201609ab5375374a43187ab598a367738ab35012261b21640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b593846968170857a7a82454566a97302134786a724131012350, (packedPaletteRows 9 0x7900ba804d202e880d404ba011480a6120d024)) [(0x15860743a963a8749ab8792445698276a239a6156520151012340, (packedPaletteRows 12 0xac405e040e880b40489105c840a4041110b8485c142e0297012)), (0x360986b2274184754a5460974569a7568a178952b820131512340, (packedPaletteRows 14 0xf20078203c01352026808d40279105480a2241110828425410a60495012))] [reject 0, reject 0, reject 0, reject 0, color 0x7956204948568398a84276b50869756b71359b5123174014320, exclude, exclude, exclude, color 0x067284a4918a097533486a9a952956a0a896556131234024130, color 0x1625a837439a437a58047a54b77582a85721b56023181012340, exclude, exclude, exclude, color 0x396806a8657ab4704b2a545654823725a73487112a131042360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b35970b68a34375042a397834b2589675679218a920141812540, (packedPaletteRows 10 0x26a017404ba0104840e4053120988434241e090b042)) [(0x15ab056289832a87437a62b849a374ab8763481b6720151014520, (packedPaletteRows 14 0x130213440ba042d0116805520208885c4212120708498285c121e0847024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2384867491a569309a567a34957a4518a562465170232024130, color 0x9735768b13943655a206764b38497b8197463a6220141012950, exclude, exclude, exclude, color 0x73186948443752097b6657ba90346554b6293a9021132512470, exclude, exclude, color 0x457036491755aa6b7836a49b3824797135b948b220161014260, color 0x357564a81795398a0748647567a8231a39826b1220131096250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7259367a16a42650396b78a37539b57aa1b72955640141013240, (packedPaletteRows 10 0x2f40178208c0445022a4053120088844420e1091048)) [(0x1798ba8542a442560a4975a4659628a7339527165630161013240, (packedPaletteRows 13 0x114807a203d022e6013220390114502e2401110b8845c412e2051090)), (0x149b01a3926874a53967846579185379ab7326955620154043210, (packedPaletteRows 11 0xe202a90114044a013c880e4201110b8815c10a20497012))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x28370a98b9ba1695946496286483ba741563856130221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x748a1023729656562993845a47a895a763a268976510143013240,
    color 0x35a98403279647867974a8a49582785a9128569365011a3013240,
    color 0x749183629a5087542a80657aa3749306992a78536521145013240,
    color 0x436a291788904287430657258496507985913a647a13251061320,
    color 0x047a83a77915262a589245803654789067a486a76511332024130,
    color 0x3a67925a574984245640836a1879598758a217696501126013240,
    color 0x0231297a3598a068729486a7756a852907a658235641143013240,
    color 0x1263987684a7494275a49553948a8256797583166500121013240,
    color 0x27853539a7994a46017648691474a865336587298a10212023510,
    color 0x347189a376528297047698a1647982a632a368156550145013240,
    color 0x134308699675a24275a984378a576723a6579a166520141013240,
    color 0x02a6839774594a58a6726019845a30875327158a6541132012340,
    color 0x3a25860447516a450879355a71298716a69413727120183923650,
    color 0x3625839a7487247507395aa156979a364894a2565610128043210,
    color 0x2449019a78596335645a071886a25635a79358a6a710221861420,
    color 0x7a133049486072692a84a576a5378835092586a35621156013240,
    color 0x4a925308674157a869065a9454679684231642878920131712350,
    color 0x1a84029a5686279539647aa37897639a898237156540121013240,
    color 0x244a0385893635746791a58672a75a46351a6978a910221071420,
    color 0x147382267a9059a74069858a54706598797256136532141013240,
    color 0x07652a6849853936a483901a72514a95617473659410223178620,
    color 0x2347027598578465a8a4867949539a6758a693125610132012340,
    color 0x7a152493823485674a7856a946736075998567325601192012340,
    color 0x6458038aa95276648739659637879135a32175944510212023180,
    color 0x2539083184679265a48975639a17a658387452965610124043210,
    color 0x7435899822a74265078354a396865a379893725a5610114043210,
    color 0x673a4783508224a5408697a8391720a8392a38655615146013240,
    color 0x320a26697165257497538483a9779826aa15972656401a1013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2116 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2116] treecertify1072_2116 (by decide +kernel)

private def treecertify1072_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x032a72853968b6459a5960a779b179068b6817926431152012350, (packedPaletteRows 14 0x2b40178023a201d00924415202489024092e0254c0285803a882d4210920)) [(0x025a216799b73a8973578420ba8480ba6386425a6431165052310, (packedPaletteRows 18 0x2b40134802a041501066007202b8844c2412088f04248125ac02d4416a10b50132482d2216902)), (0x0352857298a9b079b6465ab8b84143780a3618426421136012350, (packedPaletteRows 17 0x158029a203c8812421520258a02c4816210909098284c1126084ed00758052881d220e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0357a279649155814a4605728686a039794634611322503a120, color 0x02b158924387b79b55730849548049a34872664321197013250, exclude, color 0x8271064363b057a29358756a498a56ab5628434021147876210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb4870116056a56346285778537a8b068357495a221134042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63954a12715840b369085727890a472867a62314472513106a350, (packedPaletteRows 21 0x178208a201d012a600b220b89054442a211308498224410ae0493014b6805b01218056b0045105280ad2096902)) [(0x3a854216815b90876407586ba70498a3696723144925131072350, (packedPaletteRows 20 0x3e0015402a901540259104c80ae280510828825c141e089704298094300ad6014a20a5015a482d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04a79b28a58b992a53b0229a573490ba483a565113741031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9378a629b52406ab3574871304987675a18648b021135615320, exclude, exclude, exclude, exclude, color 0x78a502768a36163ba2490590386a47492735656114592042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0273513b438940b9a758267a89aa6b923407a98b6421167052310, (packedPaletteRows 16 0xbc1056010a810330039101c80a22109090a8422c141e084b01458093301154410a10)) [(0x5731202a89a25896843a4957465b8462a70a89466471163013250, (packedPaletteRows 20 0x5d002e082f008f4807a045d0106404114038885c410e1217084b8221410a6049701438091b20094416a10)), (0x53619a85732b508764208b5a4a60a73689494a366421142012350, (packedPaletteRows 13 0xb820ba204d0086405512078485c11260853012b6405b011d4410a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x026853a74b4a7a34278203848570a364b576319612151068520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x57184a25086367b7b50844656038475a84b5294231132072310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237641a8b59087a3b949268b86274268a982a3475601139042310, (packedPaletteRows 15 0x5e202b04174803a020cc01a440d2027842041426084f02456405b00914414a02)) [(0x738ba295936854458a0b965a5a812a964a2413b86401123013250, (packedPaletteRows 14 0x1f800fa007c403e081f020f802b98024880a24010508822332025420ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb32094011819868a7075657976a0b896ab274a7234132462310, color 0x421567b895a3993260732657b53678148476965102819034120, color 0x53b12899a2a4783ab08547994ab592795438b64201138052310, color 0x3421789a870658946456b957732859659234756201136042310, exclude, color 0x385b7a1163929685083a6a7996b8577825ba964021123053210, exclude, color 0x327216ba590894953472b8b59364b5785426956601137042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2439a1ab86b0567b4358a7b74396278a4a52674b6401135052310, (packedPaletteRows 12 0x2d0016201f040948019803c8826421320208225410a58086c02)) [(0x8a9269811a4056b38454877ba4b7398a6356a2496401135052310, (packedPaletteRows 15 0x16802300554403a014cc02e440521098a04c481e21010442640130119440ea02)), (0x3688512797b045a49b4627b58297a6835729b3685601134042310, (packedPaletteRows 13 0x7c00ac1035401a810330089104c2402088901286405300954404a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x13546689234ba893457a61509386b49428b56ba028112052310, color 0x294a07058bb8437418b975a957a960495762106131232125430, exclude, color 0x43b675221aa6783547358986054873a687a5b56102241031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb3a53174972a80462078a969b084ab75374b83258925112053410, (packedPaletteRows 10 0x2f40178103a401d02062113084a821332019808cc02)) [(0x36b7aa39b6725746158490895098b465352436879714212023610, (packedPaletteRows 15 0x1e2003009550049102c80aa2815110888404412a205709086025b00954214a02)), (0x85917034b6798a46635980a472068945735b86747421123053210, (packedPaletteRows 14 0x2f100b4405a041501066017090b8423414260854c80a6024b00a94214a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b0924ba355694683ba8a517906854348a61595012243183620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24bb0495a7663795637928b085a30a62875172565631149012340, (packedPaletteRows 11 0x17002b1009408b9805c881e421509038425b40219014c04)) [(0x48ab06b9352693798528649054a90386ab516257ab31142012340, (packedPaletteRows 13 0x98202c08452022880b4088a013c882e420f12078123b4009900ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4238306797859786b5926b941978263a6b537560211b5012340, exclude, exclude, color 0x572163739509b6745a86075b6a90b8a723a8b8a231125013260, exclude, color 0x93a484b6b27b6a489079a84813709852863ab56221136012340, color 0x160a625879274359b47659487859b0234379859023116836210, exclude, color 0x3281734964742b859768ba5b8062b5747b98364051123053210, exclude, exclude, exclude, exclude, color 0xb4a0a9582b68345b62864907ab0869a51625756331142012340, exclude, exclude, exclude, color 0x04b7923a9b68574794a6046562709ab51527358361153013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0423185bb739b78593a2906a92980a3457392a485641157042310, (packedPaletteRows 11 0x5e2012810f402198044881a2117090284254141e0244c80)) [(0x08263875974a94b5a972504a6195027362361a585641138012340, (packedPaletteRows 16 0xbc101d4022901144069101480ae2413090a82854112e048f012b6805b202d8086c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x02a8486a9659098b2792835a43b78a6074a3665112349031420, color 0x092287115aa8073b98527b5a9485a0473a2b956341137042310, exclude, color 0x092185b75b87aa35790b89394025b747a239b5624113a042310, exclude, color 0x08269711734b5a8268a7a54850a637a36b27556341152042310, exclude, exclude, exclude, exclude, color 0x037a8548491404a579678689735a80316827556225131012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a513a4083b60745745b929785782a960b8279532b21143613a40, (packedPaletteRows 11 0x1d402a8813408aa010c809a280f090584234141a0846c80)) [(0x986a73905a22ab4530b2496ba1b089465b83165a0421163513820, (packedPaletteRows 17 0xf9005c404e009ea0114808a203cc01e280912078883c421e208f10238483b201d808ec02)), (0x16409306a622984570329683a5974306838a971bb725141813420, (packedPaletteRows 15 0x56201a810b4046a013c8426241310878482c211e0a0b014b6805b202d8088c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb253a31374908a6774986a946086927b56984523562115a043210, (packedPaletteRows 14 0x2f80178807c0806012f005550089103c842a2049044682104051e024ec80)) [(0x327919b58a604978806a7565704a32769783a6925621138042310, (packedPaletteRows 10 0x2f1007820ba401502124417090b8424414118096c02)), (0x035982127690a98b2a456bb4748693a50748ba395631152042310, (packedPaletteRows 14 0x1f0057408a9103c809a2811110888424111a084902428093b202d808ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x534178b6058b78678b0564a90837546297543a6231126043210, exclude, exclude, color 0x2634aab8579563a95109b201975846845a31bb9106223163820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa51629747ba38093a604ba6784bb0984572475636721123034910, (packedPaletteRows 11 0x56011690074405a045d01066013220289014422e0897024)) [(0x1795a7b88a55806b432074963910649735846573b924112062510, (packedPaletteRows 13 0x11880aa801d022a6013220990154502a2405110a88454412a2045090))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0757153034686a39b864769726095413428b589912218425170, color 0x0717a5b349984832958a270b576403594b8a33922115801b470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x588705394a6941379765847a26413089328a4a9012215625170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0234486775b850a26567893bb8a1267809b713655631125013240, (packedPaletteRows 12 0xac104e0092a005402a9104c8092280912048882442220855024)) [(0x39791538b86086ab4740529787a20753a67a29485641136042310, (packedPaletteRows 10 0x2b0407802ba404d10268103300a9105c240a108d012)), (0x0a689473795840274545963ab9a12678032ba8975631125013240, (packedPaletteRows 9 0x154808a2034881a4053120b8844c41121211050))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0283749387986b925a650177935a90424675965112346021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x239a09b5340657ba64378ba26497109ab674547151223013620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7519a063b3894675248b706470874659385362799321142082510, (packedPaletteRows 10 0x2b2015500198054502a2415110a88454412a2057084)) [(0x35ba1867908aa79b7032ab6438b70346924389764921162052810, (packedPaletteRows 10 0xf040b4405a042d01168043300b9013c24221091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x85933968a81b5a7b547745207a93861a32b78670122b1029350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a4930b4b475ba4025936a071568942ab985776121332512830, color 0x217690a5ab38104b7184659048b5a68b56429b5331242926310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27941a658ba54978803974ab7075b392a384b2755631128043210, (packedPaletteRows 9 0xd48019804c8082208d09068424414020889024)) [(0x926b87a677baba835206b8465138b507a38a12570401132512360, (packedPaletteRows 11 0x4e802710138205c084e012700454804a041d009a4409108)), (0x461785a53079b84a39807a98720ab8654739a6455621123043210, (packedPaletteRows 10 0x2b10178206a40350206601722088a01c44222045024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b0749838695643951a5733698b7406943a2774101252123650, exclude, exclude, color 0x2543743a065b65884676b2a546b87087169437a101223813520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x425981032a9879824a37566a77a982654374a6285601153043210,
    color 0x25aa9983476097457686309a7850728941328a676431156013250,
    color 0x715a893269a0658a54640738a4097586152791486421332082530,
    color 0x03a82459978768a93751703a296487a605964a986513241021430,
    color 0x2871402a65a0969385496728a68a48560783594a5631132042310,
    color 0x348a17952a78506543902a87a023856a479236a55614197042310,
    color 0x352a9047749078684a68a44658a39657017863a99521132012340,
    color 0x70a40935a5458046837a9429492781a5036582716811223173540,
    color 0x4691a2a3a7589846307865749237596a4853674a5601128043210,
    color 0x83270945738a636587246a504589076a538a92875611192012340,
    color 0x2838a07947906554a6936894265148790365784a7a11223013520,
    color 0x397620a58a345387057698564a489602162148a37911423016250,
    color 0x478325659a402a9790a375839072a395839a58745611124043210,
    color 0x56a168a44a98403475098153783203719647295a9312265021680,
    color 0x3774106865805a92a74a397889593a780a8392455621126043210,
    share 0x38870249593658765aa42769515a683904a613759b211a4014320 (packedPaletteRows 3 0x1e80032007820),
    color 0x069a1392a8372478573a9085639702a6872a85946541154043210,
    color 0x049786345a897a8262a074465135760983871a255921132016340,
    color 0x03149aa5796742783a8590746689034a787593a45621125043210,
    color 0x65287014938435a46857391089a06435a98a56843912271021670,
    color 0x35199287432840648a27a496a766387957a965385601152012340,
    color 0x28764238a578a557a95a86956134069873a617426401132012350,
    color 0x84259037a87016644a385959a37a2985073685a16912241013740,
    color 0xa89560344071367923675856a4725698074528698912131025430,
    color 0x92633118705724a6497058a898042967337a98467a51125043210,
    color 0x822053957394675a08794a74813678095a9316825641162012340,
    color 0xa96028789284875a5609374651407a92892713a40531163413260]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2120 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2120] treecertify1072_2120 (by decide +kernel)

private def treecertify1072_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x129b842379b6a984657ab6374a5068275a5726b35630141013240, (packedPaletteRows 13 0x17a001c0115202e440911008823c241a0912c0856012a80892414908)) [(0x42712013b6aa46953885abb95217895a2389a5b45630194042310, (packedPaletteRows 18 0x1304178082a405d020a8051210088234242a090f04438213c091e028ed0076043b00ad6004a02)), (0x482270168a7349659396a819528b97582783a5645630114042310, (packedPaletteRows 20 0x4c1055202e808520208824c242e088f04268125c051e0256d00a6041300ad600aa20a5015a482d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x386058067ba455284279847a2b657894b7436b4110323136520, exclude, color 0x3269854b67498726aa765456530ab8ba853128b110132025360, exclude, color 0x26a4957354a94463b6a735ab038657b61a92597110272023140, color 0x2a48176268548a993853975a09a827752936456130174043210, exclude, exclude, exclude, color 0x196827855a174a8469729856a20895b74563865330197042310, exclude, exclude, exclude, color 0x13587a609ab47623796a984780195464923a806220113483270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014973a6ab329069378ab1ba59672649ba04b2a95613241021430, (packedPaletteRows 14 0x1e809121088881c4222120f08428243c111e029101286402b0221808aa20)) [(0x23b8a049b9169aa8b575ba95a6814587b69467285610242021430, (packedPaletteRows 11 0x1f000ea0074803a201d021e2201104a8120c051d8106a20)), (0x0748b285b853a46527910aa719519ba708549a7b5612393031420, (packedPaletteRows 13 0x158082a8034882242092026890144206108704268122320118096a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x324979568a6752884a7a9845105748a94783556012313034120, exclude, exclude, exclude, color 0x35a83a128974965b2659648124609538785646512013a042310, color 0x367558098169782b918474753104765819645a9210332425630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x247640987861873574ab6589a5492a567b135a685630131012340, (packedPaletteRows 17 0x5a002c4016020b0049480ba0154842e205308498225c10a60493014b6403b021d8054a20)) [(0x8459bb783167912475a5691983603856767239845620124043210, (packedPaletteRows 21 0x78808c105d40128813220a9083480ae2817120a8885c422e2047090782454052a024ac8056042b00a94406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x769288a245b3475ab679172604ba622836a7456130138042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a055049b1247b48aa9844567869a531129a3856910232b21340, (packedPaletteRows 15 0x1f001f00914808a043d0106404b12078423c091e028ec8066023b0095440ca02)) [(0x43719968b28a4785b327b66980b5276987326ab45610134042310, (packedPaletteRows 15 0x26082e90154403a02148426281311008824c40aa091504486405301154412a02)), (0x7366ab28934189a93429a84560897a36582753ab5410172062310, (packedPaletteRows 15 0x3e082ea01730069083480ae281712008821424120916c80b6023300ad440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x572709b6a32a598954b456130679a8841a732a6310612827350, exclude, color 0x486b0945148b6367579169672378b94575b48a5120221071460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86a39245741a56461795523a9067394589584716b710221083420, (packedPaletteRows 15 0x1e8023010d4806a044d008e4207202088254112a0854c8036045301298056a02)) [(0x217743aba3956246b9859b4580689745368357948510212063710, (packedPaletteRows 16 0x2c404e020b004b4401a041cc01e4407108088254242a109701468094b202d8110a02)), (0x3755403716bba4466183279658249765aa9682759b10223053410, (packedPaletteRows 16 0x8c021e00869011404a9015c5002209510288425c1222089704288124320218108a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x96345ba81a175a69b7a296065739485b931a6b4320121063520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32880247a477b95b4a4a8b17ab4ba958137963a26510132012340, (packedPaletteRows 8 0x3e00152016440110478214c04a18112c04)) [(0x723902463b98a359ba45b8b458118b9653aa85b26510142012340, (packedPaletteRows 10 0x1f800f9007c403e081f010f8042a404c8402208cc08)), (0x23870495a92163579a46b89647aba526937876b96530141012340, (packedPaletteRows 14 0xb01178043a405d01022091102a8485c2106085702486805b20218110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x62340633798799a8706815465914803778539a8112552021360, color 0x1398ab67244a36b9856a651905693ba45246794230112052310, color 0x36877588942b6465936b694a92a0b457a398445110253023860, color 0x137882a79b524975b349b45702893b57a9b1865430121013240, exclude, exclude, color 0x732b79158a5584a4b38a4b910392a4b52487a65190128043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72594096634a183aba17147560837ab6489643755612852024310, (packedPaletteRows 16 0xaa201500a64211202b88834242a0901044a82104052e0256d00b6405302158094c02)) [(0xab8264714718a3159a8b715b2023967853547ab65630254024310, (packedPaletteRows 20 0xbe0056202b01158046a805d011a6013210290134501a240d1080882242422091104298094320218110c02)), (0x218904936753baa77419854b6b378459649376255610282024310, (packedPaletteRows 12 0xbc020d2006880340808825c212a0497014a6405302298090c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a707982189538a4957a4687b9435a78879524a6510132042310, (packedPaletteRows 13 0x17804ba021d00924201104b8420c122e0897024b80a5320198116c02)) [(0x72491ab238b25b894678a1987087b6923398264b6530114043210, (packedPaletteRows 11 0x3e201f04158087c012c8826420b1200882541216048cc08)), (0x2377baa9b16956a34b729856b034578b68b962a56510132042310, (packedPaletteRows 15 0x17002b1007402591024841e4041104888154242a108304848093b0211808ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3268951a74a4895a489975048329a5973a68265120136042310, color 0x7926aa96815438ba115869304956a828b53a656014532042310, exclude, color 0x427b8893a564a387a71b340346287ba863b246512016a043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71a038644570395372b80694857260738a563b578921421516240, (packedPaletteRows 9 0x15a009a0454c02a420d20238881c422e1217014)) [(0x2316947bb8aab683957816476890583716967a8b5910242027a40, (packedPaletteRows 10 0x2f10135003a401d100e810322008824c40ae1095044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25759a8a86984763a796143a0a9637588452646130212023510, color 0x397587a872a19b3249a425676a349870a953756041661014320, exclude, exclude, exclude, exclude, color 0x4730246a86187698589a327a96a849769a35756310221013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4389026aa341986b47719b27ab6b4978698b75435610223013420, (packedPaletteRows 10 0x2b10075006910448402208f090a8420c122e0883042)) [(0x8a9b728665b174274ab59a392b50396574a975865640121013420, (packedPaletteRows 13 0x11a008c4046080f010d480aa201d0226440f10808820c10ae0297012)), (0x781a23b668a418a1759ba3b267509ba673b584765640223013420, (packedPaletteRows 9 0xf8808a041d0086420320208824c242e0913012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8b573a66a9a393641852984692308a421358914051221085360, color 0x690328779547545380428396538b69a71649585101221463720, color 0x24565b71a578b4a386464a28746b509763145a3081221086720, exclude, exclude, exclude, color 0x7332791a8955a964a85a9831098a232856a4965140125043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5984730ab98274a25b198a45608a915373a2718b6710432b21340, (packedPaletteRows 9 0xb8805c014d100e805122019083c481e2117084)) [(0x19743249b78a1b29b885766570576384948b6a915630a21013420, (packedPaletteRows 15 0x5e2007041348039803c8822420f202388804410e2057090b84234122a0889042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37874966945a653927a456053a79b421a4b755a120131024360, exclude, exclude, exclude, exclude, exclude, color 0x785038a9b71642a1b3728a6817658a68a457156420523013420, exclude, exclude, color 0x63842974273a3787098456859730641934a8650021551614320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17390a2498b6ab892a8b42657b4a385696395b145650121014320, (packedPaletteRows 11 0x3d402288094087a023d008e440d2020882441222084d012)) [(0x326870a9a9828936b28742756056387a4179a4365641551014320, (packedPaletteRows 10 0x6804f300b9083c482e221509098240411020297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x563629ab7514375b5868136a780463a8417329b120182032750, exclude, color 0x4572948a23636a786a993725019578b3763a465180214034120, exclude, color 0x247875ba8399ba364a84650386b74935298b756190112042310, exclude, exclude, color 0x3b94a3875a9568679426576079a385179ab6456081221014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1379baa8b81793b22497427650a93467b67a38915640621014320, (packedPaletteRows 11 0xe080e900744069015c502e2101104b8815424220911044)) [(0x183ab8937693a872267a425670739ba647b64a195640121014320, (packedPaletteRows 14 0x2710114808a204502228091402b9801c880e4057140b8905c442e2101104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8275433495067b80467347960657485986741a6112382021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27a07681869a98169158473458a0679746a2856431232024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x16227045aa97a34539a9879847598217583716925630146012340,
    color 0x174580736a6829a392a5429a539547a6896a48176520131014320,
    color 0x03128247a987605a698a64967a247986a104a9876513213034120,
    color 0x134738622578a9678449a6a9531a2359892815635600146013240,
    color 0x3278926a619a484a3756984560835a964968437a7510152042310,
    color 0x8597a209976314a65884243a50576384941867a56310221459720,
    color 0x6975235838aa624679a52a17501897456853a4914910213063820,
    color 0x3179849aa9835a388574425670645389a71643a96520261014320,
    color 0x72a2084993685356a7485714967a172893698a626530145012340,
    color 0x3487047a9261565a623889a52a1985746763198a6520143013420,
    color 0x437a02988351265475a26987a9145a768a8673595620143013420,
    color 0x736a3991285a58674965a24810472693a29a45676510135042310,
    color 0x46210289687836357453a997a12a34759619a5767a10248031420,
    color 0x213a037974a15498758165a73266897135964a876540225013420,
    color 0x28a301564769a73a58749a546847a359669473255610212024310,
    color 0x3947027a78486a53869524567a584369791685345610291014320,
    color 0x187a07499a52832665a8426573478a65995a63175620131014320,
    color 0x377a28695819a85614a72465705834a7991a37585640221014320,
    color 0x2983085635746162a9792a9a378578a693447356a610121047520,
    color 0x3a54028778694aa79686434675129a587295136a6510123013240,
    color 0x4269073885627178a9956a546538a94673497582a610132025310,
    color 0x43980273a41651645a872a897769a845337645818910221063420,
    color 0x766a05285341423924768394a598a467394a7658a710121038520,
    color 0x58377993a463a45878252a958023a8579892a6746510114042310,
    color 0x24097887918a5a924a6398a45a253678971365986530121013240,
    color 0x632a67457783945838565249a875039a4a8394510910221a16720]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2128 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2128] treecertify1072_2128 (by decide +kernel)

private def treecertify1072_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x40a8b375762596b74a167290a3894540b689ba846012331241530, (packedPaletteRows 14 0x23400b40489804488264057120184814120a084b0245620430225440ca10)) [(0x1653879ab20738a4b32095844971584095a985ab5623112042310, (packedPaletteRows 16 0xac1035401a900d4406a0435011a804f30039013c481e220f10488125b10298108a20)), (0x34705927762406a9288695a11853b6908b758674b012334145230, (packedPaletteRows 12 0xac105488024213140a8904c42221205042681253101d8116a10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43518a859b0a738b9620ab5479bba0856694b2585612164042310, (packedPaletteRows 13 0x7c004c101d200e8087402290854482a205309076201a881d4206a02)) [(0x498a9028b3175b85372076547683750696b42a385612164042310, (packedPaletteRows 16 0xad00260826a0134809a204d02268055220a9081c412e1211024a6205b008d4412a02)), (0x3a4176598705b749ab908254b2a79068a283ba975612134042310, (packedPaletteRows 15 0x57000f040d5008a4034c00a404d12068883440a6120f024b62023009d4416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x23817a9a9a469a87b438697b45b97084b357956013128043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x174983b2a3036589b62754659a7b5783647269b85602114042310, (packedPaletteRows 13 0x38087a401cc026421112038815424020897014a6205300a94414a02)) [(0x4381372aa709619ab3265481a6bb983676b429a85602184042310, (packedPaletteRows 19 0x26080e90174043a013cc026440f14078903c422e208f102a84804112e028ac4056042b00954406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a317ab8953834652754a1926743086926a856402115042310, exclude, exclude, exclude, exclude, exclude, color 0x23a5791560782694a48a664584397538a75419a101232081360, color 0x60983a05249a971758043867075846279486a8a121332672930, exclude, color 0x193819304b3835746b7678a1a786b97a42b98562021a4042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72318365ab05ab46604789b681797065a5497a138a21123093520, (packedPaletteRows 10 0x2f01054085a01342412048d01256202300ad4210a02)) [(0x7389a678ba29504550ba261b93a04586785269b3a623112043810, (packedPaletteRows 13 0xfa007c200e021f004d500ba40248826420310858485b02114208a02)), (0x67437286569b504510439885b740a4765b938567a8132120b3610, (packedPaletteRows 11 0x3d2026881720228a01440a60913044b8092300a94212a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x15734ab922698457983b0a8315476585b79426b023112053410, exclude, color 0x7146897b65320a20954498a6058746367a4989a212313038710, exclude, exclude, exclude, exclude, color 0x16053379645467ab9525791a287056ab59473b9024113263410, exclude, color 0x83702565a9a8445398017b2791856a17943b5ab014223173420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x234b7172ab0a6b95406357819b59502787523ab95693114043210, (packedPaletteRows 15 0x1608230107408b9083448222115090482844121a04890124601428829420aa02)) [(0x19465ab876028a96407356b83152507b8378b5495693114043210, (packedPaletteRows 16 0xbc0455401e90134089a0254c00e4055110a88414412a205704828123b00894404a02))] [exclude, exclude, exclude, exclude, color 0x896006b2a38b5935a2490456ab946814382767b213151482350, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74b413ab96a545379649a76105276832695baa6201153073240, exclude, color 0x7946275a885357468a13953684039765293649a104221061780, exclude, exclude, color 0x18837a2a924760a63799731a3697a8697a82456402114043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x764a8324b5209695b70935844879113086738b565612175013240, (packedPaletteRows 12 0x6a403502226013220a90844482e120504298125340298814c08)) [(0x0687b372a4375489b5459ab094a611306782b8a75612185012340, (packedPaletteRows 12 0xbc80352026810540249085c5026211710498241c108a0250c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x129984b677a3047390476b8ab8268679b2b1956323141012340, exclude, exclude, color 0x429a634379862672a37848a4511870955a97675012153013240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04b839a4a185b97352546806924a068bab23956312195012340, exclude, color 0x18809376b022b4a3ab48697a6879ba80a281956432191013240, exclude, color 0x938197905a8a8634026571765937065865a395624211a042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86b92137473450a6b50657174b85249787583a64ba23116082310, (packedPaletteRows 13 0x118206a404cc026441320228841440aa048101496805b10258112c02)) [(0x17234036b49768a59b8260698540ba185285793b5643152012340, (packedPaletteRows 16 0xac100e0207004f5007a404d101e810f4043910244822121305098225310258114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8796045923568a78306574651a30485a8391414221147072360, exclude, color 0x762a48b93109a5b76b4485970756488346157b9351183073620, exclude, color 0x04398756b9575a3267ba1296360ab5b7a624956142137042310, exclude, exclude, exclude, color 0x796903aa4547635744890b3a29051867a95262b112234071530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037a834676152b45964780b49a6580762295b1a36821193023540, (packedPaletteRows 14 0x2f0107480ba0444c02a421114088904c4422211110218244c051d810ec02)) [(0xb93560218704a845287a9579832359760a6487131521164043620, (packedPaletteRows 13 0x17c00bc805e102f020f808ac0135402688134025901142429880cc02))] [exclude, exclude, exclude, color 0x183017a9765b760b854483a1a460272576ba356243125043210, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032696ba194375a848ba908752a280795a4b95865613154042310, (packedPaletteRows 11 0x5600a6a00740269103c48262103048280a4b101d8104c02)) [(0xb23a173b07439a6840825671a98680ab984526975652114042310, (packedPaletteRows 11 0x5e10270417810bc0446008a810d404991054842a4046c02)), (0x1246b3a99ba073b8408256896150593673ab26495652114042310, (packedPaletteRows 14 0x1f04118082a043c880e404f120b8885c422e209509088243b101d810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x982b64a3045a65925109868129058746398a75a141323031420, exclude, exclude, exclude, exclude, color 0x0756a16849475893076a739139706a432a69556212154043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x972a103b6b8347a47608954647682b94017582933b12215095160, (packedPaletteRows 8 0x9c104e021e9011440a89044112a0497014)) [(0x43a386a7652043b5410895467a649180a97982535712215098160, (packedPaletteRows 11 0x5e080e90074083a0254882a4215202b89044420a0917024)), (0x348b689ab819702a3b07954696b43732a9857183a421125075260, (packedPaletteRows 12 0x3c8006041aa0094404a0234c022440d120b8480c121e0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5290b79767843b56853a2073a890921a7654411261ab052630, color 0x0a175894386439384685790349a1795373154b9221126067280, exclude, color 0x451768a3678916a52368489756237085a3957b5021124043260, exclude, color 0x134b948567b789b206348a471668754983a4796023112023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x370597026a18945a6320a675456a680798139a74b924131412350, (packedPaletteRows 8 0x8a014480a62413108284854110a0285012)) [(0x04b9a4359a81963a49752064685267058175a2395b23171012340, (packedPaletteRows 12 0x8c20252022881730039105c842e4055140a88854422a2091042)), (0x03ab6a82941874536b84906545626908a7158392b625131012340, (packedPaletteRows 8 0x7c014d200e808b22079013440a2120f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54605ab68929b71138490274086745846295779312213083610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a370b4890265ba4783a938597935870b9728155642151013240, (packedPaletteRows 11 0x56802f0051480798034882a404d12048485c109a0497012)) [(0x174380a99626a582086439b735835706a692a3155642151013240, (packedPaletteRows 11 0x56082f01115007a405d021e8049220b8844441222057048)), (0x086118a3b92975b2a94036375614370a593625ab5642159043210, (packedPaletteRows 9 0x158108a404502228091402691054842a1209024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x027196b91870645b498256a7815867430354b8975632139042310, (packedPaletteRows 11 0x56022e90054082a013c88124213120a8845c242a0911024)) [(0x03611b8778b9948a2975a047581a90458b5837a45623152042310, (packedPaletteRows 11 0x5e008e8809408aa0234c01a440d210690114241e0885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x69529b639268ab22b15a0a81b50587463b6a975141343031420, color 0x1a7498530bab8a54927b5274199738957324a56032115042310, exclude, color 0x18564ab2498679257609871606754843586727b302113253410, exclude, color 0x1b27b958a74a94093a73981587a925a54372b56023114043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x05936a847881756a9358069726a46205772351941423141092380,
    color 0x3955074667420824850679817983a8a0964a6452a811332127530,
    color 0x042a8536896187349a2740a97a624708619a78355693151012340,
    color 0x0678a680a9920a3569481765456735840231547a5911232421360,
    color 0x61285374965790a97809843489a056847784a1654a21332052130,
    color 0x293807a634a610450593686982770596a48619575a11223783120,
    color 0x18a7985a97642489405367a731556287932967a86503114043210,
    color 0x1847032849a957689490a56475a6836a078a39175622131012340,
    color 0x937a1408457086867935615267a69a238284639aa501234124970,
    color 0x0593923686184a454680a27a2193a8069a5817636721154043520,
    color 0x1a4982850791968a2046957a694570a48423578a6533162042310,
    color 0x28708a7143a706346565309856a4906937a983249311252421750,
    color 0x04a852938a71609764469a583a78579a019526a36523141013240,
    color 0x8a56439a1707419547a026484567309a531872596922131082340,
    color 0x79a560314645584a02845716489359a7683a67199a21132026340,
    color 0x4357a2617049356469407818a75083675867a5129a21132082340,
    color 0x1489879a067aa3697025645a918360958478a6596522114042310,
    share 0x637b4a2595859737692483b0a94b3580647728b9b812141012530 (packedPaletteRows 0 0x0),
    color 0x496887649a058a34a5a092542967301682a513965612135012340,
    color 0x236885a3a417944a96a2967489a36087591527385602151012340,
    color 0x9a687983a7056254304197875a454096824376854213212053610,
    color 0x7237045a8a424867a048966539898605729683755613151013240,
    color 0x8541231a3897a469297a806748197548672396a45603152042310,
    color 0x498237a230717496086a94278599506a765a39825613154042310,
    color 0x78035a691a62276480397535a7997605aa1298765642141013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2180 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2180] treecertify1072_2180 (by decide +kernel)

private def treecertify1072_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x594866ba4570a2132434062a65b07186495a358bb812813035920, (packedPaletteRows 15 0x4f0026a0134807a20150226804f14068901c141e090f042a80923021d808ca20)) [(0x0362767445b49aa3695b0395ab7194560788b5677a12113035420, (packedPaletteRows 13 0x178403a0114c00a4411202688834422e0891042a8124310198110a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x84a577475216035820685a68590384676b184b9132132067350, exclude, exclude, exclude, exclude, exclude, color 0x3b756a945709224a543962ba5807649aa365919012113436520, exclude, exclude, exclude, color 0x806408946a342258750499625896504839a56ba112313536120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb96251a8486027379b0765a852454a96889365147a32131098320, (packedPaletteRows 14 0x2f8017a00bc205e022f00534082910044416108d04858120405198108a20)) [(0x1b326384748927a58907566452a47653898a56145702131014320, (packedPaletteRows 20 0xbe0056082ea017480ba2035022e809340229104c80aa2407102082844122a049301296201b00994416a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x864a654b837922a530785578435ab653287647b102112064310, exclude, exclude, color 0x5983127844ba74805677a548ba79582378954491021a2052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x5269398a71430735404686b54051398784b75b9172162052360,
    color 0x02a7a369715b78b6b904563b406a75b36524a56412132042310,
    color 0x629a850581907b57305964653076249b764a2ab324131412350,
    color 0x32164975a056878929a076798a635ba7b3621b0412342831490,
    color 0x3819273b9a09a4608574a97034a8b6682793456412162082310,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x08645586431909a64237aab573a694504396559128121038620,
    color 0x6781529b990a7237a0685ab8a56b97573862449312132056310,
    color 0x163269475802739827547958439a76a7856149a052131086320,
    color 0x4037a588b5046632079a73612078a33812476b7125814632150,
    color 0x7a55a4b9663394a076887464b3a075b32687448212112075310,
    color 0x40ba758a81692836b5b089a72864b0a9576ba60312145235410,
    color 0x80a964a59731945b20aa75348ba09597b352820112342536410,
    color 0x30794b5a8182667960756b745860b18b4793560212343135420,
    color 0x689047b130694a30875ba248309756a15b8945a252141618320,
    color 0x268b5496308a734764309a73708396519582b9a117242021840,
    color 0x5308945ba4978279a3706a524790657a9623860812113235410,
    color 0x9746751ab083bb37a356956ba8579054983678a121223091420,
    color 0x8a0528454b546a7b903368190684baa42891660912562132450,
    color 0x738659a6980385b092a46590a38b67a2b781614215132062350,
    color 0x375bab4942b1692a46046570396ab1258731969012532157340,
    color 0x5007a94719573b465681086436405879a576448123221361520,
    color 0x578a297933560439804686874389577923145a8142112052360,
    color 0x3667795b750484648099860514879684593a7a8123223013520,
    color 0x9a8b2643b43a469075857a7380a9b6b83a72449612112087310,
    color 0xb89237613408b47086549739045867273ab64a4612192782310,
    color 0x860a5a8107997b879b646563b7985039572b858215132062310],
    shareMany (0x07356317b9154884680948a97248ba093a9235649a21521043270, (packedPaletteRows 13 0xfc007a4054809a2207108a8810c109a0295012b6201b022d8052a02)) [(0x0a123469b218378b76099548269b3a07837945615624551014320, (packedPaletteRows 14 0x2b8015500aa2055022a8051220290824411a108d02486205b011d804ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0817469a9859246b16528739478065173546956232731014320, exclude, exclude, exclude, color 0x9a8005473944629606a2780418965737649a886121323731420, exclude, color 0x58733248949702a0685a645309a8471758624b4612312076130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0197ba289a6885ab26044257a37468095b8631795631721041320, (packedPaletteRows 15 0x26020e8097402a88854412a204708468245c108e049701296042301114408a02)) [(0x13763759b208a9282809859479046835748673155624151014320, (packedPaletteRows 13 0x158203a4034881a420920278904c212a0494c08a60253008d4414a02)), (0x02a98716b584a5396a204268534b08a691935a6b5631821041320, (packedPaletteRows 14 0x1ea00f30078903c441e210f10478811c2122084ec0876023b009d440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a84671a846396807587b993ba5076269537478121232095310, color 0x1783064a879252a85652b890435a8748a571656324171014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96771820a34093345a0856b18978604ba972b6845b32112472310, (packedPaletteRows 10 0x1a900d40879105c4222108904838122b1015810ac04)) [(0x1b5696a279394084a308575a2b62034ba96a68144b32151012350, (packedPaletteRows 16 0x8c103d202e88174029980348826221310898813c21220495012768043101d810ec04)), (0x5977210a6b308489b308564b682143689a7a5974b632115475320, (packedPaletteRows 14 0x2304055009a404d022a8045300791004840a2415042080a5404a1880ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa307420954593b75a085651697ba3097276b489132112472350, exclude, exclude, exclude, color 0x17597a354468954628ba2817302568792b65746083114023510, exclude, exclude, exclude, exclude, color 0x90721a0533754649808561579a639057a2694ba432112672310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b024ab486a49567980a79188960b743962a7b4b032112732610, (packedPaletteRows 11 0x46010e88074083a012c4816048ad0056202b0215808ac02)) [(0x298b7053611738a6081a417b583a450793947a255654292024310, (packedPaletteRows 12 0x9a803520268117210b9013c441a1091024b6204302298090c02)), (0x12887b3aa76012980698b9a6745b083673a6b5915632551014320, (packedPaletteRows 16 0x7c8026010a8109404798044809e2409104788124212e0913024480a2340118108c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x025568b9b37a2b5a79046571306ba8687a31b89132182076350, exclude, exclude, color 0x28564a349819b798aa9b253045a971173b94556013228013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a2b51b540273540867652a84763a9b59b86714a102131786320, (packedPaletteRows 20 0x8c1036022300938024a021d008a4413202b8a05c442e211310248422c1082029301246204b02198094c02)) [(0x483526ba109376a8085769745a74058b6385b9249512162074310, (packedPaletteRows 14 0x2b00855008a40450216440720228905441060915044a80a5b102d8106c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0248ab9157079859aa3b78975483a0483a29556312142032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23504b091a0675847a7619a7b239a4638b06a845b918221871420, (packedPaletteRows 10 0x1740075009a0224c0164413084a8244c091e028f012)) [(0x0978352187276064b84a7b53b4a1649b870b9a46a912332061830, (packedPaletteRows 11 0x452026880b408691024841e405710218422c120a0843014)), (0xb268493059068572ab14698567393ba6780a92483017521781250, (packedPaletteRows 16 0xbd0026402f08178084a8005100a808d2206901244806220910848825410a60495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x08563474659274aa806397587832a064b364764121521083250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a570826b72063854a38744951a6ba53076b34859342112057610, (packedPaletteRows 4 0xaa0134210a084d024)) [(0x267b864045159ab8673590a9b279b631a548916b0701224134620, (packedPaletteRows 14 0x2b011540889801c841e40511408888444222208b10298420c12260487012)), (0x15493028b92784682a075685b79a6509873659149642131015320, (packedPaletteRows 9 0x75007a0124880e2407104a84214122a0895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45780563b9aa54b08439832423509a62a3159b3161221096540, color 0x07218ba297067b3a89b8592a978350b31958756341251041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a88561793712649a570617996a45072b37598a2921343035410, (packedPaletteRows 14 0x2b40178028a8025009a441720288904444222111104b8815c10a60297012)) [(0x64a52069b71a84394a08579727453a0b651a68938732131015420, (packedPaletteRows 9 0xd8406c101540129009402298054840a240f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8a4a94356689461185926a305a4287723584a65013219023410, exclude, exclude, exclude, exclude, exclude, color 0x537862b46695aa2512840157a95163984673570031724134620, color 0x738264a46a895418079ab7198054a364b793a50031226136420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86957034b436173206b724895a975308443978b15612581014320, (packedPaletteRows 14 0x2b008d4802a0435011a805322099083c422a2095084282454112a0495014)) [(0x786332a4ab2019b6097bb5489907b635848679a15614281014320, (packedPaletteRows 9 0xf8207c041d4026808d21038901c40a61085048)), (0x89a52043b3366789798042879096b873513745865614221014320, (packedPaletteRows 8 0xad004d2026805530069103c842a4043012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x21373756b9b78b285495688069374ba58413756041921041320, exclude, color 0x08758a4b397821ab02497b49b05738a34b58956312591014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0156b79383a0274648363864579856430654317aa421521081720, (packedPaletteRows 11 0x4d201e8097300b8a05c482e2217108b8825c409e1091042)) [(0xab57766316902341089395a343074956a49135a784215210a7620, (packedPaletteRows 9 0x15a00ac1035202e8817408ba0225009e2109012)), (0x018579b36340984aa7692465749735a6037861545621521041320, (packedPaletteRows 7 0x5d2022601121039013c482e1095012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0382bb84970399a81174568597a340a42938756712552042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x05978742a826309a68856a32a57436a587047a596511241031420,
    color 0x473502046519488735076526a97a94068a869134953122187a320,
    color 0x937a60a58428175a96049646563947018425139775112320243a0,
    color 0x214573a879405938a59aa98729a36574886741356501661041320,
    color 0x591309047a286a4667808a357078364594278695a613212523410,
    color 0x895a1a2313063748086769a517640839523769845442152072310,
    color 0xa869617a4a2093736258071754805397486825649432112085310,
    color 0x91a8243956a608837657729a4475093a6357a1946001221471320,
    color 0x03a62894948561755807791a4a45370866385724421123206a310,
    color 0x1959036a2486837a0857764295a7890463865714a742131015320,
    share 0x0486629046ba3835745a79238b5a875946393a689b11221531620 (packedPaletteRows 3 0x6101f0101804),
    color 0x245713944a8570a63808569a5240659477819a346931221071320,
    color 0x25409a37a4748136145806789639580a789756240811232a25310,
    color 0x1743a25993803a86027a65a877094a358894a3155624151014320,
    color 0x0382187935a09a526752479a874635980a9136485621461041320,
    color 0x49902a2a164868410875a7159735480a65a876248531232697310,
    color 0x36287086a54591543a89509342a072963847436a6912171042750,
    color 0x2004816793497367955806168954a60877596284a832112542310,
    color 0x6779a32859904538574607546063948a52a841398512112062370,
    color 0x690a25395470a664a78582574461078593875a949713223813620,
    color 0x37a302946865895a28607528a4053786a98467355614121014320,
    color 0x3996a14582171478a8355a794780563942785496650120242a013,
    color 0x274389598061367a08579a46574508396a8352946912142072310,
    color 0x8740a37908329327a961246893945678065849a75612551014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2192 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2192] treecertify1072_2192 (by decide +kernel)

private def treecertify1072_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013376ab492840a78498136583949758620824765621551021430, (packedPaletteRows 16 0xbc4056082e900f30039103c441e2117090b84214122a049301236405310298114c04)) [(0x0a4b3766582835972410a9826974928106779a6b5631545021430, (packedPaletteRows 17 0x15c00aa8055102a8115404b9804c881e4047120388434240a0a05042b6405b102d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x69875987231605984065845a8704356717594b4223141012380, exclude, exclude, exclude, color 0x01538769a79486a9610a32958460739a7496856221341031420, exclude, exclude, exclude, color 0x34b98a81b0796ab7421987963a480ba2676456a102331271430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0685976b39862074374b59a4b5715427390259484921118085260, (packedPaletteRows 14 0x2f10158086a4035020e420711098845c212a0907012364053102d8114c04)) [(0x0942a3435869507547a6988267318794260ba6755631215024130, (packedPaletteRows 16 0x9a040d01268045202a8a0544822211510438485c10860489012b6405b10118116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0235a9681a06847a635784a9958724a03756956142173043210, exclude, exclude, exclude, color 0x04745398730a627694839875159862708297556621314024130, exclude, color 0x798914a3012a62830979567803785a166859456421564034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0732458653a897839b1973a027a93b012a898ab55641245021430, (packedPaletteRows 9 0x158406a403d00864215140489034241a1097014)) [(0x08436a7753a97527833894a0926831082a7b9a825641515024130, (packedPaletteRows 14 0x2b08174026980148812404d1406890344426210d104a8245c10860497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0834977563970a26828961a7389a867068a2756141342021430, color 0x04378995a95278338a460a2368108267896a256641515024130, exclude, color 0x48737620597615b239086a869356b8949864539102712452170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x019827553aa75664abb674103ab8590647a764894921821081520, (packedPaletteRows 13 0x15840bc084cc01a4417210289014440e211709038245410ae0297012)) [(0x0958783a35b764647526407a8a315a240384b2533921116062570, (packedPaletteRows 13 0x15880bc203d402690134409a022500ae280f10828485c14220917044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x127436a2639a556a8403a8761457384684562b3087112042510, exclude, exclude, exclude, exclude, color 0x154348978869063577069244650a326795618a9225131012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a67b8a94b173812432079294587514a0988743a5621553034120, (packedPaletteRows 12 0x9a4055021a600d22069083480ae2817120b8885c422e208f024)) [(0x3a17485b8107952664805929638805961b7746525621334024130, (packedPaletteRows 10 0x2f1015500aa4055022a808f40219105c241a0a11024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7494a4637287262a906bab68916875094396a75821313034120, (packedPaletteRows 6 0x2ea0154081a025d00a24403024)) [(0x06568594973bb32435806228b7419865074a4b877421113036920, (packedPaletteRows 11 0x5e0826880d4086a012c8816405112028844c10ae0487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x037864b15a763598720599475865908a58963a9221131082670, exclude, color 0x862a484a435756a396256a27198650473546897021113038420, exclude, color 0x2ba5836a9478a1895b484a253047589695b3a56031221041320, exclude, color 0x01a9654354283b78067678b976985014a76835b221513036120, exclude, color 0x038878673a35627a06554a711542a083952a469421196052870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1349726789a05946352a5764597182637a88a2696503114042310,
    color 0x39004787a6a9855874129057716852690146423a4621313532870,
    color 0x4138572a2420699864791369a853a965478754865601271031420,
    color 0x3a856086924236748597409a5471045798379a820421612735160,
    color 0x0237851a961964a747963a1a894957a86203a6785682123043210,
    color 0x7241096653135a9a78408796a86478973a0628955632145012340,
    color 0x042589614868a429a772907a35993607548a74365631521031420,
    color 0x037878484125a0a99375a869437429a6170a52945611235024130,
    color 0x05873a3234788a4929875041a6976908a34943566512162042310,
    color 0x807a0a3465934667895207983564719857046654a421312982130,
    color 0x076883914825103915934a567a948269a80a52985641235024130,
    color 0x389505674662a4a9872718a0a37407a9865897565611332021430,
    color 0x0837842742599a16425a602965763701a59a96385611384034120,
    color 0x0867498a34a57952a2908723568954a7086863955611321031420,
    color 0x788491522960a326307268921a70a3795416734a56419a6031420,
    color 0x65490422438a25725a307694a8791a75068981755613163013240,
    color 0x15544796a303869768803a17a397840953636745a621221051420,
    color 0x38754a3936697084a79618a25831749825a298a75601246021430,
    color 0x63967a357828705904813a8a1494098a37634765a912212064710,
    color 0x178a43995856a35734687a68952726a1980247855601234024130,
    color 0x13690455982a75a2a0276386a9457684091378544a21813036520,
    color 0x1aa48738027968a38067533956a9760a8142976a5641212024130,
    color 0x89724a8113a09a5802a95727958607a4518357945641323034120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2306 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2306] treecertify1072_2306 (by decide +kernel)

private def treecertify1072_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26437b987918a343760a84b6ab857b7395295ab75610146012340, (packedPaletteRows 13 0x5c002c4016021a900d40288420414060903044b8124c04a59008c08)) [(0x38b623a78a1a974276098536b7685a2685797b2a56101b3013240, (packedPaletteRows 13 0x98208a0114c012440912098810414060903044a8122320118808c08)), (0x26737498521a53437504a897ab926ba396293ab55610145012340, (packedPaletteRows 16 0x8c4035401a90174046a013c421e205108408280c12060897024b80a3b2021880ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x145738372807b69b542b6a8b6498634726a5856032115042310, exclude, color 0x173698982754275053764894163a7968a638956240115043210, color 0x13406b2987a9368a409a8ab7848ab03692a1b56432161012340, exclude, exclude, exclude, exclude, color 0x9383a9a744258567408471b4b9798a352857a65110232021340, color 0x1a90366855727893074a8a478678306582a1656432121013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8aa12b763305464890657519a824a95898b35644523116082310, (packedPaletteRows 16 0x7c405e102f04178089c013d202a441320208881421020293012664053101d810ec02)) [(0x143972839a675bb5a3097828914a8239b827b59a5640115042310, (packedPaletteRows 15 0x5e081a88094044a013cc01a280f120788404141a090d044682153202d8106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3046137985ab64452906b881b957942655624897b520113823410, (packedPaletteRows 18 0xf10158403c081e0082880f404590154501e1095050a8243c112a084f02476403b101d8114c02)) [(0x593a17476b0786452803956b492b2596439578468420113623710, (packedPaletteRows 15 0x2e02028815300a908548086210f084b8225c092e028501236405310298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9375a8619ba21454325756482850671857296a6023141073940, color 0x83a978b681759526a9079256467358a19568765230121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x291667ab7834684375054b1a58b1774a968a84278910252021650, (packedPaletteRows 12 0xbc404d402690074405a041c501a205708408281c120e0887042)) [(0x258679a384076843751593a4b486aa37968934b66910251021750, (packedPaletteRows 14 0xb40058402c043d401681154044910448086221710878810c24020a09024)), (0x0163207768976ab458a89b24457633548708a5b75921312432160, (packedPaletteRows 16 0xd0006102f04158109a2034881a421120298a024422a121304898224c10ae0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb36497217a086179aba678b44652b9740814ba925a23131042360, (packedPaletteRows 12 0xc204d400e805330069104480822813110988414212a0a15014)) [(0x1b982a4427849769b5037856ab3736a49374a9525650112032410, (packedPaletteRows 13 0x5500ba4045102e809740269101c809a24010508824441122084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9740a86792a4738a4064949886109aa23916756113232021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1ba70817958925b69067854873136b074632457a5642125043210, (packedPaletteRows 14 0x2b4003880ba805d020e8097402a9805488264207084882234108e0293012)) [(0x13b7081a922965a790637848ba17a80b583925a45642153043210, (packedPaletteRows 12 0xbd000e200e900f404b9804c8422404d120a8483c111a0493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x19377a78a08658940269596782697aa23956856243114042310, color 0x2956a8b48436945875a3a6498390a61743269a3051212068150, exclude, color 0x5a31b269324760769b49657a8629534398a657b120154043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3579162b05746a834865a981476a863b226349879420115082310, (packedPaletteRows 8 0x3d00550116804f220484804142a0889014)) [(0x1957369b8674436525b8907851bab697464832570920112472610, (packedPaletteRows 11 0x1d402681154049a011c500e2207108a84244112a0495014)), (0x35b6172905644a837845a981467a8436224379866720115082310, (packedPaletteRows 12 0x3d005501168057300b9105c842e404f090984204142a088f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x20415b976a945b5a3406894554ab6737b6849a9130223763120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x195247769436537086a683a456a379a49865209820112a32510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3728a59269513aa86309285474648397694632876510175042310,
    color 0x874a33526905683a9726571756368395a592814341901120a2870,
    color 0x246a13737905a8468305a77a5266781549815a465910223863120,
    color 0x368215387a9742670a789495368a9625374289a65610154043210,
    color 0xa68534a935719024768047a547a98038a59978635612126013240,
    color 0x796845aa9701433a5906576427853497813a98548522161012360,
    color 0x1465389a73529645034a6769218754a6898a67428a20113023510,
    color 0x2369281908464375a789255a781985764745a3966510132042310,
    color 0x2350908a96758a34650a1756865494a8079873246711232421350,
    color 0xa297734689508614a923804745783a986361524a8901512652170,
    color 0x483a15997a0938a67352876416579368a83652a96520114042310,
    color 0x8a34162965704275506849a194808246a65489a779231150a3210,
    color 0x26087435a0393465891037938a550687a47958266a11242721430,
    color 0x84568a26473a614303759675a693958749a537282910212045160,
    color 0x074926a6a983455437a601797239138479557463951022613a420,
    color 0x2943739a84047667a885649a5a93861579a615325610152012340,
    color 0x2493138a5669803867452a71a9489374647526395602115042310,
    color 0x435825997a06786435a68172635a964576a137948410221013920,
    color 0x8372263985a9a5640498674795637a2956a217835610148013240,
    color 0x82a864150398457a2695479472a716498376491a5a10323036120,
    color 0x9a04a728197885623086946835a256097a1279655643151013240,
    color 0x6813aa98015737459576248279629786a73692a85640135042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2308 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2308] treecertify1072_2308 (by decide +kernel)

private def treecertify1072_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x384a726b891059498a0a786426767a02839973a55621134042310, (packedPaletteRows 12 0x3e005e202e90114088a013c482e121708468223409158816c04)) [(0x7a2838643b093b654720b56497118509637b69785614152012340, (packedPaletteRows 16 0xae003e202aa009480aa204d022a8095402398044880a220710228481404899012c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x37819aa23429548403789657274395a6862a556091168043210, color 0x7320862351a4569570a87a768b6370a59a28656414192012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2478029196708a9563b679a5663a82b40389a7425641137042310, (packedPaletteRows 10 0x12810740289105c442e1213024b8095b200d8096c02)) [(0x2697384834b8a0953a5ba14561a09b386ab386240601252124350, (packedPaletteRows 14 0x1a901744079803c881e404b11088480c212e090302446403b101d808ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xba83086790435a647b65b88146a9b3736541896102227137a20, color 0x07286b27398b5689786a4b4890673b63b794256341112042310, exclude, exclude, exclude, exclude, color 0x03237885998b0a7391b76682963580726943856441217024310, exclude, exclude, exclude, color 0x37562b4702869828916465183469709687312a2041532174350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5948a2727801b84570a9b2ba9387095641a594786923141013520, (packedPaletteRows 10 0x171007404a8a054482a2087084380a332019880cc02)) [(0x48652379573745a40269ba75610ab39546924ab5ba31112062370, (packedPaletteRows 13 0x11c004c4045402290114408a04450122804111008281c10998092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9258aba1760814556a03476a04329768846271a323151043250, color 0x014859a5638206a974a79547a39650923a47556231818024310, color 0x2736a951b80950a87656b9409b7683852697456341125043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2635056467593878ba134750ab680493716b83299714212024850, (packedPaletteRows 9 0x154088a021c8806221710288422c122e0857012)) [(0x0328ab08349586746546715067b57042318b49721912919572360, (packedPaletteRows 11 0x1d401a8115300b90154502a2415110a8825440920a17012)), (0x0698270749865b4369573620ab41504ba89b5a943921112452860, (packedPaletteRows 8 0x6a4045101a811720288a03c21220857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x058931847759a4358751036416045873a3769b9612229461820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a8782b9a104b476a04b68727a6078ba8ab73625621134042310, (packedPaletteRows 7 0x5e200f04135009a204d0226804d084)) [(0x1825b38985036749357069a86baa0b98537a96525624141012340, (packedPaletteRows 15 0xe100700534808a0445008a600f210b8a05c482e2215104b8813c242a048f014)), (0x0a697824293a70b74a18ab6992626ab8083b79425641313032410, (packedPaletteRows 8 0xbc1055022a804d22069013c441e2091042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa68928a13953b57672096b4569b3078a138267150601442152340, (packedPaletteRows 11 0x56201f02158026a024488224207202b8903c14160893024)) [(0x3b59947845267685a50b714656830179412743860701232124350, (packedPaletteRows 16 0x3c10560426a011480ba045d012e805521098a04c44262051090684254142a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3983792b06597405a68a85025836a787a652356241114043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0537264b187949839a6850746a48093678639a526b211a2072310, (packedPaletteRows 7 0x1e8016a00b4085a025c242e1095024)) [(0x0178b4a629073a698590a6465a48693b756932849231212584310, (packedPaletteRows 12 0xd0006012ea015404b9803c881e405714038905c44162055044)), (0x65a4763b108a9ab42b8064843087b463947362ba3921172082710, (packedPaletteRows 8 0x6c102d4016880b4085a022d00a6440f120))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x95a29743680a52445678a56708523a73456a9b0021114639210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5761a36921208589574957456380479a16397248a701232481350,
    color 0x769844045aa205a501a793387507839462356a849816212326510,
    color 0x26719a8a39839a3745a28778530467a8984273965601162042310,
    color 0x0849928a73167043767a65282a9529783a085a496531154042310,
    color 0x68272939437304a56895714561a70593638697525001482162340,
    color 0x2134a697a950488507a45945636701a9895813268961232021340,
    color 0x38795a26104795784a5098625083956a274983a65621134042310,
    color 0x29067438a367803475481953a7550a819675862a9311242521640,
    color 0x2356370a521849694a70826a46578961494876218a01532147350,
    color 0x048a79347a6974a278152a90823805a4798546235631616023410,
    color 0x396424792659879656a071456103847597a85324a801232154360,
    color 0xa03585070394586a6249574657643a890943a2681921112862350,
    color 0x735a89541826827a2647a046530741968a4863716901532124350,
    share 0x20587a3438359084699601b461a07642813328bab912519762850 (packedPaletteRows 0 0x0),
    color 0x4238692a36075395a8805729786305876297651a5614149012340,
    color 0x6956247a2338a9854683949574a807635142385a7301112052690,
    color 0x0a348407282976659571a061850673a484738256a613212593410,
    color 0x941928aa367387464580267a93a258497625378a5601156042310,
    color 0x79a8651a054337982049874619a30784684237955612165042310,
    color 0x98365157a749649a09a2684258a37205473a48655621136042310,
    color 0x58096a6339a58543647280786907458a317538494321112072560]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2312 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2312] treecertify1072_2312 (by decide +kernel)

private def treecertify1072_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x73298abb181a4669734269a8b170392ab482698b5640136042310, (packedPaletteRows 11 0x3f001f100f8043a0144c022240104426402b1009810ac04)) [(0xa37605b78619b8437698502b97580239657b89765652131012340, (packedPaletteRows 16 0xae005620070809820ac0456010e804922099082448060851024b8092320118808c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x238657a1754798b4b5a84b37072a3b48ba28756130125043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x756b134a5b98024528366b29a09a7856431468798a20113963720, (packedPaletteRows 13 0xfc007c401e0096810b402b9805c842e404310818821424218808c02)) [(0xa2451a63b709677b47826159b86b4a395b2943a69730112025310, (packedPaletteRows 16 0xac0446010e901140459802c80a22089090482804111e049701246402310118110c02))] [exclude, color 0x78a03665940681792a7b8152394580237549656241517023410, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x23155696a0794478678b95a567b38969743258b13021202a310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17576b80256ab764884b57481a536b256489196330212024370, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3769217a850586165aba279745381a47935538414a20912092860, (packedPaletteRows 8 0x3c4034842e1217050082244092e0297012)) [(0x7a456483b80695536a1967b972392035874279488a10221371560, (packedPaletteRows 12 0x4d0035402a9015440aa04550112440d10818484c212e0913024)), (0x765aa4745729058439346b98a140198365716389b320112827540, (packedPaletteRows 9 0xf8086a803502164055140a89054412a2045050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x769bb832a9843678b7696a4704869351389b4ab110242021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3957760b4206856b894b57817431369582856143a502112382670, (packedPaletteRows 10 0xf10078209a404d0226804921078905c21020a09014)) [(0x9b64769a82067535784068814a313794527351495302112842760, (packedPaletteRows 12 0x9c404e08270117500aa405d102e8117402391004502a1215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4652769657395874aa7485189a0481569a84538120123016270, exclude, exclude, color 0x72a392b03a6654949a8819aba5893b398624556140152042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1387945a924802b29a645a715057639485a968722460112a76910, (packedPaletteRows 11 0x5e080ea0074403a0144882e240d090a8422412120857024)) [(0x4a561b778202349a4828abb3a854ab67369532843b10612065710, (packedPaletteRows 10 0x13100f4808a02550096601322059080c48020893024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x75b5948476868952a574659367a0243147826a9120131024350, color 0x4a626563957847849378687101487952973a49a120123013560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086a27895b30b73aa78b425677b93468013ab5865614221014320, (packedPaletteRows 9 0x138804a0434882e2413090784254142a0283012)) [(0x7693248ab3b989731b4a42765049a83b73ab47695610221014320, (packedPaletteRows 8 0x7c4046081a900d404b8a05c12020883012)), (0x4a562478b7381543684a92b640765ab897853961ba10221017520, (packedPaletteRows 12 0x9c0426011300555008a404d022a804d09038281c1202088f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b792a84069568b71458527638409a7569586147a7102215b1920, (packedPaletteRows 9 0x7a003c101e010f0057440ba045d012e8051084)) [(0x9128b8a7a0426b530b684275634608b9a8a346595651231041320, (packedPaletteRows 13 0x13a009c204e020f0097500aa200d009a4417108b8813c241e1095048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74a273b286546578a365870384795665b8a138a110241063420, color 0xa1973a89278262675426576379a450348576956051431041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x5379357698416846a41786a2902437a58781a9532a10221043560,
    color 0x31297656a8834932a8952457670495a86859a3745601721041320,
    color 0x3465a269256a848945278554981013967a47a3967810132012350,
    color 0x6839206789a514975843425a95067384914a89753a01221456820,
    color 0x36152a47a308574598545749682014967498631aa610223783150,
    color 0x37862196a1599a7824584791604a38759823974a6550132042310,
    color 0x766a2a8498509734758954953460249736a843a6a311221061750,
    color 0x8645a28324507663a420781457371695491a63457a09112952680,
    color 0x96683892a70192a571418746553079846873a5497210232546310,
    color 0x495623798734614a386772a860a46387987639a1a510221019420,
    color 0x8956249a7053347608599265847809653657384aa311221071420,
    color 0x2a8799156405395a7481a376905683749589a4364610221378520,
    color 0x26786a2a580749394753629238a437196a8564378a10115035420,
    color 0x957237828aa13043568a67674958236751a635825604141012340,
    color 0x0997364467285182596a97456a437506853268947510132824310,
    color 0xa5546439a842796578653697a096178432317a648710212023150,
    color 0x32872696a54549679487a571804a8762578953a65610123043210,
    color 0x6a78425439712369596a945a602965874a6347528510123034710,
    color 0x351a99267a9883a52856a18240826a39469423575640115042310,
    color 0xa51767290685574927499a6833954876a8329a466840112032510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2320 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2320] treecertify1072_2320 (by decide +kernel)

private def treecertify1072_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb3671ab5328a40460857a2a178b90b486536857b2542112063410, (packedPaletteRows 17 0x178809c021d401690074089a021d009e441310498424c1126049301468094b2025880cc08)) [(0x57003876a329b04686457aa76b81ba9865091653b821213523170, (packedPaletteRows 14 0x17100b8087a204d00a242151082824141112049101236402310118108c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x396287687b44675463884b511724ba505a329a9012153013280, exclude, exclude, color 0x59a5876647146369820783692907185aa492710012154243560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b2035a58876246b4351278a7406195868479b15a01243173920, (packedPaletteRows 15 0x4f000f005348008a05c442a121508418243c091e028d012564033102d8116c04)) [(0x2a38b6439b074946781a569a8147086599a873166801223173420, (packedPaletteRows 18 0xb01154800a202d022a809730089104c80ae281711058845c412e204709058242b2015880ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x24795b86a03b63647b1a53276a704853b345857191221034620, exclude, exclude, exclude, exclude, color 0x235b497a407b713656a15b05863947765942b37901212426910, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8543907a6654a46107892a75b909a42856286b59612331251430, (packedPaletteRows 13 0x17a00bc405e042f008f4808a04050106220710818483c211a0901044)) [(0x90753702a8501446a892476359814987a5081695b721332452130, (packedPaletteRows 10 0x27100d8086a043c882a420f202a8880c211a0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x92896343b804670b68a8a67906789451a4379b71123230a1420, exclude, exclude, exclude, exclude, color 0x0784ab154b88b17308a45763328570a99a71bba231421037240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7808106246ab275aba58744675339804663ab4829012312436170, (packedPaletteRows 11 0x3e80228101210a8a05c44062057090a8245411160497014)) [(0x3a7010668905279557942846753b9548024538968912312436170, (packedPaletteRows 12 0xaa8035202a8815408aa013c882e208310268425c112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5840379a629744668054113468798653258a9a6301252123740, exclude, exclude, color 0x71946b72a05b894ba8745673564890a284b6580031212534170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x265684778a043634108b97938a37045864783295b95121205a410, (packedPaletteRows 9 0x58802c2056011a900d40259104c422a2095014)) [(0x6a5719648684207430852794b0b835964297386bb532112073610, (packedPaletteRows 11 0x5540129015440aa02550096440b20218841c2422090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a2485854969b56879046518b062a4b31a4826a321313024150, exclude, color 0x38574a64158b04605a1a3706729458175b6a4ba221331082630, exclude, color 0x0277a5b98a1b914b2704653b90875a723a8b589513832042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0945b3983aa01878a49224b7639854b70674ba815612571014320, (packedPaletteRows 9 0x54086a013480ae220d102a8241c110e048d012)) [(0x3ab773829b906910247885492047a83b948935a65612551014320, (packedPaletteRows 13 0x17a003c40152022811730069105c8412404f14078843c409a0483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32859789670459406386a78174526112463a7a0051243123580, exclude, exclude, color 0x3a8929b906b104782b524604356a89479538656812531014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb9187526057a46867351a71b92964a85034a58295231243093410, (packedPaletteRows 11 0x5e80030817810ac045e012f004114078823c40a21205084)) [(0x823403aa6904b815983a46753536978a09a861577012421561240, (packedPaletteRows 9 0x118082a02150082600722039012c211a0a0b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x39774a81b60460b1a6ab3906829457a41b976b9221331062430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x579245a9a1244618374663a2730687a59863791aa701251063520,
    color 0x87642359385017463970686259407981654a4695a511223043120,
    color 0xa74823493687a04659a1628a91098465739576485601223173420,
    color 0x25799487368017054a196a825a430865748953a61631221054320,
    color 0x2537938485a646a058177a8291467a0596974a139601223153420,
    color 0xa87423883762a096509647456a3014965a8654933917212054170,
    color 0x6950278a341a644635708982a674a9851978435a7801223153420,
    color 0x392586aa8556a0467093487940284695a9a485266411213023510,
    color 0x68205378299246a38074974681468a75935749a67a01253143520,
    color 0x58a9234a07a946735018927653048965a84937161661221053420,
    color 0x2350769486a446378615a852714687059758431a9a01223153420,
    color 0x266859394507388435907473869a0478196a74684912125015230,
    color 0x26956475a3785146348970839a673945a1784596a902121083520,
    color 0x4538637942a0947607a968a56268075a38364a255912119083210,
    color 0x98375341a5a540468941846a926a79853731526a6201221083540,
    color 0xa7283075a3284663a425815a41689475074651a89502113463720,
    color 0x805aa6057348410489619714529a540873824795651232393a210,
    color 0x532757589804466973a182695169047583a49865a701223163420,
    color 0x95538769a250468406393864113a986572983a716701242123540]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2336 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2336] treecertify1072_2336 (by decide +kernel)

private def treecertify1072_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x124ba393ba79427598ab656ab8403529867867b35650121013240, (packedPaletteRows 13 0x138107a201500924409120688454412a204d048080a4c0491900ec08)) [(0x79821238a3644276a950b831b7a03a82b54b79235645116043210, (packedPaletteRows 15 0x3e201f02018049a403510268113404a90854442e204d05008223410aa0250c08)), (0x1246738a859a427587ab643964503927865b8a195650121013240, (packedPaletteRows 13 0x158807a8015009a600922078843c40aa1097042080a23202d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79230a8286abb5638270194b64036b89a638a94b5641192042310, (packedPaletteRows 10 0x1f800f8207c043e011f0057220a82424091a0244c02)) [(0x793602539586a57bb68018a9520486a95428b39a5641123043210, (packedPaletteRows 17 0xfc007c4056081f010f8047c0134881a405512038485c14120845024b80a5b20298116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x782b19a0395b8a028b8596409a8b3523465ab56341152042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x598862a7131445a39b6224a9b0753896439b61a8ba20151043520, (packedPaletteRows 11 0x2e009aa00f48089801c809a210f090080a33021d8096c02)) [(0x124b638597a945830726968ab0754816938619757520143a13420, (packedPaletteRows 14 0x701055002a20150202808d300b9085c80a20a15044a8215b202d8088c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2694b5b546336a407915a729079168533697579110224a34620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xba23108645089a6456098a389a48036a914475637912215435120 (packedPaletteRows 10 0x2f4017880bc102e042f01178046a404c880e0911024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x635b902769a43757062b559ba7a17390647ba08124132412350, color 0x736945286804376403959a8760719358a936705112242871640, exclude, color 0x79875143a6ba48506a9268a10a5b678247563a4120124685710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1923857a866b42560749b879814b29a753578b265640116043210, (packedPaletteRows 12 0xac405520268807402889044410e205509078245c09020287012)) [(0xb97a18229a65426535978a813a4093276a7286945640115043210, (packedPaletteRows 14 0x2f4017880bc101e042301178026a204d0212440721038883412020287012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x246597b5873374103587494b2684a956876b9a9110223038120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa39b27819558645a054987456b843609a739ab428621131042350, (packedPaletteRows 14 0x2b10018107c015d010a600d22079013448022205104b8425c112e0497014)) [(0x378526ba6905586a69402b45690b8543714327a5b721131042360, (packedPaletteRows 10 0x2b100f4807a204484224045104a8485421260893024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5a7259784679a533187648a9046853799365a46130221018520, exclude, exclude, exclude, color 0x15788b9469a45026347b196574a8b974539b8a9280112072510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x917a234a68856907985142567b86593743178a965640221014320, (packedPaletteRows 12 0x9c045e010f005740479801c80ae2095090a8425c112e0481014)) [(0x189b726b25a359072b594265735749ab66937a145640131014320, (packedPaletteRows 11 0x560822a0114408a04450122805522078901c411a0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x754838a91a1242760a95348671aa3928657937866520154043210,
    color 0x13a57299368767352a89a941608932546245a6375640117042310,
    color 0x86a9178329524503728697348a5834769765394a41201a1063520,
    color 0x1a96287554427604576a78319936a27582a785636530114043210,
    color 0x294676a6159a34755801368a325057893647398aa310221841720,
    color 0x37611397a9a8427509568495a8187356a845a2935620124043210,
    color 0x39560379868a4a9660a274456754a2039a2849751721131042360,
    color 0x12877a193869a20a9368a47962896a75435648a75640123043210,
    color 0x1a56342985978a0897a242756a4896735736a8146520131014320,
    color 0x1774a935864a2639576aa89140539a27462435785620116043210,
    color 0x74522a495289a6830367824786a3a687549375646810131017520,
    color 0x69172a59538442a83469a0a3765276a957a593685601124043210,
    color 0x277a39193a436587a248596a50452873689436a75610169042310,
    color 0x825635743994a746826a287a664a0538915639847901121085320,
    color 0x39a32789568a655a7631625a40683754978159644710221013820,
    color 0x574a628683349706754978a912391548a92814a3a910126036270,
    color 0x67398795244297a856379581a0a35286983a72945610164043210,
    color 0x572767a68436450381954589662a34987a8934769410221081a50]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2368 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2368] treecertify1072_2368 (by decide +kernel)

private def treecertify1072_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x97a05a987962582b644836a014637b72189382955631145013240, (packedPaletteRows 10 0x320138209c043d008a4401104b84234111a0857014)) [(0xab72453987304745980289b58ba6110287662a975631165012340, (packedPaletteRows 14 0x271015840ac1056042ea013480ba2045021a804530049101442261087042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8391672ab5509469b37560484560349678228b19b724131082350, (packedPaletteRows 8 0x1c8056202a900740279083c242a108f012)) [(0x0b578a43b44135957624a078ab9678320b5152768623161012340, (packedPaletteRows 11 0x4e081ea0174406a025d00a6440521098903c42120913024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4810a5b087a395757098416b90ab73826489a76223114942310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7829057a520b4296396847b394118a392706725b5641185013240, (packedPaletteRows 11 0x3e201f01114086a0124880e421314098811c241a0847012)) [(0xba620388ab194275079b463964898273065796b85645121013240, (packedPaletteRows 13 0x178203c045e012aa011480aa0455011e804922028814c21060853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x19722858065ab03687aa931740a5327978a9556342118043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05a95733174083524896756498a268193a07642ab9211870a6250, (packedPaletteRows 8 0x5a04248426281312098811c24060909014)) [(0x0761594846a0538728a69594581374a1960a6284b921172032750, (packedPaletteRows 6 0xe808f402591044210e0887014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0776635408375986457a43811693b2404598359221195b16270, exclude, exclude, exclude, color 0x182a6b390685704358a93547703852a6a931756472161013240, color 0x79351801954a8698a543897545816790256a7a6021332742130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78b27197016945366890a79251830958472a28355634156042310, (packedPaletteRows 10 0x1f011540229805c882e421510268481c212a084d012)) [(0x1b30993227984275a087657863a8952a0636ab195645141013240, (packedPaletteRows 11 0x56042e90174407a0445012a4215110688144210a0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x024835a789a7646a795069128759172503a3a6175649136012340,
    color 0x124078a6a779a6253094589863585329067a59165643121013240,
    color 0x063a785a178042769458367945aa82379503592a5621146013240,
    color 0xa3549a0827086734757562946758110934a6869a9621132412350,
    color 0x756208598743a13a460974588497529405a54a93a611223037180,
    color 0x2946348a867a508659970a14456308179a55a7260511232721340,
    color 0x0a63685a9757924128705a43598879410a676a295411332026130,
    color 0x230589669a07357464a078496a57051836987325a711242821340,
    color 0x2a557745609837460963a44862a96408751a74588311223091720,
    color 0x842083575a60924276a934651759a27815096a875631146013240,
    color 0x28905a47a9476883a6a4875042960738192359a65612135012340,
    color 0x279843748a15606a896524a94687382695a35a785602131012340,
    color 0x80737109a5294564a546805839a06a8475347a896413212923710,
    share 0x69823b478375426734b9689b5811720968aa86955601123013240 (packedPaletteRows 0 0x0),
    color 0x6942371580a53576a86024748910a38764994a755612135042310,
    color 0x84956a62236138726289575793a1537904a47a937901142085460,
    color 0xa2067927819337546895a075296093a8762158a75643141012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2562 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2562] treecertify1072_2562 (by decide +kernel)

private def treecertify1072_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5731489973864043756a152856702a38967a8739b9102a1621450, (packedPaletteRows 9 0xb8809a40050112440d0908828141212048d012)) [(0xa7309b15832453437567199768b15947068b56748b10262421530, (packedPaletteRows 10 0x2b20158802c2056082b01158040a805c808a0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x20645a3ab734375b976796a53587906163b2597110242521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x379078265410b44975a6b5819b7ba7830285b3975624135012340, (packedPaletteRows 9 0xd480998054241a109505018220c10ae0485012)) [(0x27b9758a548064496a106568321037a8934816975613225013420, (packedPaletteRows 12 0xac404d402a900f4407a044cc012441720298845424220a09024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29835a57669703574073876b954183654b629b8101242321470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4238016a59128969b703877a697a53042b8794565631548023410, (packedPaletteRows 12 0xac405e008a804720288905c40aa1203048b8213409260297012)) [(0x4789054654028a196ba196b693798a54028697455613212023410, (packedPaletteRows 8 0x7a403d100e809122038821c212e0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x572093b879b498718a624ab48a1037a83b14506310225451320, exclude, exclude, exclude, exclude, color 0x067a34928a0a97119878699583a460723986a56413212023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0781849a5393276b6590416753950468ab3976a25624112024310, (packedPaletteRows 11 0x56202f004f4807a025d00a2404d09098245c108e0497012)) [(0x08645292933ab3167b40a89721460b97a974b3515612575014320, (packedPaletteRows 12 0xbc10560222a011480aa044501228049300690124420e0893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7408398569536a290647a83094a71619a876456221535014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8672051913a83a8bb7a0417650b3a8476a58b3725624162042310, (packedPaletteRows 8 0x8c0425021a8047220a9014c24261097050)) [(0x13986917047a437527b368431a50b986457a4296b920152642510, (packedPaletteRows 14 0x2b00915003a021d00a2601322008a04448222211102784234122a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1a7049872b98308a925ba8938540a74873b1556324151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa75869b6068535a4b32714a73483079652753b4663201124a2810, (packedPaletteRows 15 0x4e202b0803808ac025600a6900144089804448062111102984824212e0a09014)) [(0x57a462ba624037ba1358b45830685394793652748a10212375610, (packedPaletteRows 10 0x27004f4080a024d00926013202b8844c40ae0913012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x87210a69640754a559a23198aa4375980298a3676543112023410,
    color 0x173868a23790a6930a965981490473a8242a39876524116042310,
    color 0x07623a0a694268357489755437a9a5180648569a7911232451630,
    color 0x089763489413703a89457aa46897a356851972866522161012340,
    color 0x05639079a4827476484a65456538170a9273a698a811232921340,
    color 0x187326aa34709a57082a56a988094536749785166524161014320,
    color 0x8740356a29a835747a30a469350819764629a7489611252021530,
    color 0x4a67a9275096389429a81958381634750a6231477305112452690,
    color 0x596a20836887349531791a24769036791a8473564a10225156320,
    color 0x83a30466270795458a795829a84278a30985721a5614135012340,
    color 0x2780967a535093723a986754636457a80438a1256814112024390,
    color 0x6570293483567864916a23a69370a9158a9857438410224153720,
    color 0x423706a23839956468708975407926835a8593625614151012340,
    color 0x798478655340a2492a619862a3601497864a35890510325136420,
    color 0x7295a6833740a5890298498718093764a23a78955614152042310,
    color 0x9053839180617816175a61495a37469504756a325624972024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2576 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2576]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2576] treecertify1072_2576 (by decide +kernel)

private def treecertify1072_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x751a6476a7286045308195b9827043819678a9369513245031420 (packedPaletteRows 11 0x16102f01155005a405d022a2815120a88854422a2097048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x259438790364576a048659840483976184729b7113252021350, color 0x4726701733a695469518092a84839764a6b83800132214a1720, exclude, color 0x73238a68309a60984b61b97881709b2391ba756424126013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17940a5b3405b728673984a93b883a9b038972155624121013240 (packedPaletteRows 12 0xbc4056021e900f4086908344412210d090682854121a028d012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x1b29a78085a754073b99574b205798392a71556834121013240, color 0x205a6496ba397b375904664a9b41a56896b233b107212524170, exclude, color 0x30245a4739b591580679b1647850a9b8a5713a0821423b13240, exclude, color 0x7985a5320596102b34683b64308b591926b8556414812023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327025665a80949aa8593bb761743b5604963b715614729013420, (packedPaletteRows 12 0xac0845102a42111406848541422090304488210c092a0295012)) [(0x49b203537419676a58a96084506a8539b75b9684ab23121814320, (packedPaletteRows 11 0xe101300934800a023d00ae600f2022890144406084f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x975853627838114078946538749056a24396560016212524310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94b0837ab26a722a958084a9230869754159a43b5613651014320, (packedPaletteRows 8 0x2c0825202e6005210384234121a0843012)) [(0x4698147a8910b3078a197915b30ab7862258b9745632554024310, (packedPaletteRows 9 0x98806a8035201a8105402889044420e1085042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x95328078b6549137649851477b9480ab3671806201523413250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29145ab80a38b9679051a857930869754796a3285643262024310, (packedPaletteRows 7 0x3d0086600f202488424408e1097024)) [(0x2701b0a46084563a498ba83298965ba4096a5831b513221931620, (packedPaletteRows 7 0x3d401e880f4087a023d00a20487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21904a4b375b7868a190b58a180957a3449a37255631282024310, (packedPaletteRows 11 0x56202f01034804a014cc01a420d110684834141a028d012)) [(0xa85463742850750578936479a90a38714123479ab913212024150, (packedPaletteRows 7 0x56201b010d4089a0245009a0913024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x294aa59806507618a8469570a84639398562456131232024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32849a576a5245768a30974611907286581a53795002143613240,
    color 0x25874a6a8650393549a0719672803915768a58636711224034520,
    color 0x13737a05a6697845804692a621589746525964a39402113523710,
    color 0x06a91366985290877a0458456370814a92349a714815232721350,
    color 0x19924a76358645a530828623a3048a5697a389165702141613420,
    color 0x4650859a237163376480954a870863a95a2387698911242025140,
    color 0x1a34a96450284569835aa78162879a46083546927502115623410,
    color 0x35628a4879098196405917a26745a70364847356761322105a320,
    color 0x3a1910a865759654246730a768145726868253a94902143723510,
    color 0x266701538749a35a8479a09470a824695a3548269512313068210,
    color 0x3480a9575a1928a77140985474076935867843a95623662024310,
    color 0x6a81823a798725437069917a43249857a79356285604116043210,
    color 0xa4737657095498286047458a66039a2455324189861213102a370,
    color 0x14275978450173a39627582a6623819a086972a43901534642150,
    color 0x323468a719674558902a952a874985063a1389576702141513420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2592 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2592] treecertify1072_2592 (by decide +kernel)

private def treecertify1072_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x2768496bb587437617ba503865aa40183565ab280910242521470 (packedPaletteRows 14 0x2f08158047a401d022a8083210690144480e210309098425c122e0895024) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x7a3595b802a780149674376580947b65657a856142331014230, exclude, color 0x38a8b5489795b17985045763024596ab6ba7496210621a71280, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x192b88276053437607b26478219a0375839647855645116042310 (packedPaletteRows 13 0x135009a401d008a4057140b8905c422a2097102a84254112a0495014) [reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x189a359a085489767308291708742a724a39556234115023410, color 0x781aa1690287930687a947610736496a392745642312a043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05839b67138474baa562804566a30478b21436979827151012350, (packedPaletteRows 10 0x2f10174806a0254840a4047120a84854141a0495012)) [(0x4a32583b6780b57309b87416590372b8678469325621194042310, (packedPaletteRows 9 0x9820aa8055201a88134047a015c48060913024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06878a371b427639a086b7a9828b360a795362745641124043210 (packedPaletteRows 10 0x2b10178086a04150126805122039084480860913042) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa95a32935747ba048b978408439761823b7a947101252821350, color 0x8469b7aa29b0368a9159682a69804b9b8a26456341123043210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x45327a906383b90894677946865807143b6385421721152082590 (packedPaletteRows 9 0x178029a205d00ae2055090a8425c109a0497012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x19b3a75b64375342a606851472b86526947ab5902011a642710, color 0xba071526447b93982b0561705829a498423ba8a231173053710, exclude, color 0x7980359a548405176249a86840579a19a3748563122a1041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x29a46785957034750369488743650879461658276a11232021530,
    color 0x0a957264149a4768724098a854719805a89276356533152012340,
    color 0x7580741a3294689a596870456a0369741264798a9a13252021350,
    color 0x1687a982205a9204a579a93152059678337958a66543114043210,
    color 0x6989785108347607a5344a639708493521543a79a322161512860,
    color 0x78963704988a3945702a12657305a8679a9427385621154042310,
    color 0x068244376891a598573980943753a859741573467910226163a20,
    color 0x298179a874a642a9386075a168942586a6754a295603117043210,
    color 0x89a3565724084a595694174659867413072341980710232126350,
    color 0x42a138a73497786982659168a678a905429546875605112042310,
    color 0x034273967586648651a9925a16498105758479a3a710223153420,
    color 0x34816a792742a8697a389185a2a79865078a62945603114043210,
    color 0x5496a6378482650658414a79628915047a3287597510323139260,
    color 0x702a981058275683657a6597492635740387a9645641128043210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_2816 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 2816] treecertify1072_2816 (by decide +kernel)

private def treecertify1072_3074 (α : Type) (reject color : Nat → α)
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
    color 0x9358270143465a537467819028637a95364a65937001221461520,
    color 0x24674598a4586093161083797820972618462a45a531235017630,
    color 0x6291730958a8537480a615a85943275a96445a697401231621380,
    color 0x397105a402698956a58417764356a725840548a64821331071230,
    color 0x24a755471893867a70946593567694230583896aa501321614270,
    color 0x32a6379a6580427964087546476a3802739581939412115085260,
    share 0x92478a06984679579b8ba34035bb3067249374560a12118623710 (packedPaletteRows 0 0x0),
    color 0x0705369457962864815a603987a18503479a34788721312425160,
    color 0x437259074a6a0864804625967a40381695758739a812312532140,
    color 0x976a843457a0238609a5648457950623798359876a12121015240,
    color 0x954a971348a06582206379875610a689574374657612123053a10,
    color 0x3744645719078a92978a6568a9426953840538a4a302121516270,
    color 0x8370aa355492157908954696a4369418037468a37021215368120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3074 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3074] treecertify1072_3074 (by decide +kernel)

private def treecertify1072_3076 (α : Type) (reject color : Nat → α)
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
    color 0x0a27148347895697452a735089a4067a95623a486513615023410,
    color 0x1983056a59a9647283a740796450a689527a58195642121013240,
    color 0x9832180864a33574076a45a27985739684a356717610221451320,
    color 0x1650849886435347027a399a61739a06478934a6a427112062810,
    color 0x98325a757606314896794018a2847384976763456410225195320,
    color 0xa743689657024193a747509864585a9162856a715a10232126340,
    color 0x395189743667802984a675715a2835972a2735495604116023410,
    color 0x5476230869a471640359a6256899a485739487517810223153420,
    color 0x9320475275a6789a408967a543982906569278535613141013240,
    color 0x746542963840a287850641975862a596763851790910323135240,
    color 0xa5429967058747a3328056694537639542357a498a10112342710,
    color 0x62074a4518458596798a604789a03897591a58735632121013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3076 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3076] treecertify1072_3076 (by decide +kernel)

private def treecertify1072_3080 (α : Type) (reject color : Nat → α)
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
    color 0x384493aa79a0169708613758970a58649928364a6521512023410,
    color 0x0a379581156027646a729446954736890984517386321210a3520,
    color 0x95628473307a61430876a5a9683a0645925637947a14212058310,
    color 0x4982a67a59038176386920873568039754a7a4935712141032460,
    color 0x8246059a7608414967967a4554692578015783927a32131082340,
    color 0x53aa049456872314788170769087534a963847a59621312025410,
    color 0x787398524645906450a6816a706429857a8147699a12331012430,
    color 0x93a68a229870a3840469754565067a39876593828712141012340,
    color 0x080765a69310459227695458a3a914860a9754686812327437120,
    color 0x964a72945230a89540826a84707863945352a9877a16112086910,
    color 0x739589681890a496476a255462307a489613a2788a02131412350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3080 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3080] treecertify1072_3080 (by decide +kernel)

private def treecertify1072_3136 (α : Type) (reject color : Nat → α)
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
    color 0x09829847a38357167a40427563a406795743a6596551221014320,
    color 0x056278969535466180a7789a6a479508327538a94a13221031560,
    color 0x62804a63a9a27658530189824959587614a573644910243153620,
    color 0x9270238637a98564304798496512680957851a265614153013240,
    color 0x4866350597a7985a75a1686453489a1702a378640710232124350,
    color 0x67a98a48541639670593a39285680394741593780420121315620,
    color 0x437869a687216454903779358036719589258361a510242123640,
    color 0x9568a29637724528a04149a680741598663784a9a510323136720,
    color 0x18749a95956832215a484298734a7869075843195603721014320,
    color 0x3902687505a29879846a437a628639170659a7835614125013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3136 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3136] treecertify1072_3136 (by decide +kernel)

private def treecertify1072_3200 (α : Type) (reject color : Nat → α)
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
    color 0x938347105746a1a79048547630268947585479616a21321059230,
    color 0x92769a5343705a31809256a5182083765915a3977612414048320,
    color 0x7852189397055364a640731897aa396786457a824902112362510,
    color 0x407301a789025a896598a7645a487536028935649213212564310,
    color 0x93840a9a06857342a139852735436978019653486a21521081420,
    color 0x49430782096164561a988a19568924750a78254375132a3063410,
    color 0x7352894816a18319706542657678a539493567a85604221014320,
    color 0x61534584574736768a93a985228413095327a8919301267021460,
    color 0x4278a6890153743490a6a639578a5936291736a81a02141632740]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3200 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3200] treecertify1072_3200 (by decide +kernel)

private def treecertify1072_3328 (α : Type) (reject color : Nat → α)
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
    color 0x5032484379683759658190429659643518a76534a810227174320,
    color 0xa5836295926576486370484539a84375917932458401212073160,
    color 0x847a665a042923a57651986453957816058793629a10432127340,
    color 0x68723a5154397a96a860924a60695384739a61754810221571320,
    color 0x7078232629a564538196965a8a84917504a956176510243173420,
    color 0x7821528562974834609761495492638a5a5937485603117043210,
    color 0x7a82569634647a8391504286a0758419635a69745a10223138720,
    color 0x8623974091a475958027782a60257839a27698a45613154042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_3328 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 3328] treecertify1072_3328 (by decide +kernel)

private def treecertify1072_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x498a057938a67285264a35290268a5706159a857346941113063720 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6146 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6146] treecertify1072_6146 (by decide +kernel)

private def treecertify1072_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8445a06327339586a8402759478a9197503893712a6561162012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6148 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6148] treecertify1072_6148 (by decide +kernel)

private def treecertify1072_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3895506a6798207a4634978155460319847a2a78196761232421350 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6152 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6152] treecertify1072_6152 (by decide +kernel)

private def treecertify1072_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x93472a4674a615089572894a5798326589a7182937a560131012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6160 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6160] treecertify1072_6160 (by decide +kernel)

private def treecertify1072_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x83479273594a068647a5081265a908a674533418576651221013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6176 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6176] treecertify1072_6176 (by decide +kernel)

private def treecertify1072_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x873a239675260429a04759898a476057a983a932856561141013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6208 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6208] treecertify1072_6208 (by decide +kernel)

private def treecertify1072_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x56490275430a994186374587a864a89165702738a19851223036140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6272 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6272] treecertify1072_6272 (by decide +kernel)

private def treecertify1072_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa66257392718358a9958470239858742563a14756a24a0141012690 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6400 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6400] treecertify1072_6400 (by decide +kernel)

private def treecertify1072_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x37a0286280491437998567a2a57875a39680894a572561134042310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_6656 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 6656] treecertify1072_6656 (by decide +kernel)

private def treecertify1072_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5691874a763a08746098234783a5a0436957159347a342112052680 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072_7168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1072, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1072, 7168] treecertify1072_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1072 : Classical.choose (branch_form_goal 0 4 [524, 704, 1072]) := by
  apply from_cover_form_goal 0 3 [524, 704, 1072] [1282, 1284, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3076, 3080, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [34, 50, 50, 14, 0, 0, 62, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1072] [1282, 1284, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2192, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2576, 2592, 2816, 3074, 3076, 3080, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 1282])).mp certify1072_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 1284])).mp certify1072_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2066])).mp certify1072_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2068])).mp certify1072_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2084])).mp certify1072_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2114])).mp certify1072_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2116])).mp certify1072_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2120])).mp certify1072_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2128])).mp certify1072_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2180])).mp certify1072_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2192])).mp certify1072_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2306])).mp certify1072_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2308])).mp certify1072_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2312])).mp certify1072_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2320])).mp certify1072_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2336])).mp certify1072_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2368])).mp certify1072_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2562])).mp certify1072_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2576])).mp certify1072_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2592])).mp certify1072_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 2816])).mp certify1072_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3074])).mp certify1072_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3076])).mp certify1072_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3080])).mp certify1072_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3136])).mp certify1072_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3200])).mp certify1072_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 3328])).mp certify1072_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6146])).mp certify1072_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6148])).mp certify1072_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6152])).mp certify1072_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6160])).mp certify1072_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6176])).mp certify1072_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6208])).mp certify1072_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6272])).mp certify1072_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6400])).mp certify1072_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 6656])).mp certify1072_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1072, 7168])).mp certify1072_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 704] [1072])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 704, 1072])).mp certify1072 ht
