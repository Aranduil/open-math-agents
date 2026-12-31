import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x32485071a6bb9619724965b7a37a931582760465ab12314095230, (packedPaletteRows 16 0x3d00064022600d28089204488022817048b8224c05118214c0875804248212210908)) [(0x0435819a69374027693a624785841593876a0b986512512021340, (packedPaletteRows 18 0x2b0209420ba013c902e2053090a8283c120e0894d0076105b042d8116b0075105a48252216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x17394782a387535b8120635a468493247845659062115046730, color 0x360a97908b08a28a36b628759546983b7075b54112312721360, color 0x62485a3754065718a906875a75243708649a448123121062350, color 0x3259109ba57a897357a490bb84250ba94383746124127032150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x51798a402418b347a9a053b729387a24b8465b8072315215430, color 0x25b750a2369474b95609385b74b576902484363116213041250, color 0x491b20a995075a3b8183769852b4b148503477a521323082190, exclude, color 0x89450ab9076a65837a69851678243758905a894121321072360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24773309a1804858164681599a5278925a670a67b541321062340, (packedPaletteRows 17 0x9408aa013ca016440712038821c40a60916d00b61053022d8096b0035105a482d2116904)) [(0x05865294ab31707194b3189aa635b427695808b79a74221016430, (packedPaletteRows 17 0xb4205a08550216804d28028901c440a2109084382854120e0606c0895802a880d2412908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x0a4b5138468a95869b2950a895ab7109389b636412332021450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x214397b6b85987434859b8a54276389b205a165013621021340, exclude, color 0xa157042976568a5389b612946b43685a9053a96321841014320, exclude, color 0x984a0347085a2957b547857a947812964037a2b131223083150, exclude, color 0x0415839bb4480782a5287a4a914771a93097a36512332021540, exclude, exclude, exclude, color 0x42780a19038a716467158869272587a6909655a331421062430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5374829bb3a075a1b9489037659a8141258746a77402113583290, (packedPaletteRows 17 0x178805c041d008a6009280092014481a2057090b8424c122206150246610330219500ca20)) [(0x7b9203096480755b86285a43679a7644628a0a381612113473250, (packedPaletteRows 15 0x46042ea00b420ba085d022e809740259105440a6090902486102b04215016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x53798a85637477a216245086989435a48716446012132023150, exclude, color 0x52ab90648b5a912437691a564b85a56b9038598431321026340, exclude, exclude, exclude, color 0x69875293a4087275a4843a6599a4542617473a1102113053280, color 0x6a320098b507678562a968b57684b725a09b515312113873260, exclude, color 0x812593a93637a84646a7592a4795367ab02b865017412021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06518a7bb4283043a7237856a194b26b3a4807365912145086210, (packedPaletteRows 10 0x2f100d4082a0254c012241510238484412158416c04)) [(0x5a86923537a087b29489b40657456107a94388697a13212041350, (packedPaletteRows 20 0x6d002e20170415420aa08550206809540269801ca01a441712028881440861093050b81223041d5008a20)), (0x4587bb692560859724181974656a436429780a741932131083250, (packedPaletteRows 12 0xba802d020e808528008a05c482e2217104a8811c21155014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x21b376959869b867b35068b72456387159724a9015312021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5273709148439648a8459124568093b716b869b012372125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b64751331608298356158678b795692857b078aa543421071340, (packedPaletteRows 17 0x58802c1016022ea013420ba085d0092440114058811c21260614c2066044b01295014a20)) [(0x1294583196b086a8697b487273854340975166b45b02132723180, (packedPaletteRows 17 0x158207c04550812500124049105448261207084b828540c2a04970149604530115500aa20)), (0x3258b68a485075146297498559734a79236809abba12131073250, (packedPaletteRows 14 0xf800d300494004501a210d102484254111e0615024a80a3308195008a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x1b274536375aba8421456875640687a532678892031b1026340, exclude, exclude, exclude, exclude, color 0x72315894a60765698aa598489a5440851696468302132423170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa9177898350855874164a72b5a3414769545a94302132023180, color 0x269a6a5356587a7b32b57099ba017349867898b183212016350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a356249497087b54146085975834302a56876789712131063240, (packedPaletteRows 14 0x2b8015420aa0855022a8045300b9101c212e0617024b6085b022d8094a80)) [(0x83790b9a43807875b158096a6ab542403a5975a6ab12131473280, (packedPaletteRows 15 0x4e801b01074082a024c902e281711028825c4092120508428123b0219808ca80)), (0x92bb573263907847a1450769a79b43049a5285848a12131053270, (packedPaletteRows 12 0x6c4055021a5017240491054421a1095048b6083302198090a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x5781b3474a3a8928205b97a87a5439ab48a3964012142023150, exclude, color 0x7ab4620953876672a956b956343028a594b4719012131543260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085b97542608b31795a84b428a3276859065b9a413121027340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x763430499470a8b2729b5874859b4a871395015a5612132023140, (packedPaletteRows 15 0x3e022b008d5006a1035041a810d4046a011c422a1095024a80a53040d8110c04)) [(0x723a3045846098967498a562b5a94189635a06515612132023140, (packedPaletteRows 15 0x3f001f100f8107c043e012e8111280a9201c422e0909030b6805b040d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x34957b161547a82324a07869a546865a79679a7012332025140, exclude, color 0x4a86390a739752966278a8a6149038a674574b7012132423910, exclude, color 0x794840155654765887602a289b09324675b6a26131291039480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a524867470861451573869a8375374a9820b696231221013450, (packedPaletteRows 12 0x9e004d022e805122028845c40aa0916d00a6102b042d8116c04)) [(0xb286416a708556a1b3048a628793414305789ab99a32152023160, (packedPaletteRows 10 0x170417810bc045e01168409300489024409e120ac08)), (0x71a20926685a485735194a7693b84358729a0b71ab42331051240, (packedPaletteRows 11 0x6401f0109420892014880228171026842441419810cc04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x42851056b7495748379a6527a3966479a8a638b032112023450, exclude, exclude, exclude, exclude, exclude, color 0x2b8a694546514528871260a396a85487636ab7a031251013420, exclude, color 0x0755826927916843415676397a3a6480294a589a21331015270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x835ab9294087918ba670185456b344328a6797641402131763250, (packedPaletteRows 15 0x4602128085280a9204c882e281711058845c412e204104468182b08298214c08)) [(0x683a522ab0869b764796145ab7a34354987204981402131573260, (packedPaletteRows 15 0x47001b100d8088a104504228105280a9204c8816240b10858811c212e0916c20)), (0x935a12b49087287b457a3869719b46b08a5144b98602113453270, (packedPaletteRows 15 0x1f0027008d4043a0154900a440d104b8483421020a0b03028122b0829820ac08))] [color 0x62a943540858175257018647a5344ba769b8614302131673250, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8716a908724571539486a758a4a91245804a992301223453170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0645283aa691708493b97a4b85598743586707b9ba13512012340, (packedPaletteRows 14 0xb20055006a1035041a810d402494044880a220510238424c14060913014)) [(0x529413487966708273608591ab36879ba4816465a701325125430, (packedPaletteRows 8 0x5c401502264403108b8823c241e1097044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x927b54963a840475063897231876437965a5657102112623480, color 0x19467ba753524a93a954176ba7923586705166b023421021340, exclude, color 0x412250937866957b8647951b8734986720a8470031231613250, exclude, color 0x73538a8608542b96840b3676a724209715b5a5b161223a73180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37a69ab267815025ab70b84a6383750962817465b812314014230, (packedPaletteRows 14 0xf40139002a102d01128053300a9204c5026241311088844c4096108b014)) [(0x82173184596086a4597b590472654704a35164799632132023180, (packedPaletteRows 13 0x118808c1046042a8417410594054882e221709078425c142a0617014)), (0x053865171462907381997a356bb8aa69b87208ba4921325025130, (packedPaletteRows 11 0x56011aa00f4205a0134481a210d10298480c212e0915024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3945207867a073ab19415867582b472ba9850b398941521012340, (packedPaletteRows 9 0x7a003c401e080f00954209a0424a01a1095030)) [(0x6a48307b9530682b95a54876742598269b530156b913421021340, (packedPaletteRows 11 0x36201b0107500aa0445012a805328049100c40a61211024)), (0x478508232ba96a62349a46b856a78379582a0156ba13421017340, (packedPaletteRows 10 0x320098086a103d00a6480114038424c1416090d024))] [reject 0, reject 0, reject 0, color 0xa2460935753746318a186a582675b562905ab97341921012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07583542a471a886a2761805625b7468035799b7b913241064320, (packedPaletteRows 11 0x56200ea01340239802ca00e2413102a84854211a0905030)) [(0x057524a39ba8b048b6849517a7954327685901b7b913221016340, (packedPaletteRows 15 0x36042b010d4103a022d009e500f240491044500a240510868481c21220907024)), (0x769640988a307a2a314a5687a852432769580587b513221016340, (packedPaletteRows 12 0x9d003e201f01095006a041d011a804930099204c88122403050))] [reject 0, reject 0, reject 0, color 0x052845b7a4b586a3364270872a6b73085ab6a89113214014520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0468675549170a3972185238b9859476209b179312341024630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08482974bba05a673a94516b6ba48327695801b79513221081340, (packedPaletteRows 16 0x7c4036021684114103a024500924809220b8a014482a220510878481c212e0895014)) [(0x0a7a3b596b904815a168475994b872795ba608596521421012340, (packedPaletteRows 11 0x55042a8115402398024880e280712038821c408a1097050)), (0x037893b9589743165168475924ab657b62380a586521421012340, (packedPaletteRows 9 0x178803a015ca012441310898824c40ae1211048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    shareMany (0x81a576438b5ab123b4a3029876a157367b1854657b02412025430, (packedPaletteRows 14 0x238013a009c404e082301034209a044d009a601328099104c441a2107090)) [(0x8279b304a43875b19467439b6aa98146a29786b81a02113073240, (packedPaletteRows 15 0x2f0017400b8805c102e041701054205a082d0216804b28059105c480e204b090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x074524839a5870961a229854677563167958069a8a13214014320,
    color 0x047893295943a071a6485a79a52846a3759205162613621015340,
    color 0x0847635083a69792356479183a2a79892a076564a811524124530,
    color 0xa61450251469743879a038a526978874650297895913223036410,
    color 0x09139476a758a025a4348651977a295623a879055613421021340,
    color 0x4675103a386086a927526479587358458a7408a49a12132023160,
    color 0x5236a06376538797a18a149802456087a34654958912172025310,
    color 0x29864032438075571a8a698486a94394a5620a547511231063280,
    color 0x0459867363a740487319486aa965827a8495083a5a12151023760,
    color 0x07283a5928a5a417616847a549a86573269809676531421012340,
    color 0x1a353042286085426479836a9a714896a57106595672113073240,
    color 0x5643198a97652691738204658a76441035789a347002172523160,
    color 0x2869147aa580a74650398671785349032568a4a66531251093270,
    color 0xa54036975087852a14109a57683543970264878a1622131983250,
    color 0x2846706353a0896419a159476897a828a5297305a931421015340,
    color 0x429089351a63762573176403a9a38797a92615646801524124530,
    color 0x4a079823714580634a5207684954636019785a6789123125a1340,
    color 0x0aa963149485708561a75689765241289a6704982831223073150,
    color 0x39258236a695804750861479678a4907436257594a11231073280,
    color 0x6774038a50971938291657842859432869570518a543221016340,
    color 0x27893042536075749564537968a85146a78206899a12113083240,
    color 0x27760835453589638978a619725469046831539aa912142024370,
    color 0x513580a41680676247369758a8724273698509817a43221051340,
    color 0x099527363475802a57851964867946384279046aa012131483250,
    color 0x4530823467802769a0891465568949a063547617a413221751380,
    color 0x93200a364086a17626943a588a614148927507a44752113583260,
    color 0x867036372085914a8a491672682a4435296701792952131043580,
    color 0x57a05989a0684a683168475994a67783269503976521421012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2114] tree2114 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23779a665a48b08b50428967a95b710978563b895631152032140, (packedPaletteRows 12 0x2c4056020e810740299803ca012480914098902412060488c10)) [(0x375ab64476287014804839676a25490b785628ab5621153023140, (packedPaletteRows 18 0xf80078809c023d0226808f402a98054a02a4817120b8885c4226209304428210c09258116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9270ab6382546a78017821b67947b3a065b8756314162023410, color 0xa67975378046a61038a9542a186980524784758213123923610, color 0x19896b404a896a28b0a943a86b70a19683a5356432162032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92a638a73880a89741075a36b2397074695284595641621021430, (packedPaletteRows 15 0x4e042f0103410ba041cc00e241710818484412220855024b6105b04298114c04)) [(0x0a32986b79703591449256b782576187259606b55641183032140, (packedPaletteRows 16 0xae005e202aa0154204a0855022a808d40229404c4212121708488243c108e0606c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08214b7599063b87385967447968978510a6356241123032140, exclude, color 0x46a529724083157404a7995374279056a3a75b9136121032640, exclude, color 0x9548a745ab684530768427a286280165796b7a7023153623140, color 0x03246aa3b2054778b54a2b7a86197358a068b56841132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068b72a43a40a731b23547b884b651ba857609785621163032140, (packedPaletteRows 10 0x26804f30078841c10aa060501496102b04118112c04)) [(0x48a502763964937451896a02a538720497a65762b721531031480, (packedPaletteRows 10 0x22840341099105442061207044a6105b042d8116c04)), (0x0b27948a4935859a7285b704638a717a058b337b5641192032140, (packedPaletteRows 11 0x5f001a81074022888344226208509048240c090d8114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x845a68904173a46a70832578463015a98473829162252035160, color 0x235547746b6745109b48348b2769235a8786597031121082540, exclude, color 0x9588094422734616475893594ba325678067970021131635240, exclude, exclude, color 0x845037ba26496b451986a034ba890963846983a2315210215b0, exclude, exclude, exclude, color 0x7257a2a601b749096b71898b6740986b2368986331421023470, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x942a897b58304663514087b25974629106783a385621165032140, (packedPaletteRows 12 0x9d004e201f01115004a085500ae500724088845c210e0915042)) [(0x657992882aa80b3b945ba8017617ba92471854650501426162430, (packedPaletteRows 14 0x1b08078203a102d021e600722038904c44262097090a82254108e0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7649852471885b34184756956924368570b799a023321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0438ba29355763645b92536408a59169028378b47921194082150, (packedPaletteRows 9 0x95006a104500ae2817110b8845c412a0903024)) [(0x03b727873468349461546a35078a915402a38a955921126062170, (packedPaletteRows 10 0x2f4007402b9805ca02e481322098903410a60613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93427656b17a07b593b345a91684a91b46465a0021325142730, color 0x86a097379294394b383b80aa6b704ab82948756121a21021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x076238a94329b4a724610675b5973486570928465631591021430, (packedPaletteRows 12 0xac105e022a84174087a011c482e210309028241410aa0615024)) [(0x0b4363a971289434a2870b398519a198540baa9b5621557021430, (packedPaletteRows 14 0x1aa017408698034501a240d110688434411e0a05048282214109e0603014)), (0x2564039398b8a6a783478a35837211a27b0964659601425152430, (packedPaletteRows 16 0x2c405e102a840130069405c901a4417140a8903c2406108f050b8245c10860483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x657a539867480354a217a9882793a8519646529031224146530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b3a67ba47284081547a3b567564a135869709365621182023140, (packedPaletteRows 11 0x25042e81174049a0134c00e501508428283c120a0849030)) [(0x0965b5939a27484ba84a6b057863513805a69a795621132023140, (packedPaletteRows 13 0x175009a0434a01a481714048903c422e209109028281410a20603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0637484851960945583468496723596870a7556712291013240, exclude, exclude, color 0x05826394b872b945b720363749169073a8b3439721195085120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a514274958a64973a870652943846738751a6735601182032140,
    color 0x076a94784637484a31521a0758896538a907695a6512132032410,
    color 0x03417282a4785aa386559867895746279501a9635641123032140,
    color 0x0754897642369534a8724a05a938421807a699a75a12135032140,
    color 0x6823a69a56977395a18357a497a32207485694565401421021630,
    color 0x0258389a9384a073a7a956349372612a657904655661124042130,
    color 0x0a2779694198137856843a028a346458a71692675631552024130,
    color 0x5928a069240736178607358a73649078961244568a11325425130,
    color 0x0587649674a8a3794324a706862751a9026589a36521153032140,
    color 0x4a8709a5947834936153286a04a638510576a8966521152032140,
    color 0x647539858a1960a253783741a997328a597164652001224164530,
    color 0x25689348a1097a348a65370689723a04896214657611225051430,
    color 0x5a69875a2837a0189733496a76321205978614659401424162530,
    color 0x9256294a590387478178036568539807524694657a31121062430,
    color 0x533a6785149882975967a1042987a60529718465a701224146530,
    color 0xa31a246724853947985682094a9478a8756133675601152032140,
    color 0x23a4048786495765719876120aa569086a3453585612192032410,
    color 0x2537085649a349789a46720589315407658399475612182032410,
    color 0x57380a163585478642643a0594356409673a8a697912172082150,
    color 0x4259a972a648715a6168475984756356297806199703321012340,
    color 0x5a2778463056437850819546856a7a630482794a6412231031250,
    color 0x7309a456807418596398276464a59976825a0a235621153032140,
    color 0x69097485104a71536871569a5a487357296809a5a623321012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2306 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2306] tree2306 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x379818a54745269b72468aa84390a37968592a676510132023140, (packedPaletteRows 19 0x1e202f020f420ba083d02225009240b8880c41062057090b82854122e060101496085b022d8096c02)) [(0x728983b59445a5413a97b8b291804ba82953b4596510123023410, (packedPaletteRows 12 0x7e003e021f008f8022a1044c02220410146608330219808cc02))] [exclude, exclude, reject 23, reject 23, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x7265496a3715843097184692478b832469561b898430121052370, (packedPaletteRows 16 0x7c105e01164817104488154242a109704438215c0902028ac20a6083302298094c02)) [(0x8a9052643923841963457b7149b17586290b56786b20113735240, (packedPaletteRows 16 0xae004604230115500aa1055042a8115404aa012cc016211710298481c10918112c02))] [exclude, exclude, reject 23, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x18774b2a98694b2893596b540932b5765296865340178032140, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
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
    color 0x635786834579722a69584a845107936a819a642110232013750,
    color 0x3572636b8783b4048b39289413a6784b9197842110262096730,
    color 0x35578669767149019284a4973b846ab137b1aa8120332042690,
    color 0x3251716598a9b31485967a93679857ba60698b6470431081240,
    color 0x946095683a71478a2a847567568117a65056887323412012340,
    color 0xb5364b7a68416a78486a19b4560293874531aa1250321025360,
    color 0x974043685a9479a2a59b686b9532a87650567251312210a8340,
    color 0x67a378879a44324169a78924ab28546390b6159130221016370,
    color 0x67544b65a2473ab7a61858a62b325796809b7a8130221051340,
    color 0x4368152970953982986752b675987385607a6a5124312061340,
    color 0x479528b4a842375a62875a454637918560ab295160312061340,
    color 0x5357b42188618973816956972a9b283560a9bb6430421052340,
    color 0x09726885643a43784a256547b86a81b750356a6120112572340,
    color 0x68b057a15b3768958b671a926b379286507395621a321012340,
    color 0x4027749a6176488674519628542893675056895319321012340],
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
    color 0x576895284673b4418ab379a42801745939a65a7120123032580,
    color 0x46732ab93a186428a6475954711586707a98356830512012340,
    color 0x8763a54571784243b7a65b1548015468a53b269220113083270,
    color 0x1788247963741a03a684ba6b28b16a87896b365420123032140,
    color 0x15924894b87b594368b754147865358670a91ab720321012340,
    color 0x738a2b2ba4751a9482b9753a31158670b576969940312012430,
    color 0x038926675a71364865917527a927865071a388a494321012340,
    color 0x79436256745a6702a541925498a4965761587b9130231013620,
    color 0x2793175b4832a99a8742564715358670a598758410312021340,
    color 0x859317754962653807a6841637924568a9645a8120321027530,
    color 0x56a3188797129a36089246164547695aa489392130252058310,
    color 0x63847aa4b742a819283978791606784a9b43256130162023410,
    color 0x57427638aa36544905713938a703657867a988a120421912640,
    color 0x24ab16387326ba9ba762451b4a158670a673969730412021340,
    color 0x73ab867b5915242ab5347a74621756805b31765420163023140],
    reject 23,
    reject 23,
    shareMany (0x261b379746a442b0394b8598467b7825196893565610273013240, (packedPaletteRows 9 0x5802ba025490222055050982454112a0841014)) [(0xa48308731bb694317b65387b352296b7850681975624921021430, (packedPaletteRows 14 0x2b4015880ac0856022b00958027a04250112805128099100c442e0853030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x28733956896203958a7a579114a879567856456410213013420, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2815476694373a8079a56476458a45271985a3149810223035160,
    color 0x35814397959647502716481a2676708352985976a420134623510,
    color 0x4895536627617489367a45782a602a471983a418a710523023150,
    color 0x279465a74a37854083246a96478a1582967832576510193032140,
    color 0x924836761aa3235680a8135956a98759482a64568710421021430,
    share 0x8a9474325647315a65762984698a1358670a2785b610312012340 (packedPaletteRows 2 0x234011820),
    reject 23,
    reject 23,
    color 0x35588a4649462a70749a169a867a6723598716582910221013540,
    color 0x0956a873a941675325798a1a89774a85190987656523412012430,
    color 0x6937a7425a5946253038194792a8774528a964568a10321061530,
    color 0x682947aa477435a1907429868295338297a9a2165610136032140,
    reject 23,
    reject 23,
    color 0x2895436a3873675061875452a74670248393479a8910921412350,
    color 0x6a7954a64825847031957692365367249a884913a810221031450,
    color 0x371645494879218089367496452a189765283a796520153023140,
    share 0x67364b8a73a238584917b6495ba23a769b095ba65610421021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2368] tree2368 (by decide +kernel)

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
    reject 24,
    color 0x7530194a69208334568863796a379458670897a59512421021430,
    color 0x8351048a2607493a774629a5469a55376809a5626921312051340,
    color 0x096381546a702493559276488761936857072598a841312021340,
    color 0x47302399a6348757841a6587038976a6a81296452810225156430,
    color 0x549023a2833a7675861842970a64597683163781a710452152340,
    color 0x6123894437a45691a85315872a879706249894a75605163023410,
    color 0x34664282a707a17535890634825a6a7856175a989310423152740,
    share 0x2548769a5383319a44b72958985b1158670728a96903412012340 (packedPaletteRows 0 0x0),
    color 0x654294763590473a5037148972a849a5126a85678a10223136540,
    color 0x76348169284a946a34296a78a58193586708a2955901312021340,
    color 0x739a46594086249a108374269a45780a579a36895612156023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 3076] tree3076 (by decide +kernel)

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
    color 0xa43976a80293387a4563178929867879a41206547510525126430,
    color 0x8799336803652a157675294845761a85730526a8a814212019340,
    reject 23,
    reject 23,
    color 0x2539862a486a6740672913a43677a91405837a598910542172560,
    color 0x385a498368732952793a566a8931457698049a625601412021430,
    color 0x6948565a8735a727381406a974602465189483a92610223134570,
    color 0x2a742a654937598809153a7962803869a4798a575614125032410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2582136547a9469417947a682a8395318097a57a982560136023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6208] tree6208 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x63844142537a598a671598a03a1268297a84567a896560123032410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6400] tree6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x98703aa4502363924823a58975689a475198a08a645651712021430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 7168] tree7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 1216] [2114, 2306, 2368, 3076, 3328, 6208, 6400, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2114])).mp certify2114 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2306])).mp certify2306 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2368])).mp certify2368 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 3328])).mp certify3328 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6400])).mp certify6400 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 7168])).mp certify7168 ht

/-! Split the outside-star certificate at the next block. -/
