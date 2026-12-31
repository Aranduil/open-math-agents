import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1168_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x37446278957109a34ab15065523a8ba62878ab466810231517430, (packedPaletteRows 18 0xf100f4087a0114c026500512028814c212e089701496202308256000a4094903a42151092824)) [(0x842301489677a6934538706529a586582a7a749bb710321521430, (packedPaletteRows 18 0x128415202a8814c21020a0f04868125b08258116b0065400290292808920b4845230151096824))] [exclude, color 0x4357a182968870a427b6056ab8926547ba47550310231631420, color 0x4a77820b8363b4676b5409596715b076b135956123412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8460b631a74a3792b18a970397282496785647012013a284630, exclude, exclude, exclude, exclude, color 0x29a30417456385675a097a8169756a985768489130212432510, exclude, color 0x29a807959701563a683aa89564b3879137ab87b160252162350, color 0x91a343758a20864b46b958265aab398669583b5012421061340, exclude, color 0xa471634547018685b607562a59b8a74636a847b210323513420, exclude, color 0x53961799a40648485a06573a59a4536764a2782210231731490, exclude, exclude, exclude, exclude, exclude, color 0x5ba9364825082794a70562798a48a917687947a110323613420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89241035ba937a864645917ba93822158758219a5604636021430, (packedPaletteRows 22 0x23100f402b940248082281510838605c210a048ec4026105b022d8056b00a5403a902d4056920b4845a409d180e848)) [(0x1988a0477b5b3095a356956762584492a29a3184a703121421350, (packedPaletteRows 23 0x36022e88134082a0104c0225017240b8a024212e0a0d048b8225c1092048cc20260452c019500ca40650122480d180c842))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x832a9017ab240947b85761ba2898736173a54b5305124841320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x892430834b2a3568ab630ab56ab976059ba4865114592021430, exclude, color 0x96283757690576a3589642ab89ba873187426ab103521021350, color 0x24398656a2b176094559479b48a536376a85285102131032690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8665074512735a9b45261b2a8497863ab8167ab102431032540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12447a587a303827b976609489546b5a738961525623151021340, (packedPaletteRows 20 0x2a0454c0125001140a89054442a2115102082234052d8116c02b58052a01d4040910b4845a40ad1812848)) [(0x9735012468a8a4965465047137a9bb978269783aa510232132640, (packedPaletteRows 21 0x138108a203d081a501124059010c4206204d084082844122e0296c02b58042a001480ca02a4a05a442d2056848))] [color 0x49815830a9b2b974b640b25764985806356b960121383253140, exclude, color 0x49a2b576657ab10336279b21490478137a84589613245015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6ba97268a510423ab04582b51a54674561a9390310123435620, reject 0, reject 0, color 0x206509374788a603894641535469a6499542a7a118232152830, exclude, exclude, exclude, exclude, color 0x68a7047245258696a05872b31a369a5846931a9110234134620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2340597346086135b9287baa57899745a84296b110232517430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a9425767b39564ab19190bb36a782906545ab75614231012430, (packedPaletteRows 23 0x46010e880f420ba0414c01a501320238a014420a20470c08842441122049101486101b02216010a80549042440d210e884)) [(0x08b9a24369b34607a5387368b875a174b65457ba561a212012430, (packedPaletteRows 16 0x2c80060403009140299804c9012404f11028811c300e0916c20458052a0112412884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x314874062859a36b95a28a56989a45866825756012a31012430, exclude, exclude, exclude, exclude, exclude, color 0x018927a3944a78545b5908a7327389baa385756214215013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3864998b6b82403554720567a2149b49817965847010217516320, (packedPaletteRows 25 0x7c003d001e200f04158083c014508228105240988854421a109504858125c0529840cc08a60152c0255014a028490524421210e902)) [(0x29ba058464874923b35905768916b3b4816873544a10215618320, (packedPaletteRows 19 0x16800b04058087a204d00aa6015280a9205480ae240f0c0684204141e0906c2076045b009d404e910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x35802958b6a7863472876a02ab34b7a44a72860150131421530, exclude, exclude, exclude, color 0x2450a9491b854863a50676418a765838a9264ab130212652310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x254803671590368ba8797915465936a18b7832466b10242142350, (packedPaletteRows 19 0x560816841740289405c808e241710208284c111e0297012a60152c0155014a0264905244292046884)) [(0x2749810763a435b8a78305a9ba83a504889b32a45619212042310, (packedPaletteRows 11 0x3d101e810f402694024901a180d084b6015aa0152216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0ab9743385654b94597028ba53706825879a316211412023540, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x362404aa9b089721a79761a597846b8b47369b8210323163420, color 0x012385aa354870964a79684697658a7a6483556213712042310, exclude, color 0x328957aa9b47262795b29465105ab774531baba013142045390, exclude, exclude, exclude, color 0x01295a368a307647847a97699826a03a9874256213814042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x412a3678712b59138b9225957b206574839b6a815803671096320, (packedPaletteRows 16 0x4e0026801320098804c042600868415280a92034422e1817044a61053021d2054884)) [(0x2877360998539b2ab5130aa92464a309b143ab595615421014320, (packedPaletteRows 20 0x2c405e082288114208a0445009a600f28079203c809a240d11068813b081d810ec0285402280ad2050884)), (0x1a20527398773a8636b4564a692b439a763981548900121451320, (packedPaletteRows 18 0x2f008f440aa014ca01a405708448245c111e084b014b6105ac02d5016a0274903a421d2048884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19a67a08b534791848b30576896b5206872839a4563521a042310, (packedPaletteRows 17 0x3c001c041d1012840d30069403480aa2415110b8602409118814c2045201280ad2104902)) [(0x1b8742a86a30691b87930568491759467a2359745635212042310, (packedPaletteRows 21 0x17c00ba1025022a804d280392004442a0851024080a54049d8410c0886015ac02d4040940a4905244292116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x23a095b9643756ba85987307b64a52766ba9460140121421530, color 0x8b27073a40685913a752b875644a81614823a94130562162350, exclude, exclude, color 0x2398054463825a857748996421574067159431b016213736520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b734186459570a935809665a7b0a6375736a24b5614212032410, (packedPaletteRows 17 0x17c009a205d0826481512018844414260913044982144051e0252c2085804248212110902)) [(0x3a704268456574526a15907831989631aba965289010232138640, (packedPaletteRows 19 0x1e00aa8815408ba015c809e211710288425c10960483012761043021d8056b00a5015a482d2216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2153981459740ba950383a95076a39743a28556a14272032410, exclude, color 0x2768396453468b454799a4b73065781b97263a7011212032640, exclude, exclude, color 0x549036a95b862a908128a624145687b3895a6ab210343143520, color 0x9b627462084a39b349a7ba696057481879a368a011273436120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    branch [
    color 0x5a14cb43723c679538969b4c269b42c6b7063010127421530,
    color 0x2b3a84379745c51873852ca59a2767ac85064010921521430,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x763a756449578954046184632b86597238152010231832740,
    color 0x7a305ba856474827403b86a9643a86b78a802210131431720,
    color 0x69507a15325b9b87607ba4953c7a1b6819201420426136540,
    color 0x64a85a2c3173160748bc27615748658a739b2010523735120,
    color 0x4026a987372a7a93160883a79a921b7645b72018346146230,
    color 0x3248aa5349b9a67820a589c9b8ac64c985066210131531420,
    color 0x98a3282794b794058674c1541c35715784a85030129471320,
    color 0x65c9b5473719734c0a422163849c627645b71020315265930,
    color 0x2ab7a4975726a456684078b15ba7396547063310129431520,
    color 0x39c7bb572b98855283478c594cab78347a06a010493534120,
    color 0x54294ca6cbac6868a2b3a56824abc4b785063010131521430,
    color 0x2519884a4923a763067562a479648589a4793010125451320,
    color 0x06685a532b1758749c03c757b26953574647102341426cb10,
    color 0x92a3553b8b7a78c982273b9658427b8256064010131421530,
    color 0x4867156323599384c79b7810c78b235746a71026154246310,
    color 0xa736765614735a485bba34984536a9b5a3051020212432610,
    color 0x9847363a7957262856b26a56542a7ab749064010131521430],
    color 0x38615a47b96259a342560a4298b9645a6593408210183431b20,
    color 0x079827b3aa53462648356908491758943467849210123581720,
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
    color 0x6452797889105474086357a14679238967a02310513632950,
    color 0x0b86574a253476688a934b817b045a97b25942161b2021680,
    color 0x485687a907a352923838176698157a5796102310414264530,
    color 0x184b79380a3bab0586726543659875b6846824a0121541320,
    color 0x7b93664b063a89471047837955271686459b2510234152630,
    color 0x0887a6375a04b8973ca479856293035974492214151051280,
    color 0x0a85b465b42cc49703b357a46907c36a74792213161061250,
    color 0x088439259347b3a65054b78372649972ab796210171481250,
    color 0x8ab9332504a92b45b085294a875836446a6a5310121841320,
    color 0x017955392546088b764a483b8794039472496213132021560,
    color 0x410b29a88792582540c38566951b884659063210634534120,
    color 0x75680a4725a378b467304382b3964cba42380215181461570,
    color 0x8670974520915a413687a78a594705783a981326123036510,
    color 0x678b553930524bac9ac73a995a6b22bac6064210131421530,
    color 0x23856637307598703ab7a96824b76a7524064510121421530,
    color 0x9560b730486b647589a479547529085913281321623037160,
    color 0x929b48354b797b673053b46a6283486429480210151361250],
    color 0x5b3948634207887951093982b5729b45a879b06410721521430,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8ab4a7b427390581754506193b321468948a205210735132470,
    color 0x485937b2a207b64a8397a692b83a79b67943b56014121031420,
    color 0x6a3047576724859b94560b9846382b599b23880210131531260,
    color 0x39816462803a979160758a52764a7186b69738b210423734120,
    color 0x0435647b8386b711489a7805273a8945b1546b6210236152430,
    color 0x2870a4ba64a25786565709326b5b47a34376806310121531420,
    color 0x3520a6b47b298896428706492a9a4376b396406710131431520,
    color 0x8b7aa617230494b87605813a6b9486a1398a709210237631420,
    color 0x47a63818775930a5a690258938766051875468b214312062430,
    color 0x3a2895b56523074479670ba9ab8476a9ab79206610131421530,
    color 0x372895a4675b0839780bab28396a94824a72906510131421530,
    color 0x453075a26b86458a46987b362a8a596b9875406210121431520,
    color 0x93183574b42a9036b572586a9b688597824b956014132021430,
    color 0x4358966b9056a18879570327b924576835746b9120143243510,
    color 0x93a9275288025ba78b593b7a843597a86739a06410121431520,
    color 0xa456932380a3167874709652188092363674578125124045a10,
    color 0x6a5428763826998231b038534a4325a835b4aa7019461051260,
    color 0x6a08a657013b4569443893b71a9468a5b376a87120212432610,
    color 0xb2277523089b4a79889a268395539ab79487506410131531420,
    color 0x3987a262094b597347856b3297654ab35783b06410121531420],
    shareMany (0x324a5b3127073b497a86807a4656ba8319876a125910542182340, (packedPaletteRows 16 0x3c4036010f005340209204c80ae2417110988134211a088f024680a4c04a9840aa02)) [(0x23596a76ab0b48971986708a4658496715374219b8102521523a0, (packedPaletteRows 12 0x7c081d100e841530009205448221096c4096103b00a95006a02))] [exclude, color 0x907a6914b7386238b56094653591688b56321b2014272154370, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb9a37a29b520a863b5086769a35897617853408120121567320, exclude, exclude, color 0x047a28413b56a853a9670564a8b76172a63856b310242152340, exclude, exclude, color 0x29980615a3a1489738940ab5ab604884ab26956613212042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a278966122794a5493b1bba57605487684615375601853031420, (packedPaletteRows 19 0x5e02128417408aa014cc01e500514048904c42222045050282404111d8804c2026042300ad5016a02)) [(0x8ab672a192358907ba79029427a4056877318b455613641041320, (packedPaletteRows 15 0x4620230113408aa0134c00e480d20228901c302e048ac40260412a0154806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b3219b8a3789a97b628592a04658791a876556403141041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b85b6524098a474670a164a521a9b58a84b3569710323183b20, (packedPaletteRows 10 0x1b010124078880c211a0909024780a3c04a58812a40)) [(0x32780b5587059a714676ab6ba82129658a9563819a10323123570, (packedPaletteRows 13 0x94202a015cc01a211710208282409118808c08460122a0114808a02)), (0x534a08b6940368414598677689b178a6b2b76a91ba10232172430, (packedPaletteRows 15 0x2e8017100b8405c082e021700858023a0454a00a204105048124c05118052a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x67489625b8b19451794921b63075685387426ab012324083510, color 0x39a589a78294a3b47014664378764058b8a79b8121232061a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1728326a979842b4930576684974b637837b91545605121041320 (packedPaletteRows 18 0x2b100d4083a0144c0225011202b89014422a181508498284c11020294c20260453008d5014a02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x173664253469b83508749b588743563897154a4020121571320, exclude, exclude, exclude, exclude, color 0x543aa826b654a974067827b9071368b8619257b112325058140, color 0x830523196957a685076a4158673a58325867496410212742310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b75907164029637a8566b8a756ab2958704ab578a11323021960, (packedPaletteRows 12 0x3c105d0812804b3009890244092085502448091310118408c08)) [(0x0465647a341536093b79b83a79a529a6810298b48212523014650, (packedPaletteRows 11 0x3e02068809408a94034482e220d10218280c1226028cc20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x05286a34779562a79a80219a78915087781a665433152021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x982a234349148556b10576ba9526ba34871369a44800121569320 (packedPaletteRows 15 0x4e0427008f8028a1045021e805530039403c80ae211704878212c0919840ec08) [color 0x23a568437794568a70496854a1176a589528ab9100212612740, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x150374a6719b8a950687b98a9a8b37823a57469230125825310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x087538792356487b25b40965b9749b06712946a5a611632021830 (packedPaletteRows 12 0x8a104500ae2207108484214141204830123620530829810ec02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x7640a03b829497ab89a8a9b79576803187645561b3164041320, exclude, color 0x3860977a4b526b6a810497585ab098859463a9b211523031620, exclude, color 0x6550378264917429087a48957840652b7451649311232068130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4baa632828749b879b05769b425139048796b8a45615126041320, (packedPaletteRows 11 0x6040a881142039403c809a240111038604310298414c08)) [(0x4a963923204958783a05765782a1673588365974ba10124741320, (packedPaletteRows 12 0x4c10151016811540269404480a22053084b6204b08258116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x63b2a9843714806578930b7a2a4b98763b9932765010241612340 (packedPaletteRows 12 0x6c1036021e8415300b9405c90264055120a8814421060a11014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x04582a283318647a9356a90465936a877839557160412912340, exclude, color 0x0341569a82503a39489a44829a276850ba89656613521021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79088255b3138746a5636ab0465367a842436798b010212412350 (packedPaletteRows 7 0x3e081f0213420a8904442060883042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04aa48927390a8b96259b6b7716850395b26a56183412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3575261ba609a87445608114396a85364926a4578710232432510 (packedPaletteRows 11 0x5e200f0053402794004902640570c0b84254092a0293012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, color 0x34802569753a879a0618794694a0651a5687956213421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9b7862a1a54017864b0576a158934657827ab5845030212642310 (packedPaletteRows 15 0x4e802720138809c104e042700938028a105d0212480d10868811c21120907024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x784552394827609a63418065a9281365491564370a10327178420,
    color 0x9385021296347a984786607571682309818a936456a5124041320,
    color 0x8995283a3650a7683a57071965464738a423a9167610242142350,
    color 0x76382155a9492a07a738968257313859a94a16856504126031420,
    color 0x940a526a6938571464697087a9673195a25748a14010232132560,
    color 0x8798107a35643834a805676942a4a907871369545625121041320,
    color 0x7580562502378429a464a9a3615386a714a869179710234136820,
    color 0x387368a5249a0759430675a27984036789768a346515121041320,
    color 0x95103837023a753a7667a879a56a8695021689455644121021430,
    color 0x7460539a0193474a58852aa81961758609378a565623412012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 1284] treecertify1168_1284 (by decide +kernel)

private def treecertify1168_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3b297a9828a1035851306a64a284a90367573b495617421014320, (packedPaletteRows 19 0x5f0022840d408ba024ca02a24151022860440915840ea8054904a422d20968c084425a122d0894824)) [(0x073b528787a1943421a90ba6b985a936078389576416461015320, (packedPaletteRows 24 0xbd003d0216808530089401c8092240511028842c212a0909024580a13082d8114c0485802aa021241690494605a21290896824)), (0x3a8291585479a464672067b237870648395846b56710231531420, (packedPaletteRows 22 0x2f0115420aa0455012a804524098604c1426091304286105b01256012a80a5202a481521148c0b4421212290896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9356842776b3455486057a7139048976275988b110232912430, exclude, exclude, exclude, exclude, exclude, color 0xa3b590ab37261a741207597a3b5740866549782114232059430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3298a046a7bb1326b8918942b5893b86778143565607421014320, (packedPaletteRows 18 0xf10078206a103c80aa1813084b8285c109e024ac2096044b00a9600aa80a520528089210a842)) [(0x1a685b344830297397a5649a8767389a6249a1876705121021350, (packedPaletteRows 20 0xbc801500ae6017120b8884c422e209710248425b082d8108c0255405a902d405292034815a30090916842)), (0x37a9406582ab126a792285592a7469385185349a6503461014320, (packedPaletteRows 22 0x2f08078207a020d00a25017240b8605c142e0917044b8215409060256c20b6044300ad6016a8085013a4819210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3970823a594a136157019456534789287695497160282462310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a6b53975b6739a9b41054643a1076458471a2b68a10232412730, (packedPaletteRows 17 0x13420aa025cc01e180d04886044300a16010a8085202a80a5221090884811a30210910842)) [(0x754a34a812798b53676021869340754682586174b910352162730, (packedPaletteRows 18 0x168105402498054a026481520248904c30260a1304498215b022d8046a40a48852422920508c0)), (0x76a39a8412743a69575021854390764582695174b410362152730, (packedPaletteRows 21 0xd4082a014c482a2215108a8825440a20914c08a60142c0255016a40b5015a442d2110902b4605a142d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3987451ab20794a4b40388514a705629b5817ba122513073240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a9b34569a267b567826aa712918b054a7458a95618313013420, (packedPaletteRows 14 0xf20018104a014cc00a4809202b8901c408a180d08445805aa0112410884)) [(0x095843b56792b8a8297280b91261a8049b64b7695614313013420, (packedPaletteRows 17 0x7900aa1034a00a4811202a8903c440e20450c078283c0515840ac0856025a4429208e884)), (0x09b8a34568226aa5297260b912817a054b84578a5617313013420, (packedPaletteRows 12 0x3c804d01128049202a8905c420e204d084b82422c011240e884))] [exclude, exclude, color 0x0a82714938564645a365071a8540137a43589b9219219068420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x368561082594794a6479572456957a86a97388a012323043120, exclude, exclude, exclude, exclude, exclude, color 0x0651397b29485749b8a072785a8b70659768456312324043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078a3b968426aa5b2927096b74a0986b49b5656114313013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ba741389854ba37890567ab5786357b88179a545602121041320, (packedPaletteRows 16 0x2c4016021a809740208884c301a108904868125308258106b0095014a482d2106902)) [(0x284a37106b794537a805675a798493a5816385a4b802121541320, (packedPaletteRows 18 0xb1005808a98034a026480f104788134301a109305098212409118408c0866011aa0194052908)), (0x74236810684295ba950567a9b2657493813579849403121871320, (packedPaletteRows 19 0x3e081f01094204a041ca0222411108286034212a0917024a6105b022d6016a80650152482d2216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a5016b94a75572824984b8518947b52b79a98103132024730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x954a51283b72b8763a80b54650873941aba839716710242149350, (packedPaletteRows 19 0x4f002740078809c082d082e8055280a9203c480e180504236102300955006a0224901a41092056884)) [(0x534b0236a939ab865a6b8546508715439128593a7a10242142360, (packedPaletteRows 16 0xb9804c902e40550846828040506024ec0446013ac01d500ea0274903a441d2050884)), (0x287a99a3136548b43860724657651a39835a86710810452126340, (packedPaletteRows 24 0x2e0016080b00574208a0454902e241311048844c4096180f08478123b082d8096c02b5804aa0254048920a4885a412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34752096ba564ba5697a046561397512738a6a9013242172340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x137650a89277a383a64924976b983647aa8431965602121041320, (packedPaletteRows 18 0x2f0097404994004412e109704478215c092e0296c20b6043b0095600aa8055015a48292116902)) [(0x2b76370438995ba59605895a64a385079146897b5612421014320, (packedPaletteRows 21 0x17c002c4016022a8411408ba020d009e600d28078883c420e1811048760453010d6006a02b4905a422d2094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07a56474b924697ba8ba268739807b4a843a765139121031420, exclude, exclude, exclude, color 0x2418756ab17b54668935ba08b3615a3685a4b5a102324043120, color 0x398520676407389b759a71366b78591026b8aba115232012830, color 0x08b92589258179370a427968743059431697856316421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31685281a44079b759640559b48085647924b7187b13232062130, (packedPaletteRows 19 0x1e0206841340289404c80ae24150c0b812340499840cc08660152c029480aa0284905244292114902)) [(0x36814a28967098b69157044a57607654825479b68913232052130, (packedPaletteRows 20 0xbc101e022e841530019200c80aa2415110488454412a204f0c0b8124308218110c0245802a80ad2216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34571098668a429a542809a1476547a52479176013932821530, color 0x7a5032ba295a7285784626480856474368a1b6b110313783520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67304285468715463745b95749a815630526893aa010292132640, (packedPaletteRows 21 0x178087a105d021e808f402b8844c21220a1104898225b080d8114c04b6015ac02d405092084884242292096902)) [(0x25308a474635ba951b8969a2470b9581695821738610243132540, (packedPaletteRows 18 0xb008d4087a0254c0264057120a88834422a2095102784234121e048f01436103b021d6016910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x730814246a27b85636b48226805719536b781ba015243136740, color 0x35769254ba58708621b28680415769746835169210343143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0738427b963294684b9580a72961ba05897485735615123031420, (packedPaletteRows 13 0x158086a1044a01a2415108b86054121a049301236105301295014a40)) [(0x0829428a963ba563ab7850b56a21ab04856457635614123031420, (packedPaletteRows 15 0x3e042284114088a014cc026481320268903c441e0a0f01436103b021d8096a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x814a952a66389b596304742675b741865b4a896012523034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b340768173a9978680a6a9238a9b0474682b56114326021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b34796283749ba98305765268a6a73b83a9b1848602121041320, (packedPaletteRows 12 0xbe002d022a241311058843421020a0b0487821340921500ea02)) [(0x14367ba2897485a95305765278a3a79689a851348602121041320, (packedPaletteRows 21 0x94204a04250126804d30069403480ae241711058844c408e108105078214c04a58416c08b6015aa011480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x864a26a972573940578972a437491656a317441103128086320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034a7589a616947b5a85674656973581023859a1b810242172340, (packedPaletteRows 9 0x1a002c011d080a20430c068125b08258086a02)) [(0x253793b856178b64890674465904836abab73291ba10252142350, (packedPaletteRows 17 0x118809a0255009e50152023890544086181308418225410a6029501236105b00a55010a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3a750882316977854b4465058b93a76427385ba210162462310, exclude, exclude, color 0x32059782947597a1b5a45676805139ba63297a7013462162340, exclude, color 0x025a529784369349621465837916a0148679aa7310452182350, exclude, exclude, color 0x0732ab2641a98b4367950748a05392532796b659141a6032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16835a789ab7937a39284276504a3768993481a75602161041320, (packedPaletteRows 15 0x5e101a8057240a8845c302e0a0904808225c10ad8410c08b6025b0095500aa02)) [(0x17964ab823279b3586489b6250857649bb3471695603121041320, (packedPaletteRows 18 0x1e840f408ba0154c0225015120988454412a204104438125308298114c04a60152a0294814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8394965670253751aa14378a61a54987ab78427104232016930, exclude, exclude, exclude, exclude, color 0x1a492596a026373188ba7865847a655463a8765307421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x635079a836749a46ba812984610279856ab786235810423123740, (packedPaletteRows 14 0xb011540298884c409e1803084b8285c05158104c0456013aa0114816a02)) [(0x127940a697a2b38475b0b8a24403758ba3ab51745635121041320, (packedPaletteRows 11 0x5e0222841330069404c900e404d0c068423b022d8056a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2386509a31596463470a7938861a59697a84170012524143620, color 0x3857986b472614609a454a104698578679351a4210323173620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4975ba67341072ab62620836b5905a7b491829642913532015730, (packedPaletteRows 13 0x9c004c802608130111402b9805c44222043048680a3b08218110c04)) [(0x2355097164a8657ba640899a457638470918624ab411232032650, (packedPaletteRows 8 0x7c103d080e8107402a92054302a088ac20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x89b605652692a690987b581413a4b08545782a4313142021390, exclude, exclude, color 0x755a872b44063893406316275940a8673497593112923015420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18230392b779b7489a60a8976403b68a7697b134564a121041320 (packedPaletteRows 10 0x2e840d402394034808a18130145610130215808ac02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x167a2970373498209a59789035a76448a925756341512042310, exclude, color 0x0a31488b97a93ba6970a259b80397b479b52a56213124024310, color 0x05a4283648a79865a94456613789a028a931697130212612350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6245107b026847b9ab69359849374a18089145727813532025160 (packedPaletteRows 16 0x6e0036082b020d8082a104500a24043120a8885c3026109505088095308298114c02) [exclude, color 0x285a98105989ba37804419b7374685b47a2396a031212b52310, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, color 0x0259864a531769a01a2159784a305243a92b5561b3646042310, exclude, color 0x3a5046b20758b7296baa8b96987ba07294185671132320a9130, color 0x089823745783b97571945663549b802678934a9110262462310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18749b2520b37a4809a5a852434a0685b65381a45636121041320, (packedPaletteRows 12 0xbc4034809e241310898824c408e048d012b6103b021d808ec02)) [(0x0a86137949b294232a60b5478839057b471b48395625151041320, (packedPaletteRows 17 0x17808aa1055022a808f402394034901a4053120b8844421220491014780943080d8096c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a08537825264a475610b3b46a9658937ba364577a10421318520 (packedPaletteRows 12 0x9d004e20270413810bc0455082e810d0841828141212048d014) [reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2145839786073a3498501798a467a914364574a012625918320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa86312b35a0b9279b8405628a9590ba58b168a495643121041320 (packedPaletteRows 10 0x1f04158107a1015021a600d28078901c211e0497012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x61083478762159b35659874567069538a95b4a86ab20421914320 (packedPaletteRows 8 0x1a103d01068047300b8901c408a180f024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a9778b6930387b310654a8968435b96735964185612421014320 (packedPaletteRows 10 0xb1005808aa0255009e240f10878814421020891024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a086257569631a479497a53912305a9761673458710324145620,
    color 0x8a792839180347a7655076164a5503a9832759846541212042310,
    color 0xa740243587359a865979166546347981092368740a102a2162350,
    color 0x8a68175a572348745a264278539406a87916a3755609191041320,
    color 0x87a56395a424866490154895a0628915732567987910323123640,
    color 0x283412679a83476395a46a78283405a96a1397685609121041320,
    color 0x6a0854267354953137864687a2079516aa2576818910243132540,
    color 0x8754828693a539a57064a25760649387a4a693756512121041320,
    color 0x7a403a4882976391978025691082693a53987a645615124024310,
    color 0xa9734823508a963a07612a69748a0697534975686512421014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_1344 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 1344] treecertify1168_1344 (by decide +kernel)

private def treecertify1168_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x38928914646510b48367a056ab2375608277a9b5ba42131029430, (packedPaletteRows 16 0x3e00450822810b4048a013c80a6221310898823c40aa090304256043ac015500e848)) [(0x415368b94289b3280a76a674a983507546854b299a21351061230, (packedPaletteRows 19 0x260206a017440aa0414a0222411102b8605c142e0917044080a5b401d500ea4004a05a421d180e848)), (0x04532873968bb9174a165a60249a878096b976235b31241012340, (packedPaletteRows 17 0xd880ba2044c00e50171408890444422204f084b8245c109e028ac40560442a01d21148c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0349189a4655b3a7855068a549a26807963b86b232141021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a668249a739b173a19b60569a8b2438257324788b01421014360, (packedPaletteRows 20 0x5e002e800b200b8805c0455082a809540269405c900e4041110b8605c14260917042761033020d5008908)) [(0x835a26418179975242a470565689a460857b94a87931231031420, (packedPaletteRows 17 0x118203a041d009a6015280b90134481a2041050b8215b40298416c08b5803aa02d2416908)), (0x7943843518972a9b4a5870a5b1768629b371ba835602145021340, (packedPaletteRows 16 0xac105e022684134086a024d008e5005240088824421a1085048681234050da008c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a6524093967143a154806567358846745a769a201231712430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5379880272a508693b3567a5465194367a069314a612142042380, (packedPaletteRows 15 0x5e081700974209940444822221110818125b401d8408c04b58042a02d2092884)) [(0x62518b046974387968a91780465043785695793aa912152024310, (packedPaletteRows 18 0x2f20175002a2015082e6007240b8a05c482e2217108b8825c408e1814c2036021aa0292416884)), (0x23583761a185a84065a930974659048736567b25b7142120423a0, (packedPaletteRows 19 0x4e012a8807402798034809e240f108a8600c212a0a13044b6804b082d808cb0035405a482d2096884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7859824a363703468a9170a498065a733719556112452012340, exclude, color 0x0713428a5658496a5689807937496378a5564a7123921013620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5413802727a079367a59a654656a58199851468312142042370, color 0x59ba38426b70547a46b9a6b514a02687716a383212313012450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a8362308b4703a1815ba54b874b507564891b646b12672572130, (packedPaletteRows 19 0x57000aa015408aa024d008e501320298813c10820292d0096204308258112b0005204a500d2406908)) [(0x03845ab1816762345b49690a8257b6790a8267385731421021340, (packedPaletteRows 15 0x56402aa007420a98054422a204f0c078285c091a0296d0086105302156012a40)), (0x95b3703a546701285a54b649b8216297b80178948412314023750, (packedPaletteRows 15 0x4e802704138085a041c809a220f0c02812340519a00cc2086045290192406908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3487a16a8b657b2a64b350687293548726578ab021321051430, color 0x0213495a77b785b4a8535609b887094ab394a46132912012350, exclude, exclude, exclude, color 0x81635ba47a672835a4755602ab7954b743b8ab9031421021360, exclude, exclude, color 0x6200a359ab94360554b27397ba587160492ab7b121634142530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8369a20171409265ba8a4bb249779836a404b3a86431261051320, (packedPaletteRows 19 0x46801704118087c021d081e8093280990114482e210f08448212c091e028ec2056042b011d6016920)) [(0x03628921314547889577a047862a5706934b95466431261051320, (packedPaletteRows 22 0x2b00954043a014cc02e405311098845c40aa108b050582454112e0851024b6805308298116c04b58012482d2116904)), (0x086377b54462456652aa099413b1a7850b65b813b312312027540, (packedPaletteRows 16 0x8e004e022288114208a043c441e210f102a8284b4025840cc0896024ac0252410904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x520397457a8973615a4809862a438576a74611a023121894520, exclude, exclude, exclude, exclude, exclude, color 0x526a174346a6a4b88b5931583b70546a687ab78012312523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57a1b294a4583071b914706539b5ab394a745a896702132832410, (packedPaletteRows 16 0x8c202e080aa00f4087a014430220a1104888225c092e028cc406610330219500ca40)) [(0x1a42ab7483668293b759a065398275624874571a9702131051430, (packedPaletteRows 17 0xd840ba801d022a809730089405c482e2217108b88104141a090d04246105b02195010a40)), (0x65337194259792a389a680658475bb864574a826a801421071390, (packedPaletteRows 16 0x6d0016201b0103500ba022d008e5007202284204141e0857024b80a13100d840aa80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21364b139b70947584065a6573548167475a6b8801232a52430, exclude, color 0x3607450a8543898547065192379840275749676212136921430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68b7943594a2a480b3826075a67105983a65a189b512142021340, (packedPaletteRows 10 0x1b400d8806c201e0822810f28079013b081d8086a80)) [(0x034ba9248b623978a79b66a4465178b30a9a71365812182071340, (packedPaletteRows 12 0x3a105500a66017240b9014c408a180d01446102b01155006a40)), (0x2139605789b7043815893ba94653b897a46a782b6714212042310, (packedPaletteRows 13 0xb820aa014c8082220110438423c141e090b024a6105b0115500ca40))] [exclude, exclude, exclude, exclude, color 0x5274a83b361a49389b8974659650731a6397b07012452152340, exclude, exclude, color 0x021988a5a6448369394b590b6a4790856a56465132312012430, color 0xa167b37848643965274960789b3547689b458b90212310a1420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb35816768a24790b9498549107854ab67254656123123038b10, color 0x3a89745154428a29b8867769ba73914041b756b012312023480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58a96272637b397395801465103876493789292014562148350, color 0x84675263103a6493b87a94653594b810b583759012842172360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354a728998b10a8b476065b63a7497063a88b5766512132032410, (packedPaletteRows 16 0xad005e020aa00b4205a042d012a5003240a90124412618030484812531025808ea80)) [(0x07348193a923625878ab702546a9750346858a496421691051320, (packedPaletteRows 16 0xac400d401e840f4087a0124a02e2215084b8281c10ae0296c40b6045b0121500ca40)), (0x21587096a8576b342ba4b05928a304ab96893a586431621015320, (packedPaletteRows 14 0x2b10034401a104c809e280f0c038423c141e090f04478215b1015808ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06b453731878126ba780927985568ba0975649a123213053b20, exclude, color 0x24760833a4930a75a90966548930716a5692878141272162340, exclude, exclude, exclude, exclude, exclude, color 0xa258474a4906236707556a98813097569836ab7132142981340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x352b9247ab381421673759958ab0a39564b49ab36401621015320, (packedPaletteRows 12 0x5a0144900a21110c07828441122084101476101302298090a80)) [(0x7238a3649b71a95a9180566587b48596037b75a85621421014320, (packedPaletteRows 12 0x7c1026010a8117402398044a02e404111038815409258414a80)), (0x62387194a894862b4a30655278a3a52698776a539501421071340, (packedPaletteRows 15 0x36081b0103500ba101500a24057120384224121e0857024080a5b022d8092a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4935009381ab4969a40658513665408724ba8ba121232851430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25561a77934692947b065b794a02685782b976b331421051340, exclude, exclude, color 0x733848aa24761673b985962a0597834a8a65464201521015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034b298756a410715637a982a4668b53a70a726b9731241012340, (packedPaletteRows 11 0x1d00ae600b2802882243022090d01496802b08298116c04)) [(0x3a52963b7ba48095a97056b128380415267176a56972139021430, (packedPaletteRows 18 0xf1011804aa2055022a808320248a04c442620490c088425c12120851024880a3340158108c04)), (0x41882039a5769a3736b07bb9564374580a69a6875621241041320, (packedPaletteRows 12 0xac405e0206a00f420ba0454a00a24051086860430821810ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a46489236816a8573b78926b4930ba62b7a957731241012340, exclude, color 0x8257304ba461531372a4a96707385a64b6a7856621851014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248a07a61302b957534b5889127917ba4806b71a5643923031420, (packedPaletteRows 6 0x12805110868214c0921a00ac20)) [(0x084a2865697230a7594b783219649318560178a45613527031420, (packedPaletteRows 14 0x22841140899205c4426180908498284c10ae0296d00b6205308298114c04)), (0x48757026a13a7492ab80529b538369a8054634b5b821631016720, (packedPaletteRows 13 0x9c004c10260206881140278904c421e208f10238423b0815810ec04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3106274a942b97a85650646b8a563b27793b589021349753240, color 0x732b80b368764b43a7a2054a091583672876556141582012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1257894a74b6b47396339b1a4065b9a76a17556032152021430, color 0x7951836a4075a38a2930963a7b028b765a45856241671021430, exclude, color 0x04371182a9579874790695a3a580943639a8656241251031420, exclude, color 0x02b17899235a4b3965a07687395670a9795a656441321021430, exclude, exclude, exclude, color 0x07259b428a0598a48b939527739a8b50ab57356141231031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31768b95b204736b869058a487949508b76798655621241041320, (packedPaletteRows 13 0x7c003c401e082b01078041a80550226501510828245310298414c04)) [(0x317925867a0b134b896075593864580b976645977a41232012430, (packedPaletteRows 21 0x7880bc1055100684034081a023500a25015240690154502e2405102886054142a0915044a82124092d880ec08))] [exclude, exclude, exclude, exclude, color 0x18527149b309857b8a4ba97ba24295b7a798456032351021430, exclude, exclude, exclude, exclude, exclude, color 0x2834ba5606751458647693457a7098baab7236a101232132b40, exclude, exclude, color 0x2978b48b302985a53779a19a2b18974bb45a656043123031420, exclude, color 0x01369729457a0b98256b9a1237ba1940a4b7356241535031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a831469b7638520449877a9257369587606978a5621351021430, (packedPaletteRows 8 0xbc400d40128415408b9405c30261089024)) [(0x37a4485197820896ab92380b1567309b48a69ba55612362021430, (packedPaletteRows 8 0x3d005e0812a00f4407a103d00922409102)), (0x38471035a56296a47789a095b476897305a6a9835621421021340, (packedPaletteRows 10 0xf40158803c105e0206a017408b8844c210a0905042))] [color 0x436310a598729b843756b6ab7935867a87a9656012592021430, exclude, exclude, color 0x3810462ba5921794987150627935a1577635b69041326573420, exclude, color 0x04a398522799170414736759a88456a96a47556321851012430, exclude, exclude, exclude, color 0x01943b6b85475203693589a2574668a536b8956721471021340, exclude, color 0x8123936b79709ba3925b5a562435a86b4b58656041241041320, exclude, color 0x3a5681717928a64573794849a7254368653499a001321421570, color 0x789109548304a835a3479a62564736a9503b256621721021340, color 0x26714a8a8609275a4705639768804a6778a9396431231031420, exclude, color 0x952711642498074a7906573a266483573495ab5a01231631420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036b18a785497483a74895404562a907568b7a62a621621021340, (packedPaletteRows 11 0x4e1006a0074203a021d00a6481710298604c14260913042)) [(0x73a518b98925a1307b38a0244562063a94769b789b21561062350, (packedPaletteRows 9 0xfa007c101d00a2501520218902442221097024)), (0x9763a04954b27a439b826170456063875ab357188512652021340, (packedPaletteRows 11 0x56402704138047a1054c01a4057120a88854422a2043014))] [exclude, exclude, exclude, color 0x946027a478b40389b379056537a904878b76aab112312812430, exclude, exclude, exclude, exclude, exclude, color 0x069531a18b2473b979a6b0537a7950b6ab89656421321021430, exclude, exclude, exclude, color 0x428376569a594758a418b9ba70ba5196a519636012472012540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a34879257482a174b5068373a8645976b45970021321513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0764235837218a395a780695842493a6087b9a675621451014320, (packedPaletteRows 7 0xd101e8117402b90114442e2057042)) [(0x03a99462736b51802138ba285a6478593606a3895621451014320, (packedPaletteRows 13 0x15a00bc204d402e880f280b9204c4826221310878605c122e0897042)), (0x0a64875a23b18930679b2a958b23974a580438675621451014320, (packedPaletteRows 9 0x3440aa0455008a501111038825c140e0497014))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x054b64139a2368ab7bb903a954670548a468995121352021630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a4576a796418318b353875a6082475a8524656031271012430, exclude, exclude, exclude, color 0x3560119a7a43866a075847394895207698762a5221341041230, exclude, color 0x827025a74510736bab94a6ba82a3689b36b7556431261014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26b514a338674024986056ab7898029b5375b9289631421071340, (packedPaletteRows 10 0xb01035006a043501168057300792054121e0851014)) [(0x8a9a20386571379b31506547ba634598067765485621421014320, (packedPaletteRows 12 0x9d004608230115420aa023d009a5013202b89014420e1097024)), (0xba7480b365a1842481a0565a72b3256809728b7a9731421015340, (packedPaletteRows 11 0x36202f0417804aa0215009a500f240888844420e1087024))] [exclude, exclude, exclude, color 0x47399246a57b74ba8305667a85b503972b5a956131242012340, exclude, color 0x418720a9936a38a5376687593954768a7648556021421014320, exclude, color 0x52834b604658a87571939b76018357966579b97102342123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063419b58287a4947a5906a2975792a3065857635631421021340, (packedPaletteRows 10 0x2f10158086a044500ae5011102b8603c210a084f014)) [(0x073645157a864036459b85978a282a76930298675931421021340, (packedPaletteRows 13 0x158407a101500aa4807202b88824422a1811084a8285410a20497014)), (0x01a228759984b6337858b064b7249708ab6b63a75631241041320, (packedPaletteRows 9 0x15a009a203ca026280512098284c12260847024))] [exclude, exclude, exclude, color 0x93561245905b4aa4b605662ab9340687b64938b281231031450, exclude, exclude, exclude, exclude, exclude, color 0x263741684596b379a5560ba597489a37ab578980314210a1360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0659382894057ba51ba8a47b495a7630a796356314261041320, exclude, color 0x8341a659408793a7980769274a90753a7a85256231421021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x173352a9ba84b049738964369715848675a4b68a5602572012430, (packedPaletteRows 10 0x740038401c1015401a840f402a9403480ae1817048)) [(0x91556309a6474a318b78a656a38252643712487987012390124a0, (packedPaletteRows 18 0x2f8017a00bc804e20270417808ba803d08068117402b9802ca0124805202b8905c420e20570c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0934a386974619782a5a4650825a364085758274a721231016430,
    color 0x681543a72a580375227980694369a9820765a5647912431014830,
    color 0x3764a9246a58839078457056691350a8697285a45711232012430,
    color 0x7258a31469349830aa6970a6465503967144798568121520243a0,
    color 0x41978207a85672539a3864924863a6948576345a5601a21014320,
    color 0x089943a1875423a5965a750673698654087a46272811232061430,
    color 0x439270164890a85a6475969a127827a6490756896513213032410,
    color 0x52639a9498a703186437607a87a35618079a5564a412182052630,
    color 0x93057350a6414a9877814065629a3a48057482968521231612430,
    color 0x7548a08339408256aa3924a956491345760671932612172071380,
    color 0x51672834a98204973837aa978253a964857453966401261051320,
    color 0x0568384a7a1217964429053917a4739608aa94386512862023410,
    color 0x8a63595154724937a832a84197a10386759928656703142021540,
    color 0xa49865a737990243a246850686715013458978977312132021460,
    color 0x794a12a64590346695805738795a38079468647a5621231031420,
    color 0x257416a55830296493290a6a487089374a6a89757031271641320,
    color 0x6a480893619743a751607537956425980a6569488a21231012430,
    color 0x8279407396513a827651a0652a896a4683097a595731421014320,
    color 0xa720320859413894794160568537a69a057796a56841231512430,
    color 0x934a854771826a309372a0944655061379867538a812562021340,
    color 0xa8942367368705a9121506697a2053894678a5431741231058420,
    color 0x42791753a683569859a50768a9220487a3697a483a01321621450,
    color 0x67483795670234a396806584a59a2803657235985a11421021340,
    share 0x24b3a03748639725b65ab0688791468302b7b19a561214a021340 (packedPaletteRows 0 0x0),
    color 0x84a30956684402873259398664576319a80371a95a12172021340,
    color 0x4874a02125a039857a48763976167394a50965845612132032410,
    color 0x74359287684185716a4569875a22360a45842936a901321013470,
    color 0x74480389a90a615a52467829657875a4290395645612313023410,
    color 0x7aa9151534687025794065642892059a3879382a8231421071340,
    color 0x9a1562a73208735683770982496037a94583598a56412a1041320,
    color 0x621057a35298a36879278095a67083a7459378955641241041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2066] treecertify1168_2066 (by decide +kernel)

private def treecertify1168_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43867024b738b748aa9b39a38b1951a749829a685610212012430, (packedPaletteRows 13 0x98203a0434a01a4801140b8605c142e088ad0056102ac00d500a920)) [(0x23a68037a853b974a9758756a916316978a4852a5610212012430, (packedPaletteRows 19 0x5d100e840940269405c90124041140b8605c142e091704478095b40118416c08b58022a00d2416908)), (0x4376802a78b4b53467593ab893b571895a424a855610212012430, (packedPaletteRows 12 0x9c040d011a60172406901045026091704478125340258412a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x41b730852743ab488546a769a2378a5767ab856210316012430, exclude, color 0x826a49375a945806938a357759636784a5456b7120121021430, color 0x4133295b658085738746986a82399b457694556210716012430, color 0x6257a238a750897438958964655a4937943a549110142062380, color 0x3429748a79b073ba85a3518b79a19487b945a56210312012430, color 0x38147645a917290827b919867b2a87695983765140363023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2914a56370768a9784875a81637a98454582a56310232012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x214630b7538a75846b53aa8b4a98b35a69a872355610212012340, (packedPaletteRows 18 0x2700434041a0134c01a404114078603c141e089304288124c049da008c20b5804aa01d4056902)) [(0x519780243349674a5a389968465837695265a837ba10212012340, (packedPaletteRows 18 0x1740154201a020d009e500d24008a044212a0493012b6805b08258056b0085403280ad2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a71473978482a5a8498502986504975647a5613216a021430, color 0x4357a846ab20683593151a767ba6b882b17a556210845012340, color 0x429813a9ab79640365377b5554687938754b9b7120123051420, color 0x316598478762a8939a73745663a9087493258a2015212056310, color 0x24856734b38027b6478a59a875648b396b54765110123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36721a9ba460457b873498354b6795597426b65210513032410, exclude, color 0x8294703856764323811a94653561896573928a9017452127340, color 0x973230a64058437a89567648462893283576484110217952310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa341627b84505a45b698167316b97563ab284a756510232032a10, (packedPaletteRows 15 0x5700268087402b901045012109105098225c04918408c0886013ac019404e920)) [(0x278a314954635b095b68a4b6a7806859459482766a17212032510, (packedPaletteRows 17 0x178081a801d101e8409280a920548086210705038241c110e0850c2045801a80912116902)), (0x783250b69463a47a495b45621ab1725969a471635610213032980, (packedPaletteRows 20 0x8e003e081f01138028a80451022841140829010450121095024b8095b400d8410b0055014248212116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0419a39436258aa5286b0798638659b48b29556142a31021430, color 0x61589487453640b376a5972915467557329849b210213032610, exclude, color 0x2b483956453a7068176a76850846b37a3428b561152a2032410, color 0x962753495407a8454b5a89543879262713a988a110321023740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23467b8495b0b253479b6a79837561697a549a725610132021430, (packedPaletteRows 13 0x58208c0434a01a4041140a8885c422e209104846105302215010a40)) [(0x23a69b84a45082739974679a8397617a64546a525610132021430, (packedPaletteRows 15 0x16082ea01730008a05c482e2217108b8824c091e0256c40a6102b02155010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x46178834b937290aa3953785a79398a25745625120521016430, color 0x4127a076a7439ba8398b8969b637b8966a84b56210321021430, exclude, color 0x43869097958375a4a248b87a39154789724b956210132021430, color 0x73248a4537047b3a8ab69826b178ab642865b56110632021430, color 0x85a7b0184598a4a7b9976419ab345678b795a65120212032810, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41980a997526846573a57832797546a92475956310321021430, exclude, exclude, color 0x938470921a35a086482a5176a539a9482754606120431751230, color 0x2734a8b6b103684998b78677953297b44275b56110326021430, color 0x2967ab87b10a234983a693787617968b469ba5631082a021430, color 0x24136aba89092483b98379a8767946a8468ba56310162021430, color 0x24150baa3774956b2497a8a7367564b94ab2556310132021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413876a4b5a082b533a5897a274a6387b7b839655610465021340, (packedPaletteRows 11 0x260806808340208a04c14098812c20b6013aa0254804a02)) [(0x236179488a504ba37735b5a8486ba7356a8735266510142021340, (packedPaletteRows 17 0x5c002c104d4026600320208a04c4826221310498814421258812c2096014aa0254812a02)), (0x8b5967381730374a82a84592465a1596332a56916b10472021340, (packedPaletteRows 17 0x13a008c015d402e8805420ba045d012e804328008a03c411e205508456101300995008a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x352179834a5064ba9576752865a763ab32476642101a4021350, color 0x0a627495b38834a99a8b8063155b8a044596a65121236012430, color 0x3581704586bb793445b67859266b78a23678464210124021350, color 0x42387741b6996a0831989535689274a8756425a120163032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3248035493276575a897a69886a793a78943656110124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31b84b2675207495145a78983a62748b662978355610635032410, (packedPaletteRows 15 0x4e0206811730008a05c44262117102a8285404a98810c08960122a0254808a02)) [(0x3788904b95717649b45b25a23682984a664b25385610135032410, (packedPaletteRows 18 0x2b010f5007a103d020a808f40289400c901a4041140a884142106090d01226045300a95012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x5799804a8b517825a5369a26b4a94b4ab736264210143023510, color 0x03a7927497b483b541860a8b57540867258a765131252012430, color 0x8931434a7a8276b545b0967298874629b754856015123023410, exclude, exclude, exclude, color 0x57a4225846b3709884ab39a6ab9584381574b69110231035720, exclude, color 0x27541a6b78649a038b9b2a965735b6382795656130152021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a8409675a9748459a5a83763789a6674952b56110625023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8527031798a9b59a7665741a98168a3b38ba7695640145021340, (packedPaletteRows 15 0x16802f10178083c01450812810524029013c212a0a1302426101302098046a80)) [(0x12887049653b918a9714a7925863679a5743a5295630124024310, (packedPaletteRows 19 0x5608070117440aa1015011a501724089015c302e0a17048b8225c108e0490c20a6044300955014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x859312a428076b73a6a592639a967a34a495365140125031420, color 0x72561349630894a349576496a797363a7865484120125051320, color 0x2834573389716497465494650986356951287a6101282052340, color 0x481933729a0b83a75b4b528a74a85638a457b56120721041320, color 0x4325143974278ba6a858ba510b76a4785ab4265103172023410, exclude, exclude, exclude, color 0x102ba283b90a7938576a5628985b7a36781548a630121591320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2346b8957a40b2a439367a38897161ba6944a67956101b2021430, (packedPaletteRows 12 0x7c4016080e810f28008a05c422e204f08486802b1015840ac08)) [(0xb3274759a980a8634659b26793a1514879a87a255610132021430, (packedPaletteRows 15 0x5f00132017880bc205e021a8409300a940045012240910268124404a18804c20)), (0x23460867a78b39a45791a8969a8311a59784728a5610232012430, (packedPaletteRows 13 0x17840ba2034a02e4801140b8605c142e0917044b8215b4011840ac08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7864679242345175728420165983891395a689015132036740, exclude, color 0x475a74818680936a392a5236176897249154656021375021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x134807954b3b748a3862b9692857a356298b61375620141021340, (packedPaletteRows 13 0x158206a044c8082281512078425c122e088f02428092b0811810ac02)) [(0x13b80a47453b687a376259675b47836a598251375620141021340, (packedPaletteRows 16 0x4c404e00aa841340289404c80822813102b8605c142e089704246804b08258116c02)), (0x247813857430ab86539a67b95729ba53738274955610124024310, (packedPaletteRows 10 0x2f010d4209a020450062403108984234092a0252c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3479458b5a0ba97839ab729874a78b819b35256120145021340, exclude, color 0x18294764810197a59167935a64a983376a85956230a82032410, exclude, exclude, exclude, exclude, color 0x734386a5209715674658951aa25963529643796010124724310, exclude, exclude, exclude, exclude, color 0x2aa08455b728973b49b8157a7b3a583489a7565130214014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17560487b43a829a92596b289a783965b37491655620131031420, (packedPaletteRows 13 0x158207a103d0112480114048604421120891024b6805310158116c02)) [(0x1327b481408a6958973a679a653297a456549a285630128021430, (packedPaletteRows 16 0xbc800e02070057500b9803c80822817120b8885c422e2097102b6203b0809810ac02)), (0x1a88075ab62394a3498297756389465ba49721565630151021430, (packedPaletteRows 13 0x15c00aa0455009a480920208a03430261096d0026205b082d8110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a710195843978679623a5b85726891b581b95a756402ba031420, (packedPaletteRows 14 0x2b80178084a2055080228171086882243012088904278121c048d8816c02)) [(0x247b6a81a05948b3489a1719b7391b42a78214ab5630328021430, (packedPaletteRows 13 0x58086a803c8082280d120688834421a208d10298422b101d8416c08)), (0x43780919623458bb5a7657a18699148a6785ba695620237031420, (packedPaletteRows 15 0x26201304158084c015d080e81074043a010ca002281712028244c09298416c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59023685436170a45a479b7328ab664279384ab67910281312450, (packedPaletteRows 10 0x17040b8089a04350102600710838810c1422084d024)) [(0x2b940587436a6734567ab5981856b89a715752943910212012760, (packedPaletteRows 12 0xac2035082e8093280a92004502a1809084a82854122a0851024)), (0x23077584436164305a879b6a84a3959a783982736910212512740, (packedPaletteRows 8 0xac104c80ae221705018240c11160493012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x67a856753602938487b93a7193b64713423a594210215015860, exclude, exclude, color 0x68573a639a21680b4579548957a785969b7a3b5120123023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3582760164274a948aa1665298845736463577a010521381420, color 0x175394b837508984a7564a275b2347abb31279a080121421350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147429a3b350b9a64653ba533878b421a9a1b7525620616012430, (packedPaletteRows 12 0x7d00250822808940229803ca026404114088424411220493012)) [(0x4817b34995a02935639767a8687a6174828547a15610325021430, (packedPaletteRows 16 0xbc802620130417500aa021500ae600328008a05c482e2217108b8825c40a61095024)), (0x247b1793a560374a868a5b893b68b61249a814b7561032a021430, (packedPaletteRows 6 0xb004d42079404c80822803110))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37940697892b235a6a22b1572494a37851a6b5796510461014320, (packedPaletteRows 11 0x1e800f10178403c015d1016811128008a05c302e0917044)) [(0x16b842b734a0752387996a29a5ba4859b8573a1b5630251014320, (packedPaletteRows 14 0x2f400d4406a0435011a8049300b940045012220910848811c211e0491012)), (0x2568ba011b507ba844576184a73384756a5372689610232432510, (packedPaletteRows 9 0x17300694004902e2417110b8845c412e2055012))] [reject 0, exclude, color 0x07543a82a877560445962261788495a796a4565121383013420, exclude, exclude, color 0x632a037678b4b8a6a95b2a83864a2b47812569b110237017430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x346017465728a53956a9b943a7758a69a854289120132021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2743589b0ab9273ba91982a659843a1ba875465410521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x173b039aa65278b49675646a2599a473bb2391678750121021350, (packedPaletteRows 11 0x260812840f408ba011ca0022817102a8604c210a0897012)) [(0x48370279a5b6a4779b3951b1a6819b8542841a975630282012430, (packedPaletteRows 15 0x26801310178088a800d010e500d24008a034302a108d050b82434111a0843024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37859b4a430b6598434786b5843895129753b56210261012340, color 0x650324635a4739a97bb564657306852ba59179a101242172340, color 0x8137a527b509b2a278124a95543a7991b47a5654309b1014320, color 0x2473a79976045a45ab63b9678a3426562a4b765110325023410, exclude, color 0x3650834467a6232749759598a78765412578494110232015630, exclude, exclude, color 0x1987b89a0482a27476a6529746a79b348916b56230131031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7323baa690b562392a518a54698486b938a9b3466510241041320, (packedPaletteRows 14 0x1f400f8807c203e081f010f8024a024480822817120b8885c422a1083012)) [(0x173704958248693b2a687a6925ba48657485a1765630151021430, (packedPaletteRows 13 0x17820ba10350226500524008a05c482a2093084282814110a0857024)), (0x128407475350b9a7b585646a85797438aa6b3127b830121a21350, (packedPaletteRows 10 0xa8105404098044a022405510298423412260495012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x295706483748a6348ab3967548956b78b329665110212032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    shareMany (0x2385903647b6a64879ab8951815a3795b479125a6510232012430, (packedPaletteRows 12 0xbc402600aa8817300794054902e4041140b8885c422e20550c0)) [(0x3697a471b8b92483012b998aa84367645b128a975610362027130, (packedPaletteRows 9 0x154086a0124c01e5001140488824408a0a17042))] [exclude, color 0x3425661a878975206465a48a97794a958734289120313023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1853474560942a3768a6776a58597662781599a320141021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x08a36582aa4235476476390a7219827480a947656511385012430,
    color 0x176390a35a344a895972448758476968a825a1396520161021340,
    color 0xa81470258935836a426a9679564593a74397a6247410212015380,
    color 0x2315604a987a327899a765789254573a8a9483676510621014320,
    shareMany (0x4723b09b67aa8643b93482156a1799a7681a94265610372021430, (packedPaletteRows 5 0x17a00ba803d00a24041140)) [(0x8039142835b7ab40959a1a933b45876542798a14b410272572130, (packedPaletteRows 12 0x6e0036801b080d8206c0436009a880d4206a0435009a480d202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x3a72801954625985a676a48916778456995273a84610313023510,
    color 0x8312496a47803764a7245a8256a3995768aa89566510931021430,
    color 0x83293785a94059648647a5672659aa63871683244a10127021350,
    color 0x329a70689618234974a855a04560a785378193a26511462021340,
    color 0x291a63873a504a256473295849776a985897463a6510281041320,
    color 0x34172a7998a07845645a69293818a243656984a76510235032410,
    color 0xa4331587895492a78a9267975461237856278135560014a021340,
    color 0x28353746647a09483761a09598a51470568a62785911232012730,
    color 0x2793086aa4878393a19145914768356a765a92175640262012340,
    shareMany (0x7218a9735835904ba4895a32a4b481627569ab716b10325021730, (packedPaletteRows 2 0x2e8405402)) [(0x2b96a127734150648799ba83659734a866ba48725a10432032710, (packedPaletteRows 4 0xba205d08228117404))] [exclude, exclude, exclude, exclude, exclude, color 0x98a046534687b2760728732976940834915a665121535031420, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x1749a647a029845a835296652878a793293851a75630141021340,
    color 0x5960875334708612526349a34a769a8064928976731125241a850,
    share 0x283906348b6a4b89593ab7535a681a968419527b6510212012430 (packedPaletteRows 1 0x17880),
    share 0x934102a6b68a87b34874b7454793b8a612a8391b65102a2012340 (packedPaletteRows 3 0x4e80271013820),
    share 0x8354a2684919147085471a6b9733897b627b9564b610232032810 (packedPaletteRows 2 0x2b2011802),
    color 0x1889039a74660753a686544756953498792451a7a520121721360,
    color 0x1276504a8038a97a9545649467529836768a31278730121421350,
    color 0x38542a0976302178585744636347aa65493563479710218a16520,
    color 0x39682a0354785706973589416544173a9a28193706102a2412350,
    share 0x27b675015ba9a30b6546a842a91382476a3976450910135432710 (packedPaletteRows 0 0x0),
    color 0x8568027494342a62639567a718949371819675847a30215015320,
    share 0x254b37165a36804689a987b285957962b86a9b517910321021630 (packedPaletteRows 0 0x0),
    color 0x8475a117a3928644a532709315a674859a2649755601362021430,
    share 0x31085b637a9457b75948319786347956814692875620261012430 (packedPaletteRows 0 0x0),
    share 0x67039a45332758a98b7564b42597846ba29341678ba0121021350 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2068] treecertify1168_2068 (by decide +kernel)

private def treecertify1168_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3077546808945983ab5a24b79831214570aa2b786012636124530, (packedPaletteRows 12 0x3c405d082a805520248842440961803084180a3b02155016910)) [(0x9a51743b02bab496589a06827419a385901563276012346213540, (packedPaletteRows 15 0x570027020f408aa025500ae480b20278845c141e091704475803aa0212206908)), (0x804579670459b532876329a63b189185704a9b486012316214530, (packedPaletteRows 17 0x11a003c045d102a804928059015c50262413104b8605c142e0885012460452a0292216908))] [exclude, exclude, exclude, exclude, exclude, color 0x36751027a426798b9062898a6b518607a9b35b0412343853140, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x725a640918b73742513a9a6064b06548753b2798b812153036210, (packedPaletteRows 13 0x99009c0844a02a481520248902444122047050980a4b4019500ca02)) [(0xa259610786873942543a8b907840654875942673b712153036210, (packedPaletteRows 11 0x57002b4015880ac08560086601328018904404918056910)), (0x074ab5138b699514349a85701ab28057638259a46a23124028310, (packedPaletteRows 16 0x7e003d081e810f402a9401c8096240b108b8605c21260a1304465403a809d2212902))] [exclude, exclude, exclude, exclude, color 0x038a1679592873b78270584569b80442579b856415162024310, exclude, exclude, reject 0, reject 0, color 0xb20094378675570458b74a6a19946280694588a121323613570, exclude, exclude, exclude, exclude, exclude, color 0x4267831b15687a92b4a9024a96546737824ba69012313073b10, exclude, exclude, exclude, color 0x2644089176807217a05685a78205479a83254a9313126546310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x964a137867b8829a6b9124187b50a59b74a529765602154024310, (packedPaletteRows 19 0x1e402701075006a1035021a808730079401c500e240110438810c1222089104236013ac00d5006a02)) [(0x257753894b366382a84610461b9065478a98b7169b41232015730, (packedPaletteRows 17 0x58025a042d009e501520238845440ae181708408225404a9a014c08a5802aa0154050908)), (0xb6439a25773a9728628b148719a09385645386175601254014320, (packedPaletteRows 21 0x17c00bd0056402f1011808bc0155401a840d408392054482a2201104a8814c301e1093042a6014aa0214044908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0153792b446835657a6804b641a76850a24a8573a913212032510, (packedPaletteRows 18 0x2f01135008a204cc026281312098884c421e2093102484244121e028d012b68053009d6016a02)) [(0x08692651745a9845a91703345a72786057a36258b813241032640, (packedPaletteRows 19 0x4e802284114089940549026404d140689054142a0883012b68023022d8056b00a5015a442d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x07657239189580a846a87b52649a7460846a549121323053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8352209a3648769a8075aa4672741508a839665116243043120, color 0x2a788750453764a8bb590193a51698539428190014232132470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328749a66951049374675602a7358058467b7258851213102a430, (packedPaletteRows 16 0x3c40560226a005408ba015c8092241311098844c412e0857012b6205b02295016a40)) [(0x49a58b63a9b1039483b523056b28705746878a29861216102a430, (packedPaletteRows 16 0x4e00268026a0134209a044d011e804b28059015c502e2217104a8423c04a9810ea80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0245396837487206b94a9537683957908b75265412161021430, color 0x23840503b5769ab46b989a24569a480ba483607113152628350, color 0x478ba346a370389b968906b2a7057468892471721213102a430, exclude, color 0x605a04864583257695970937263106782489687112234934150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x034786493a8976a7b190a76ba34a9706b284765212831021430, exclude, color 0x94a4668b85924373a2350b629a058467a89b65b312181021430, exclude, exclude, exclude, exclude, color 0x584776ab630849a7523058a2b70584676b5289b312161021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6177a308856a8246194a24504970674585382497b012313523610, (packedPaletteRows 14 0x1b005544079404c482a1815050a82454112a0856c40b6014aa02d4814a02)) [(0x254863b44871039a2b97076597b620948a5639747913125056310, (packedPaletteRows 10 0xb004b420aa0144c006481120268425404995016a02)), (0x9b608305659208641456a79b827518b9013927547a12313423560, (packedPaletteRows 11 0x5f002ea017420ba045d00aa2205050a80a5404a15010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5493657a8967820126470839a40167a9478958a123215035620, color 0x5846734289712304a78067546997a839516849a123125056320, exclude, exclude, color 0x264179a48b0b82ba4057698a720948a67389489313126067310, exclude, exclude, exclude, exclude, exclude, color 0x3957ab068b250897456705682479ba967231b0b112313623950, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8175bba329a932847659a03498b06745875892ab4a12371051230, (packedPaletteRows 13 0x11880ba800d008a500d12008824c14260895014460432a019480ca02)) [(0x1a49b324798231a8b876b7578a6067458485719a6a02351054230, (packedPaletteRows 18 0x7100b808aa1055010e600524038901c420a180104428215c05120248c08560132a00d480ca02)), (0x35bb88369a7741a236ab16a684b0674582541a974201232018530, (packedPaletteRows 17 0x138807c201e0216a00f4405a104ca02e405110298423c1202088ec08b6013aa011480aa02))] [exclude, exclude, exclude, exclude, exclude, color 0x48372a9b58640793b19a864307645876ba8245a132261018730, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x627531998a98473581674a63067458819652a4aa02371021530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2658a799a3038716b53895643987a5793a25147101262052360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a8798b7ba5246a650567b89a124359862591341601126028370, (packedPaletteRows 16 0x3e002620130107420ba0444a016481120298904c44160901014960453008d5012a02)) [(0x8a4173967ab6b859384072b56a90759a6295a4785612154024310, (packedPaletteRows 15 0x4700231011808aa1015008e6005202b88404410e204d0c0082234108d5006a02)), (0x875a114534923b5b9769a7972b60b97a542a739b5603124024310, (packedPaletteRows 15 0x47002340118808c08460223004728018903444062105044080a240495810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x23b1864a8ab293a5947956ba49067b79a436256013162024310, color 0x4079832194657856483697298149371586742a6201105352403, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b86745a3942378054a89564a741b1397608239b5612175021340, (packedPaletteRows 12 0xbe0056022ea017420ba021ca00a480f10228281412220250c08)) [(0x298460b3759a73694b540458897a2128607367595613125021340, (packedPaletteRows 15 0x56102a88134209a023ca02a480d120688834420620950c0a82854112a0856d00)), (0x745890a334a023459a78b84619867691780267a55613192021340, (packedPaletteRows 14 0x1f02094204a041500a25017110988134212e0a170142809534009880ac08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x249982683ba65473550316519317a986a849236014a82012450, exclude, exclude, color 0x028357939437a6b688570674b2190b863765b56412195021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b93083a7aba61815650796179228597a92a74388753124024310, (packedPaletteRows 17 0x9c004c4026041b0117500ba205d082e8105404ba011ca026404114008825412160244c02)) [(0x0726983ab4739581ab490787b12267908a5894b25613154024310, (packedPaletteRows 15 0x5e202b004f4207a0134c01a500d20298904c420e181708438215404ad810ac02))] [exclude, exclude, color 0x0a37985a2736b5148091725869a705923865756413124024310, reject 0, reject 0, exclude, color 0x7a231438b8ab5664b05785a86770568957a344621312402a310, exclude, color 0x8179639a267a414575274286560478a9451373a021363059120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025b3649482941596aa90714a8658760378315a26731182023540, (packedPaletteRows 13 0x158102a103d00ae601724079011c42221815014b6805b10298116c02)) [(0x596a842647031a527bb90263a780b569338571b41721184034520, (packedPaletteRows 15 0x5e0422a0134209a044d008e405110478603c141a090f0444680331029810cc02)), (0x15976ba44803925b2926073567a075648974a163a823151031420, (packedPaletteRows 14 0x2288174205a0134c02248111406890443022091104298095340258108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5b2189124039a179b08373ba78805697584b2a4231454052130, exclude, color 0x047b5987938a4b6ab2805891a2ab79014527956112375021430, exclude, exclude, color 0x2856847910783ab357934b96796458a96b24146031242012530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9332480467a91519a5890ab7687623862a53470025174534210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x432795a58106379b780862694a88907a5278635a5613192024310, (packedPaletteRows 11 0x2620130209802ba1054a02e241310218245b102d8116c02)) [(0x0259a434812379686778504978ab90786678a3595613125024310, (packedPaletteRows 17 0x155002a0415010a8047280690154482a221510468815c21060917044b80a5b102d8116c02)), (0x046593a49682a731567580b795127085932874968913124024310, (packedPaletteRows 15 0x56202f0117408594034900e4053120b88434302a108d04868225b10198114c02))] [exclude, exclude, exclude, reject 0, reject 0, color 0x834426a57275047a490386758a08ab653985756191263013420, exclude, exclude, color 0x65248498b01a9778b40356780754681798645b9231362025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x289a73a4341972a05864631760452718679a494501138568230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7694437a1525b230735ba014b6429085467259ab8912361061530, (packedPaletteRows 9 0xfa00ac083e022e811328048902440aa0285012)) [(0x6243904a1a9ab9238b585410356b40864578b2697912361051230, (packedPaletteRows 12 0x6c4055102e840920298904c42262095050a82454112a084b012)), (0x68a50769436107325b5a584a2ab583a8740723969412271016350, (packedPaletteRows 7 0x360222840740449405480ae2403050))] [reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8a5974385b03ba29b5920173a2b87056975484b1124340a1530, color 0x642902864585349a130a787359a796085876975113241032640, exclude, exclude, exclude, color 0x432535a8b6186b43a98a9698b2576408b92a596012231015430, exclude, exclude, exclude, color 0x5b43678437840515aa0517a6b30846976527887212231016430, exclude, color 0x57868835605794137a70194632045738392b429412261018560, exclude, exclude, exclude, exclude, color 0x58a49925a0413746507857851637048a16792692311320a2450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843294707b92905635b86a57b2a09b5181567384a713214814320, (packedPaletteRows 10 0x23100d8105a104c4826221310898813c212e0901014)) [(0x8ba6504727513ab2676a34804b708645769381459521123038620, (packedPaletteRows 12 0xad00462016a00f420ba025d00aa5003240a9012c48162103048)), (0x2374684347bb0a15887a0674ab616057859b82319513252012340, (packedPaletteRows 9 0x178408a102d009a600f20268903440ae0a17044))] [reject 0, reject 0, color 0x7549147232a6853984a9a81257a295478a76565030636102431, exclude, exclude, exclude, exclude, color 0x5080a3814586759577960649270648371692a46121323a23150, exclude, color 0x0878941369415a3267a5760a76947815a389494223125058360, exclude, exclude, exclude, color 0x8610274546617394b379aa6b48375023ab54179051252312460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a42048657a91283936709680754681385a4949521123037520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b118353499806a56497b6789186b57025974385623124024310, (packedPaletteRows 7 0x5e801e8407280b9010c48221093044)) [(0x0b15416aa4b963864787505678128057638a7b54792312402a310, (packedPaletteRows 14 0x2b10174205a045d010e80532403901245026181508498284c12260893042)), (0x934613496b772b986a2405a5973075468512a647b702131521630, (packedPaletteRows 7 0x4e042b01138028a105502222415048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6213855ba38197645ba740b463a076458958b2417a01362412530, (packedPaletteRows 11 0x3600ae8113402898044482a221110898815c122a0293012)) [(0x68231a7a5b1243694b34904b978076458576b4a2a852161027530, (packedPaletteRows 11 0x36022e88114208a013ca006240110418815c302e0a17044)), (0x85b609a58693a4b46520679381574890534957181721132032460, (packedPaletteRows 10 0x2f40158808c203d012e601720268603c211a0905012))] [reject 0, reject 0, color 0x3a46076250982797a7b962916b56b4a07b93aba141323013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa7678549b857b6a057642b5a25460818a362486303121421370, exclude, color 0xb66372a502a87481406821b70764585398417a8451323013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x238944723a9504a6389a0395761596504785a6825a11672012430,
    color 0x176a940383472a31689565979a56827582786a545803124024310,
    color 0x9023628976395803a53680a6465a7084947a81927a11542142350,
    shareMany (0x6423927b4a3553a18b85b37a6845704688456a791801172062530, (packedPaletteRows 11 0x4e8026a0094209a044d0122405312098844c410a2053084)) [(0x3b64915a79857832b24b247a93457046864289158b01362069130, (packedPaletteRows 9 0x158081a805d02168097402198054a02a4053084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x06175a284468943059a5587a3756179604a981262613212037950,
    color 0x5036a97a845650286470594896a370648a2891342911232437150,
    color 0x0a14767379153294889528a03a697980561245a76514362021430,
    color 0x784921376533076a4a692a8949a652786189a5275603141021340,
    color 0x9356804354a7285a9a680754a7682760921a79364613124021350,
    shareMany (0x32918437ab54286197495a876a3576408965a872ba01132025930, (packedPaletteRows 6 0xf100d8022a103502124803202)) [(0x325ba9b487614375ba47624b63857640862851a77801132026530, (packedPaletteRows 9 0x78809a2015082681134049a0144a0064813202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x032895a7a46619305647982a4677849a098743265613125024310,
    color 0x625878a53a94036a3972099384707645859417264011142628530,
    color 0xa287307682409a5135646527769a4438a69359849411132052870,
    color 0x0128835a271941a476a420659785604789a864577631352092130,
    color 0x874230257095a682a96a71951a2a9467013678455641383013420,
    color 0x794983857a1520362520794a7960a49863268a7556131a5024310,
    color 0x26700a35356835164a79974048a795087a64827a6911232412530,
    color 0x14a840738596294a375807959a867560839a51825623161021340,
    color 0x97852347684046a82789a0512a94a07563a516785611323013420,
    color 0x410a52a7a39269807887459876a169830794631a6035214514320,
    color 0x834934a896a012328615077a49807546862157a9a751232019630,
    color 0x2369489877a9135a57405235a9657640887251461601132428730,
    color 0x5843306897a86291573a04732594a67540846972a912151024630,
    color 0x856a0729967a3421843a304698576540828a46975412153037210,
    color 0x2875615aa4343780939842874959678a519a23675602161021340,
    color 0x7281984364a351815a4907a765928796535976285603124024310,
    color 0x7667905458213a4247486039a15098675a4382695a13212039710,
    color 0x2493548767032a46a7a80945896093a87397a8525612151021340,
    color 0x75804a34902379a681975829a6142756aa8943565613128024310,
    color 0x599a3475830862a295170443179076458a4578168261232017530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2084] treecertify1168_2084 (by decide +kernel)

private def treecertify1168_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06826932539a3b8715765a79479b5750648ba8428b211310a2630, (packedPaletteRows 15 0x4e400302098084a043500aa480312098824c4092091504458094308218106908)) [(0x6938b5742ba05437157620a63a29b7608454a6b8a921131082430, (packedPaletteRows 18 0x23400d8089a204d0826809340259800c4816210b102780a140491a010c2086043ac01d220e908)), (0x92ba73a4849034761576502983ab5750846b82946421131052730, (packedPaletteRows 14 0x2780138208c0415022a5015240a9010c48160256c20660442c0192414910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x39b56293b875a06657108b78a3067845a296b18721131052630, color 0x538741259546a6798a068492378705a996a74b6231121043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0138725a6933859aa5477806ba6379a70654968a5641212012430, (packedPaletteRows 14 0x2f01034081a0244a012405710828811c142e0913024980a3c048d8412a80)) [(0x21b8436a6890468aa79490b5b35297a4b564825a5691231012430, (packedPaletteRows 12 0xac101d4006840f40408a03c2102088f01498093b080d810aa80)), (0x01b7325a67b39875a5739a06b936a8a906b469b75641212012430, (packedPaletteRows 16 0x1a040d0112804d28049014c440a20470c088421c142e0911024880a4308218106a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085626ba9349805473876971821487697349556231215013420, exclude, exclude, color 0x123748964563939a10567b85717935689735456802124024310, exclude, color 0x019a568738904974a7286a5697872a604286956241a31012430, exclude, exclude, exclude, exclude, color 0x0319325654803a879827b97b85718950287b556441932012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab266745739680a384a8354b8714986370457367a21215015920, (packedPaletteRows 14 0x171007420aa040d012a804524098a0344826181704888095b08258092a80)) [(0x025589b463974a52b4a18709398468a509ba3b641921121086520, (packedPaletteRows 15 0x5e081e880d28079202c809e2813102786024210e090f04488092b08198086a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x0169764554ba803835283a3b357864904869b29712212076510, exclude, exclude, exclude, color 0x0952663638a370934a8879547881a670785a619521219072a30, color 0x07557a324682a57438180b64164053a7a347b39621128086520, exclude, exclude, exclude, exclude, exclude, color 0x0258474669732a361870b93836795084483b519521121085620, exclude, exclude, exclude, exclude, exclude, color 0x08678435243b98431a650b5635608a9b5b9a419921121065820, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3188424a67b07534ab689bba37672ab58464b7585601231012430, (packedPaletteRows 15 0x1e20068405300694014420a205305008223c091e029301256102b02258092a80)) [(0x0748b3946822ba54ba2890a71b919a0b845489ab5621313013420, (packedPaletteRows 13 0xf5007a203d081e808f40269401c409a180d08428242b0815810aa80)), (0x26475394ab3076a997b58bba16519a8746545b2a5601212012430, (packedPaletteRows 14 0xea00d402798054a01e404714038901c42220a0104488091b080d8106a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2147a253b868475953480a7593894b754a68b56031712012430, exclude, exclude, exclude, exclude, color 0x01a2276697b989b4880a86b27480ba693984b56431213013420, exclude, exclude, exclude, exclude, color 0x247965393a0a847a597837a51a7849654852a56301212012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53987945a39254064668371b7890617485978ab4b421213013520, (packedPaletteRows 15 0x2e20030087402894014901a2213102a86054210a09010146809530229808ea80)) [(0x0b324789378a97044559386571b9814b570845a71621213053420, (packedPaletteRows 17 0x17c00ba8055102e840d408ba0114901a21150c0984254141a091504498125302298094a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36795307a82865945068ba81b7b05a6959ba380121213463520, exclude, exclude, color 0x132455928aa3589a9b7b7429708a9b5497b1556034121041320, color 0x1328a9385a9460b6b4078b965a075b329aa1956243151021340, exclude, exclude, color 0xa34655379820661093728a7440691a857958a85121243043120, exclude, color 0xb3a85b085b285464636a064a89064758756340a121213413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21393a98606578b7a4805aa576b7850a46b48a295641231012430, (packedPaletteRows 13 0x178202c04160106840940299201c502e240710878423c0525a006c08)) [(0x097675345a83978461b80623a8b36b24075457a31921191062780, (packedPaletteRows 16 0xbc081502268089402a9203480ae220b0c0384254142a088702448092308298116c04)), (0x037b8520a506477461687323498468a39509b4321921191a62570, (packedPaletteRows 13 0xb4403a104d00a2600b24088904440961809084480a340495a00ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x725ba31986804549860478760642a578384b94a112323053b10, exclude, exclude, exclude, exclude, color 0x21987b9638a49a8737a2093a8bb4a796427a956041312012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31292969504638b7a88507a875b708b4a59457625641312012430, (packedPaletteRows 12 0x3c101e022e84034081a024c9026405510878823421220254c20)) [(0x32986bb2a045879ba77092a712b18704a5b487355641313013420, (packedPaletteRows 14 0x2b010d5002a1044a01a280d120688834421a208d10298125308158112c04)), (0x01a92369b3b764b78a82b0a39787b60294a426895641731012430, (packedPaletteRows 10 0x2302034204a0114420e1815048880a2b0815810ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x78aa632390495149a065749271042758b638498312126746310, exclude, color 0x4237648598a7497a893a81961065a948398a656021713013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x328269b6a0519b570a9a57b20a5946716a53856441323013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba3483737289b54957a290362897129087724b85641515012430, (packedPaletteRows 10 0x2b40174206a0454a02248152024890344222180d048)) [(0x069238574787a495a5968903231a612a087b8a455641215012430, (packedPaletteRows 12 0xac101d401e880d40239804ca0264047120b88144141e0917012)), (0x013228b98344975665377903b7638a67098976455641215012430, (packedPaletteRows 11 0x5e02068111280288414410a2055084b82454112a0495014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0132857b744ab35a57990839a77029ba92a4556241315012430, exclude, color 0x03b3869a24b6365932950871b510b98a9582b56441812012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08176598a367a549347b9830b18265073145647b4921129026580, (packedPaletteRows 10 0x2b1007420a94034441a211508478283c120a0893012)) [(0x0538957263b8376a2468b702a3b16ab20737b6a54921815015680, (packedPaletteRows 12 0xbc084d4006809330039014c5026241311098844c41262051048)), (0x086725a8945b5403a349483214856312a8b7b26939216190b6540, (packedPaletteRows 11 0x56080302018047a015c900a240f10298605c1216048f012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07b23a66a2807948b8792a8b18b749a037a4b56421313013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x806b3948b722907845a02b94ba6158094677a4b65a21313713820, (packedPaletteRows 10 0x1b40079001a0234c01a5007102b84254140a0915014)) [(0x34706a02a8409546b926788715215ab974097a355b21313613420, (packedPaletteRows 10 0x22810940279404c809a240d10868823440aa1813012))] [reject 0, reject 0, reject 0, color 0x3a788072945549a4529a71586271486554a386a021313013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x568404947a052697a6713758ba1854909ab75a9221316013420, exclude, color 0x87b793aa38a6b5105674298530b754a8683b496241121048320, exclude, color 0x518630494a7254a267879856a75984603498580021313613420, exclude, exclude, exclude, exclude, exclude, color 0x2b9132838640b9a065757869405793688b59475641121048320, color 0xb284b7340ba9846a0829612417809654649a389321613013720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08742a6733b804a5349375b87391a4597804598b5691212012430, (packedPaletteRows 9 0x17808aa100d011a500f202b88414409a180d084)) [(0x26843a9860574aba957306a916310a749654752a56b1212012430, (packedPaletteRows 8 0x7c0825008e6013280892044808e2417024)), (0x378b29694067a8b893906ba21b31720b9484b2875641316012430, (packedPaletteRows 6 0xf40158087a103d020a2213012))] [reject 0, reject 0, reject 0, color 0x4865392979458175b9067a86723786457b34856021321013420, color 0x30a0755977804618945168ba972b8540b54388a142323923710, color 0x286542a79a498746b98189629017468a348a656031213013420, exclude, exclude, exclude, color 0x281a36583a974971a7950a369885a6414976a56041362012430, exclude, exclude, exclude, color 0x498a3285b4637656598b94627638b590156745b023121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68403a89592753850a6298573a7650481567497423121041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x483753042689967397181a58a9765269547258a95601231012430,
    color 0x05776359213568048246a847a1894a16570689a34921213073520,
    color 0x21375a0489739276648589396254a7358968a96556012a1013420,
    color 0x015743869756734aa9358a20938a52a098524a765641916012430,
    color 0x0477692a59358065818437a396458347690364791a21121083520,
    color 0x9657a074a48035a94293376813a57861954a04655821212016430,
    color 0x013a78927a336954847a95686983a2a97602487a5641215012430,
    color 0x0642582a9a88a495a95472507121390478a483695631316013420,
    color 0x072894a3654346989a8770a316718907a46467895621312012430,
    color 0x042857839a2a549641180269a577394805a376a55621371013420,
    color 0x092685432a97a5a419172979862435a7680364785681351013420,
    color 0x380518396a8a906556274208794a3046592875469721131a24530,
    color 0x074a2398685802a924825995176176a45803a9675641313013420,
    color 0x0125249686a8059a8783a7a75827935a46047a355631621013420,
    color 0x0758393a994a8584171760a935742a07658684a95621231012430,
    color 0x8a546093978037547341a67832589496a52806451521121026430,
    color 0x0264a8638753874a73492a0595a7695408745a285611312012430,
    color 0x05a8238689447903941a1796a587264a580642755631231012430,
    color 0x02342857a78896429a7a309586763704a5843a955611621013420,
    color 0x028a23a4689592a56779509716814905a863578a5641313013420,
    color 0x0a749a8753864a98536205a3759154890a7469785621312012430,
    color 0x289764a8a2343506751313793a7286547a28429a5601561012430,
    color 0x8446a5317930687a6a7850942692890634a357469312125025810,
    color 0x137aa4296543460897685729735425679a88a5765601931012430,
    color 0x7495401367108a692a295183a75a85947603948a5612372023410,
    color 0x4978106246798386a303929527a543a609835647a721151054620,
    color 0x769a963582473948355286631a8198245738537aa401010210962,
    color 0x730a853566a378a849873092165105294762674a564121a012430,
    color 0x730a9527a62849a27885209813510875a433546a5641616013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2114] treecertify1168_2114 (by decide +kernel)

private def treecertify1168_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0198335ba842870965b49b75b2683729b80475b85614321021430, (packedPaletteRows 11 0x5620128055280389054301e108504268124c04a58412c08)) [(0x01287354ba6285b763487860a5b7396087547a6b5614321021430, (packedPaletteRows 16 0xbc405502268087300b9404480aa2113104984214120a0853024980a4b08098112a80)), (0x2197304aa793a5b66b538a69b5297965ba04b6275614321021430, (packedPaletteRows 13 0x118107980248082281111088281c1226049101488094308218110a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x019a3b6a846896b7472909387a8206914a97b5621438b021430, exclude, exclude, exclude, exclude, exclude, color 0x04637a59783594a591a60a983b87064949a8256212371021430, color 0x4a67a7889316a95130397726451256782549a56310429024130, color 0xa7237184065893925809272b6395068768b7556414361021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789b30574b832695927625b8564a4378918394766410142021350, (packedPaletteRows 17 0xf8108a8045022a8097240190104442a20870c0a84254092a0285012a61053008d5014a02)) [(0x5748313498729a0347a60675a876094383a59864b021125658320, (packedPaletteRows 14 0x27100b8202a203d011e804330018900c408a180d084b6105b00ad5012a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x835abb63926217b1789065895423672a75834796101280a5310, color 0x5861395a3a734b9a973744277904ba28497a564012125025310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a81a093b593663ba057895b524976893b5a4b6210128485310, exclude, exclude, color 0x652043950b6549b6aa40289a1076482a4189bb9313152a21350, exclude, exclude, exclude, exclude, color 0x83a73616987498345460557a2591689a82467b1120234072930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74528b81346169759273a28196a02576869a34875603154024310, (packedPaletteRows 18 0x1f400f808ba805cc00a405714098905c422e2097102981254051a0256c2056042b00a15016a02)) [(0x97234169ab540728613756275890456878596314b603121845320, (packedPaletteRows 14 0x2710138208c013d008e50150c0a8422412220254c20a6045300ad5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x147620397381326a9682587935647998a457156840251014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a6739174885952374789261058692987346565203164024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36285b0794a2795b45094a7b9241497685a8431ba710323183520, (packedPaletteRows 16 0x6e0046801aa00d4406a043500ae6011240b8821430061083014b604430095500ca02)) [(0x572a8b363471b54845069797682247568839456b6b10123023510, (packedPaletteRows 15 0x568027010f4207a0154c02a5003240a90104442e211710418245302098052a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x372a4038857864a457998167297463694352856110625023410, exclude, exclude, color 0x0387958a6292504675a76859472468907a6894112313103a250, exclude, exclude, exclude, color 0x6344308827793ba05767a258564a381786354a8210121564320, exclude, exclude, exclude, exclude, exclude, color 0x748569039618b5a450387a2679476558a932696210123723410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26431789437752b6859a0948b8759ab35279263556101b6021340, (packedPaletteRows 15 0x16040b010d420aa0224a0022203108188224302a108f04288125405118408c08)) [(0x7659108a3474913aa9465670b1247039678275648b32125025310, (packedPaletteRows 11 0x56082a840d40899402490062417108b824540921a014c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x295a406779438a538724867192843a971857a56031215014320, exclude, exclude, color 0x846330651a798a694270582a7b932149675466a120315725430, exclude, exclude, exclude, exclude, color 0x83a590a63b739476305681297bb51a879b86476210126851320, exclude, exclude, color 0x26495437798453826970ab18a6a386958a32656150142021340, color 0x086563435727504974b4b7874b96a9265089689121213013540, exclude, exclude, exclude, color 0x246718a9ab598167b5706a89614a369886524b933012702a310, color 0x095272349860aa845479114a6371496a658428a315632012530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16980a57437425962bb58623b69789654a7361895820131031720, (packedPaletteRows 14 0x2f0215402a90104441e1097050a8213c092e029501246802308118108c02)) [(0x1698b689427435983705a63a2597a4659a2561875b30121021830, (packedPaletteRows 16 0xba8035081a8117300a9015c502e2401110b8845c412e204f084a8212308118108c02)), (0x14a507867827459475b9262569335b48763941b8a820131031420, (packedPaletteRows 13 0x178106c011d0122480b20208884430220913024a6805308198106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1460785571435b4ab65463ab8a36747264ba39a230121026750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2896074373259674a39a47a8564b3859617695825610182021340, (packedPaletteRows 15 0x16082e8089280392004442a2117104b84254120e084f024b80a2308158116c02)) [(0x2456783959a824839a0657ba246163a58a8739545410129061320, (packedPaletteRows 17 0x5880bc0425082e810940469013c4802220f10878821c30260a17048a8091b0815810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x381a65914293796750786289757594812458965140326021430, exclude, exclude, exclude, exclude, color 0x84ba5b7420376a8057661847270638523768490134125625310, exclude, exclude, exclude, color 0x2b58734709345a3466ab896a374096b77426979101212612430, exclude, exclude, exclude, color 0x7414a3859166a98056791275265938a25893456830124024310, color 0x5a6b94489123148067582b6aa943b8186a93494230121056320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b95045843679365864b67a81867438975b572a9a910212012540, (packedPaletteRows 10 0x1e88174083a0224a002220710418241c090e028d012)) [(0x20b4865743616945a89b650757b9a94a758752b93910212a12460, (packedPaletteRows 10 0x2f40158208a8044c02e501114088844440a61083048)), (0x2857057443669a85986bb463763211537a838a27a910219017560, (packedPaletteRows 12 0x2d0016082f021140839014c480222090c048425c142e0297012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8052659437ba557ab34077298697368162798a911026a8125b0, exclude, exclude, exclude, exclude, color 0xa6b0358254762484948a13746bb72a89837ab56120371013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x891a43b66487a31531890578a8bb653a92735a945620124024310, (packedPaletteRows 11 0x460092a00f440792004441a181708478241410ae0497014)) [(0x4538810a735b694a15760657a912a39486a8b7249720127428310, (packedPaletteRows 11 0x262016880b4045a011c900e405714088845c302e0a17048)), (0x467b328487a952a323ab0657598137958a879614ba10216016320, (packedPaletteRows 9 0x98804c104d100e601128008881c40a60a15012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x67282a04a719348943807565924968a3896748931021a61a320, exclude, exclude, color 0x79b53a78a9268574539046b9549b674b7381aa1120121043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a608512184652957946a6a8879541574931879120323043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7b249a6938163bb701579728a4765981a39b565650421014320, (packedPaletteRows 12 0x2c8045102a808f28089203c808a280111088604c12220857024)) [(0x16a80a3937b942ba457b8529873574962b4571698620131021a30, (packedPaletteRows 9 0x78806a804d101a8117402a901044416108f050)), (0x294785723491a835b608a769b427198aba183b945630215014320, (packedPaletteRows 9 0x158026a045480a2240111088841c2106090f024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x85343b64a10a5967aa0482b953940b56968b56512139a024130, color 0x5392867846658374507b91374b8961764b915a9210235012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76230387534694505879b478a8b164245891686110235942130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa379168752485393780576b45974936586183a945620121041320, (packedPaletteRows 13 0x15a008c4056082b0215808ba0435009e4041110b88414300a0909024)) [(0x245680a583a741987307561a695b36958735a2946410212972310, (packedPaletteRows 13 0x138204a10250212808724088a044422e2091102386054212e0497014)), (0x72b4186b549628a87905679287b3657b881b7a345630121041320, (packedPaletteRows 9 0x158209c0425102a841730008881c21120907024))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x19a307259b53a391889b47528347a54758a9156720421014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb79583a48416246a3054657921495651963a469120823053180, exclude, exclude, exclude, color 0x2560553271841a8789494875614a958b946a2a9130632026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x34704816998a95437a3556085a2a034876923a742012126876310,
    color 0x42178025353975a89a3668a9872394a8787a49356510421014320,
    color 0x7862a3194930a92442386057541a840989857614a513216076320,
    color 0x58742014546387769a936a2a1896a95843967248a810213032710,
    color 0x23157948a8372a54839606399a57346a958489656510721021430,
    color 0xa526130949828347743805768762a7a9838a76549610125451320,
    color 0x0273539458a8a1066148a96745993a4707a695344612126025310,
    color 0x96753128729287433649568a5694936a71836754a400121051320,
    color 0x2364858a9766a57445034959738829367a1436287a10121023650,
    color 0x2897310994824a4a780567684295a4398173a584a630121571320,
    color 0x207193688a41354954917506492a8a47538685246830126a27310,
    color 0x3479048a9a75388196605725a16a3765878269a45612124024310,
    color 0x285470456076145a1947a9319689a85706937251a813232032540,
    color 0x479a86a37035a961a790482589132089682493675617124024310,
    color 0x7549683034790625a24750438365407a658a89762611212a18740,
    color 0x432a0249a8535689896a605717862365895187a45671214014320,
    color 0x37a429a85639320842866057a7406493885973647811215015320,
    color 0x2749746886a0a529896057935a63407585a97184a511232034160,
    color 0x437a0948379328928a506728a59a9753881753a46516214014320,
    color 0x19a3083258a73978490576478629657a86a791545624121041320,
    color 0x3286290a4a597486685407537586256197847356a310123971420,
    color 0x34480a6569a219857382957a5468934a15271934a710262014360,
    color 0x2519347863a83405a1695647a1994a83778936a45a02126027310,
    color 0x6207a30589a789245495612498541756838719a45a10323413720,
    share 0x5884264a53721472b563099b685a176484a37b85b510213036420 (packedPaletteRows 0 0x0),
    color 0x34870929652438a39805674872696437876835946a10121571320,
    color 0x690a894373a2469275a765245788235a975381925610146021340,
    color 0x6887029542194374890657426a51436585173684a930217516320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2116] treecertify1168_2116 (by decide +kernel)

private def treecertify1168_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x529b81349659762b87a6ab0548a06584736527a97a21313083210, (packedPaletteRows 12 0x5c100d400a8417300b9014c3002089501446804b08114040910)) [(0x850a7231915640799a76490a7840658473498a25b521313283610, (packedPaletteRows 21 0x118208c082d1016840b408a94034900a2405110288434301a0853024b68053082d8056b00450132482d2216902)), (0xb978613a2577254b29b6a40948906584738547626521313083b10, (packedPaletteRows 16 0xbd005e402b02178021a802502268093402a82804112a0295012a6803b08294040910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07b356585621704b92397a6a4969b870264954a113312025b30, color 0x894350171668435495a0789ab9708a7238ba4ba531212042310, exclude, exclude, exclude, color 0x71032450b5ab46843056758ba725b826b7a3449831214672310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096485a3a3584b06345bb74a6b91526839028653791212a021540, (packedPaletteRows 11 0x56202f02134403a104d0092501114088285c052e024cc20)) [(0x04528a6994b61537b372874038556901b837b6951912214084620, (packedPaletteRows 19 0x5e082aa0074084a0154c01e4055140a89054442a211510468602c21220a0b02488091b08298094a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03685b693787a645a8740a782540637a72a6349b12121021580, exclude, exclude, exclude, color 0x07265681359543664a27890a875071863978489412219047520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa963173864710948b5a1076548a2b9348832a9645902126427310, (packedPaletteRows 14 0x2b1017820ac0846009ea0134209a041ca02e240f10878812b082d5016a02)) [(0x68514293739305489b4707565b843a958a968174b802126761320, (packedPaletteRows 14 0x7400d820ac011540228415402a9015440921087042a8095308158048a80)), (0x75468164a2343ab893780657b8a3ab24885b73642901125075310, (packedPaletteRows 9 0x158809a100cc01a500312048600414260496c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x458201713a6043897465779a3a4986a6389548a021215652310, exclude, color 0x4871005a936955631058762a7420a638567a492231128a68310, exclude, color 0xa37629393454689a505681476859b75869134b470212a081320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b3a891a3b0795696235b456b467538979354866501472024310, (packedPaletteRows 14 0xb00515001a1044c0222117104a8605421020897024b6105b00a15014a02)) [(0x28b1871636703548a72bb24656573498a934b8765401542026310, (packedPaletteRows 19 0x56080b00554208a044d00865013202a8903c4226205705008225c05260252c20b6025300a55006a02)), (0x2148973aa34b236997a86746508795a643a974825601812024310, (packedPaletteRows 16 0x2c100d402e8817240b8a03c422e181705008225c109a024ac20b6022b00ad500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x497a183a76048a398b68b2672986a763a2b9456301214042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0936448739884265b717b02b9a510479878615935621253013420, (packedPaletteRows 13 0x15804aa0234a02a2089102a84254112a049501456025300a55008a02)) [(0x8a4650734783915b957ba01b9208b5769b3274a55612124024310, (packedPaletteRows 16 0xae004604230047440aa1055022a808d300694034901a40470c038221b00a55012a02)), (0x7a46b4b99830713a398a0b18a2037b6a9b3276945612124024310, (packedPaletteRows 12 0x7c403e042a804d2808888441422029101256022b0095500aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9b8140b8734902a5405875302495762b35984a273112875b310, exclude, color 0x4703b2029486b890687a6463498075513879498152121564320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x805472b964b9746a50878339784052935842606121316253410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5097683147b18943a1599b05b6a34279068275648632125427310, (packedPaletteRows 11 0x700171015820aa105d021a600d110b8841c09260254c04)) [(0x03452756a5446783ba8983b069a19708b567b3599821213012740, (packedPaletteRows 13 0x178203a100d012a5009140288414412a18150844828440491a008c20)), (0x36a5491616702435b7582b7997a759048268b57aa421313026510, (packedPaletteRows 13 0x78204a8035021a804912048882442122041050b8124404a98414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x84a013634597a7589ab85b5a29b583a05248997132124024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0762415a947a61a98439b9b67540b96a5634786312523075120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063b15a3347805a987872695828497a50742563b5621146042310, (packedPaletteRows 12 0xac103508268103300b9203c80862407084880953400d8406c04)) [(0x4285324670a7b5b637850465a107548ab97b4162ab31612082730, (packedPaletteRows 16 0x4c104e0086809340259011c500e220710898810c2126085101296804308258090c02)), (0x81950286b627b5ab6940593477653908b97b4a832a31712043610, (packedPaletteRows 11 0x260406a0154203a042c809a180905068213c0912028ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7813895a4517619a6901a67a367945254938756042328023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b51496b7054768025893a60538497a58476379231412023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7981248466390b46790587a5630a19586516b784b932124051320, (packedPaletteRows 12 0x7c403e010aa0134089a0144a016405510838421c092d8414c04)) [(0x384b1259a4a3b767390658ab7280439a79578a247201125985310, (packedPaletteRows 14 0xf004d4208a045ca0124817202189024300a108105068124c0491840ac02)), (0x809323ab66a97856789760465b381749a124793b7a01242142360, (packedPaletteRows 12 0x5c10460423004b4200a021ca02e209704458120c04958088c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x023899727a308ab46692b3674a7b69308ba4356142171031420, exclude, exclude, color 0x0651872a497a38936709a7a420b879384296556231146042310, exclude, color 0x3741289653ba5310678698280a3945576932492401127857310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b5885a463b36a7494362705a49165290a47639b4921813012680, (packedPaletteRows 11 0x5d402e8813420ba040d0116500b20288a04448222107050)) [(0x87304901a320975415832ba8b67973256b0698355a21168b62910, (packedPaletteRows 14 0x1320118804a803d081260152804890244412210910448815430261093024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0986587536608a4b3874314a26ab41707b29539412215015680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x468990a43a204657a89b27897b6b7986015872365621515012340, (packedPaletteRows 12 0x3c40260813020f4081a011ca026211310238425c112a0497014)) [(0x65ba1230a5304597937687ab4653b6a1924897317901242142350, (packedPaletteRows 9 0xda006c083600968417280b9014444020a11014)), (0x07a42863375846b965b94907b9415607892187355631212012340, (packedPaletteRows 8 0xad0045101e8115300a94054902640510c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05681349753274093aba6846589376a1096a1852a721152026340, (packedPaletteRows 10 0x2f020b4049a013ca02e2211084b82844092e0293012)) [(0x0527b34994aa062845856467a1890256736158797921313813240, (packedPaletteRows 18 0x340179000c085d402a880b408b9801480ae2817120b8885c422e2097102986054142a0895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7aa194693787645b6093680593ab676179a3258224131021a40, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5307281936a4b5b849a4694659371b8607296a318601252142350, (packedPaletteRows 9 0x17820ac081d0802480f10268603c10aa028f012)) [(0x6205a8936539781a737826465374b108ab2876418b01542142350, (packedPaletteRows 13 0x138806c1036012e8055300b9015450062415108a8814c212e0857012)), (0x276538b3954096a896867b4659481a37019b32750701242142360, (packedPaletteRows 13 0x17880ac102d102a840f408b9401c4816181708488282c11260283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01648a5b48907375989757b6869b40927a56456231215042310, exclude, color 0x38a4319656743657a7045606358a1b72ab186b8201482172340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76324a48057933945850449a075a89927a38656181212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x345871079963856a6a2825564743a8916289a347a901142027350,
    color 0x01643293aa775846578685099a5847096a2768346431212012350,
    color 0x3218445a29657096480768a915079862478653426a12313073510,
    color 0x056927a489a428657a422850a893170498a435a66513136031420,
    color 0x925163798a73486967387025465485a19529a178a801142042360,
    color 0x03295846a6848a92746a870355a714089139456a6921123035420,
    color 0x2178a8459373a978a58392456603a459776239455401612026310,
    color 0x0a27496383545806673a87987284a7950573a4296511126023410,
    color 0x479803615a345616380578a2538092a466789a349221127a47310,
    color 0x593804a3a94859763a2627804656041839a289a67611152024350,
    color 0x240596378437a673a81a085643851a967a7862396901242152340,
    color 0x0a59183777465334894a0892a6392805782736955621614042310,
    color 0x870a23a3858497195665104653497168a2746a389601272142350,
    color 0xa89025083477a465476386405790347689126a376911252312a50,
    color 0x24a31058879496739863059a67aa2684779a26545631215042310,
    color 0x0642937669a79842a748582051a8045963419a678521313013420,
    color 0x759a13a8a8534709670268564403976a564935278921142025310,
    color 0x725a36491467a89387a0824658530961729781366801542125340,
    color 0x238093a565a76394871a84465674189a03674a897801252142350,
    color 0x7523063aa94846156487908a365482970a3984325a12151029460,
    color 0xa31a284364779805378959a64655693a192157a88501242012340,
    color 0x1365382a2679735aa489745648790463a72a46894a01512012350,
    color 0x8008653936759a1864a97097a27a096584a268757412123523610,
    color 0xa627708433159a54930864831957a4023634a2754912216056710,
    color 0x835428253379a496a70756a497a60954868573144912121068320,
    color 0x7a230994a35487894648a0564158739a6a2381696701272152340,
    color 0xa375988a7250a6968312675644870931a34261986701452124350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2120] treecertify1168_2120 (by decide +kernel)

private def treecertify1168_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x74bb56479863a815a95390139ab06574826178955812312026730, (packedPaletteRows 20 0x7c102510128105402b9805ca00e481720268883442020895024980a5b402d8416c0245805280912108902)) [(0x71360ba924750b3a85b72036a49075648a4296759b21631512730, (packedPaletteRows 21 0x118201a100d0092501520288905c442e2117104b881243016091501286804302118050b0045015248212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63b17209a88539a6175b4a36056748257681458410232472130, exclude, exclude, exclude, exclude, exclude, color 0x914702abb527a397a3615a427b86b4364815765530621041320, exclude, exclude, exclude, color 0xb42810a69842b65a9544a573076548192587b86320131951230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0198a374a872460b64ba9bb23977b264a904ab975613621021430, (packedPaletteRows 11 0x3e010e601124089011c480a084f02456102b0215808aa80)) [(0x01a8435ab8327604673498a5279724695a0497a55613621021430, (packedPaletteRows 13 0x17880b940449022405311038845c301e1085042780a5b082d8116c04)), (0x31b84067a592563b684b98b28577a29845647b855610321021430, (packedPaletteRows 16 0x3d001e080f010f804a94004412a180f08428213c091e029301296104b02298088a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27b8426b936979a374a689b503a96b57a478956310121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37987023b8a2367591b8156289aa578364ba56175640421014320, (packedPaletteRows 14 0xf10078027a1035022e500920228605c2126049501416104b00a9500aa02)) [(0x13289473a3b95487b76a566a89b04823728b51347b50121021360, (packedPaletteRows 15 0x36022688152804890244226181508468244c1126085702466101302195012a02)), (0x14a7806134b2b37a6938a99b8a1b278a6827ab645630124024310, (packedPaletteRows 13 0xfa001c102540268105048b8125c0522024ac2056042b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x471328498106524a6955a29378856931749a66510328a031420, exclude, color 0x42183b5b920879397a2a578b73845b384975a56102541041320, exclude, color 0x163355678aa75b7830a82b76a43b56497813556204121041320, exclude, color 0x736a05654887391784a2891aa4625882a349765130127024310, exclude, color 0x87a9654632579a15b49279a10b7a96923748a65130124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72b6909893a137b5357aa2456b6837a9582a379654101b2062310, (packedPaletteRows 11 0x460092810324008825c2112091104288093301298054a80)) [(0x21578b2393538461a9486946504957a388a367925610a12042310, (packedPaletteRows 17 0xfa002c405d402e601328079205c502a241711008825c409a028ac20b6022b00a15014a02)), (0x728530a6327178499563a9456b93765488a942366410412052310, (packedPaletteRows 17 0xf820bc023e00868817404590104412220430c0b8425c112e049501466105b00ad5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0856349ba893280671ba2968a94b6358017345985621451014320, (packedPaletteRows 14 0x2b100f420a94034808e2809108a8423c09260297012560453011d804ea02)) [(0x43a65b5487314a862993a3672027a5946782965a5610178023410, (packedPaletteRows 19 0x26201300575003a021d00ae6003240b8a04c442e2101104b8810c121e0856c08b6024300ad5012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x76942a49bab689a273a869082354b98473ba656110387023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb67304967a276398ba8465398ab17441ab7899a120212014360, exclude, color 0x423a849a9186b287398a520b7a89426794ba856110656023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x867420353a7a4678b514095b8a396b8407a1a6947421231012630, (packedPaletteRows 16 0x3c40460827008d4205a044d012a48171202884144126108b04898121b4015840ec08)) [(0x0289a538437876953964b76741b12906378756295614125021340, (packedPaletteRows 20 0xac8055400a8115300494054502a2415110a88454412a20510c088244410ae0297012b6804308218114c04)), (0x6894a375347236159a6856784b905246879159a8b720131024a30, (packedPaletteRows 7 0x36022aa01530008821412298416c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x839b2a5160189717b6a0914754073569872648395634252042310, (packedPaletteRows 12 0x8e004608230107420b9805c901e4049024a80a3c0495a016c20)) [(0x032965972a70261863b0748a5490853765a1b4978731421514320, (packedPaletteRows 17 0xd900aa201d009a6015240b88834421a20550c0a8225c05160256d00661013022d8094c02)), (0x31492163b89b5a49277965b82075a9684a836b7156208a1041320, (packedPaletteRows 12 0x3c101e012b005540289204c808a2201104b84223021d8088c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x027494ba5a107459a3197b7a83426082b754365138125023410, color 0x0a2785a93bab51380478953947508a13b947556241721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82491b67b7a193b15a46a295b0b37a569397a42b5630124024310, (packedPaletteRows 14 0x2380118808c1046022300918022a0234a01e4803108088234301e090ac20)) [(0x734a011a82695bb873489586a835964a761a478b5620251041320, (packedPaletteRows 17 0xf880bc103e020e88174209a041d009a4057120088214122e048d012461023022d8092c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x204458583a91b8b3697671b865074871ba254a8130212742530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2905872374818462695a59ba459a8609743364574610a21713820, (packedPaletteRows 8 0x2c045d0222241710888815c122a088b014)) [(0x2194078a79562b9383a5ab487253064a795b73a65651421014320, (packedPaletteRows 10 0xb10034203a023490264041140088834301a0911024)), (0x58b206734361694798ba752758aa49b5268652893910241015670, (packedPaletteRows 10 0x2f4015804aa025ca02e4817202989004412a1095014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5727943525368a83263146899a0461583654786010217417520, exclude, exclude, exclude, color 0x28407b3385682b365a64982a6034758b17a3856751421014320, color 0x148473b97a6b2a7639562b98097853b68b69756230421014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b45170a8b33a927a483562a45808657471569489830121741320, (packedPaletteRows 11 0x36080b0117500ba205d080a811740289401c10aa048f012)) [(0x3147908a75b0683489b4a6287ba629ba0b2a67585641231012430, (packedPaletteRows 16 0x3c401e022f00535001a100d00a6600920298a04c44262113102786034211a0497012)), (0x6a833879b5745619716b5629b57048357178ba249420121028360, (packedPaletteRows 14 0x1b100d8083a8025102a841540849201c4802208710248605c2112090b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189442b7678ba2542918a3796057a3846385b6715630251013420, (packedPaletteRows 10 0x12a00d28099201c80822089102b8605c122e0895012)) [(0x560380ba387208799713b6456748953b0167b458ab21421514320, (packedPaletteRows 8 0x5c1035081a8085140889044420a180f014)), (0x3797043a19328517b5a8694568a67539ba2b46955b10412024310, (packedPaletteRows 12 0x3c1046010f00454407a103d00ae240110488425410a20295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x79694a338485701a3294560546938a263a8945a112652024310, exclude, exclude, exclude, exclude, exclude, color 0x78a94a4743b1893a7166ba0298b74a3874a6b56210283032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8739a32467528a09b9069a6754035876914a78655651421014320, (packedPaletteRows 13 0x11a008c044d0206804728039201c80aa2415110a88214300a0917024)) [(0x8b34792aa372680593066274a4035876917a98355651421014320, (packedPaletteRows 11 0x5620230117500ba205d022e808340278903c440a1815084)), (0xa96982a773a32805b306286ba4035876917839655651421014320, (packedPaletteRows 10 0x1300958029a204d0206804d28088904444122097024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7948376a51a952b918a624798038496a781b6a395620421014320, (packedPaletteRows 9 0xf8807c103e008e6009202389004412e0491012)) [(0x79840923ba65b86913b745782308a79b618b64395621421014320, (packedPaletteRows 13 0xfa007c103e00aa88134083a02549002280d120088854302a0915042)), (0x0a9437b7323b9a751885687454980573a1395a875621421014320, (packedPaletteRows 8 0xbc4055081a8113280688414302e1085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07279b8a3b487a63290892764186907a396a765142183031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94b6951725378a4b331764b9b57036943654787120621041520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x30a9754388545623269a617189a560748827a694a910232478530,
    color 0x219465027a885aa76398785620439678a837a4956531421014320,
    color 0x027483575a638a0496a889793a6a14685704657a6512132021430,
    color 0x1759724363823a894a8756842968a45673965174a600121051320,
    color 0x2458a82993773168a195674650783596a3976a485610142042310,
    color 0x729a8632519843a2948542576036985a43a148796510761041320,
    color 0x2a77108483a5489746039a371382a405949536a76516126023410,
    color 0x012949a68733a6a57374684593a574890436587a5621921014320,
    color 0x3865a8349a72960867210949a535017648a256787411432025630,
    color 0x378a014959335a96584a27a68a427893682643756510125024310,
    color 0x43760315a2974652486a8569371a6589498247a5a910832021730,
    color 0x1263793877598152a38a9a7160485a379a9386276540412024310,
    color 0x268308577a53a429519a49a94679574863a463576710321018520,
    color 0x874320a692a795366a1508a569294507a14597a65631421014320,
    color 0x4739063a9a18245771482154663978a545268937a810562029310,
    color 0x2346086189a358765479a4839504a71689175246671a232052130,
    color 0x819403867237a9396715a79264579a3866a384175620421014320,
    color 0x79a4352189362765a88a4276508476a393a879415610521041320,
    color 0x925305747a821765896a38648294739685a56347a610421013520,
    color 0x364a047285725893938a56a2157934a5767a38147810216016320,
    color 0x4995073638a28317725965645a67854395427a988a10142026310,
    color 0x53620a8575aa1739644734a982706845986792519810231412630,
    share 0x2754694b63b1847851a592875869052474568379b310323029610 (packedPaletteRows 0 0x0),
    color 0x198352a1927a6375389a4267567a350483a451875604261041320,
    color 0x32034a8937a8959a514626971a875623954698376510124024310,
    color 0x4902783852873a753965972a6a3946587845a6915610421014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2128] treecertify1168_2128 (by decide +kernel)

private def treecertify1168_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4831b2655908469a75b896b3b9a42a50b9739a526012143231540, (packedPaletteRows 16 0x7c1005101e84114088a024500824805120a88204142a049501476201b081d810ea40)) [(0x8a503267b53428a169484a901b8399706a1796585012324147630, (packedPaletteRows 9 0xd820aa045500ae5005108b860240495840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa3408678115843779a56047982910a476759450212536246130, exclude, color 0x40aa65b81983b3b6898a01593a7406a16b94250212348241630, color 0xa0b74799b34985a185a852073281b807913b750212435132640, exclude, exclude, color 0x306999745a3717a568750142a8a4069167a9250212345142630, exclude, exclude, exclude, exclude, exclude, color 0x36075984936817a8684701893a670591a497250212534142630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6278595a1934160b7b834a2954a068547a39b675b912313072610, (packedPaletteRows 14 0x23400d8202a041500a2501124089014c48122213104080a2404a18408a40)) [(0x5b817209366928477a96ab3097b06754846358a98012123453610, (packedPaletteRows 16 0x5e002e08170209802ba805d082e8097402192054440a2055014480943080d804ea02)), (0x530684b09b86a19417567430a8b067548b34a8752912123753610, (packedPaletteRows 9 0xba00bc0124c01a500d20288605c04a98814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x295734ba15804b2639a70a68357a605b3b7146355614261031420, (packedPaletteRows 22 0xb40058202c045e00a6a0114409a044d0126804f280892044501224110c088284411220857012561043021d8056a40)) [(0x213578b16b34a6989672b77843b0675484b89621a901232051630, (packedPaletteRows 18 0x1740134201a0444c012405112048811c30020893024b80a2404a9880ac2056042b0091480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x672384aa905973449a5569a5788a67173682484203121061350, color 0x53b812b6a02637878a9a9654978ab52a8935bb9103162051360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36825097468971459aa620b725613ba8774b8a395a12134032860, (packedPaletteRows 12 0x3c0435401a840520288a0044122181704898122300a5480aa02)) [(0xb39259484604b375a77806872a965b89353872191a12141032540, (packedPaletteRows 16 0xbd0006102f0217808bc011d080e810d4049980344116204104468123c0519810cc02))] [exclude, exclude, exclude, exclude, color 0x07592974661053ba74313589b36870862357998412184032610, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3785457b925a106899087ab90263546932485a612713803b210, color 0xa100b6162432a095b95247569548603547b16b6721a43937120, exclude, exclude, color 0x73a5067463485a990262974a58a067865297364112143032510, color 0x863bb4870153b45a50637968087a6b2a76548561142320a2410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937640a72584365a8bb06a4829bab809516983747b23121041320, (packedPaletteRows 13 0x13a005c104e0407004742058900c40a21811050b8093b0815810ac02)) [(0x324961835a815b695a4279ba793065748759b24aa701312042530, (packedPaletteRows 16 0x3c105e022e811328089203c809a240310818814430220911042080a5b0811810ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x13249a3ba9452a65b057627b4a07987a9b13464503121791320, exclude, color 0x390473058b8541865608a793057648654982774212131269530, exclude, exclude, exclude, exclude, color 0x6935a461845a7568a7358719065789321786579201213032640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6312ba046309715b6195986754689054ab8b4a30421243532160, (packedPaletteRows 9 0x158107c043d0222804510828822c049da006c20)) [(0x0a7b46978695483b73652810148a26207953b8675921343021640, (packedPaletteRows 14 0x2b8015440aa100d022a8095402b9804c9026181305098244c1095880ec08)), (0x017796485a452938a36528108497a6a072538a67b921343021640, (packedPaletteRows 13 0x158201a040d0096501312098884c412620490c0b6802b101d8416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a93b4632b765892a769aa76191978632780b64010152321053, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x538101474676852695649b89a2195b380b375698a702134234510, (packedPaletteRows 12 0xbc0105400e8117402b9013c301e0a0f048782234052d8414c08)) [(0x6377910446842529a6a487b357a59a670186a5930502151231640, (packedPaletteRows 17 0x15810bc041d100e84174083a024cc01e500f20298884c4222181104888225b4029840ec02)), (0x89a567b4462415b27906a71b683a3094834872a17901232138450, (packedPaletteRows 12 0x3c014d0226804b30068a034481a208d102a8122b4015840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a551446038475ba76265937b26768a406137b289b02131231450, (packedPaletteRows 11 0x46082301155000a2055022a8057024780a2b08158112c02)) [(0x024373a58a56b946985ba068752b6075815876349713124041320, (packedPaletteRows 11 0x17000aa017404a94044901e240f11088605c09118812c20)), (0x17358446079425a4b928a639ab8957a8b6b87139b502131231740, (packedPaletteRows 12 0xac10360082880f4206a012c809a20410500822140499840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb2889954a732b34b56075726b85678153b89456013124041320, color 0x347b228560a97893572b85649873b068b731404101562162350, exclude, exclude, color 0x75416463a45968a30182817969574aa53796489021253031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5624832746108965b9750b94984b7790a4835427a712313013260, (packedPaletteRows 10 0x17020b8086a10350222601112088810c12060897024)) [(0x35a4b8274607a9452b4660a29a751160857723698912313013b40, (packedPaletteRows 10 0x1b02175009a045cc02a5015202b8a04c422e2097102)), (0x5b743a8246072a4586ab60592b761160857a57629812313013a40, (packedPaletteRows 6 0xf200b808ba205d011e5007102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x382740b1587467469567aa92830a5b1898a5265112436032140, exclude, exclude, exclude, color 0xb26a74317a875293569947358b58604798a6586012321051a30, exclude, exclude, exclude, color 0x077b594469a35a3b66804942ab5670913526726112323017540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95a73401b4704b81289a162967a08654745769288a12353253410, (packedPaletteRows 8 0x9d001e402a501520238813c301a0901014)) [(0x7a2a13289760b471465a0495b58580ab6384b6278b12313043210, (packedPaletteRows 9 0xf8206a205500a6500d240b88434301a0909024)), (0x7a5423794780421bb95a950a68708654738ba4911b21383053420, (packedPaletteRows 10 0x1f040f802aa022c808a2405110886034122e0493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4371a932580a429a87605769574598675983456123126041320, exclude, exclude, exclude, color 0x315076889293b45736497956234860792b148a6081527421350, exclude, exclude, exclude, color 0x028586a42a30589b437b9b2779ab38a14b78556134125031420, exclude, exclude, color 0x61520478609748289a3167a5485a7b5418b3797321523031420, exclude, color 0x86b47a4706a383549078446557018616a35b2ba213512012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6b7520a95842531a97398087639085647189ab75a431262068130, (packedPaletteRows 16 0x6c0125102e81174041a013ca012480320248a014480a20490c048282412120853024)) [(0x467890a45a8a5931372610a37240856471526874b712351062830, (packedPaletteRows 10 0x2720135006a043ca026241311098844c412620510c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36b5a56175a348ba4807826b40785b967542120012321416530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a7420464b189a9a6737a0b913707564882ba1465b31212082430, (packedPaletteRows 11 0x3602230053420aa04550122804f28079015c422e0913024)) [(0x29a6137947348a871a680575a490856475468219ba01232562130, (packedPaletteRows 6 0x268413404198054808e1807048)), (0xb29812436a3408a9b8406a731ab08564784a79125a71312072830, (packedPaletteRows 7 0x5e802f2017810bc0134a0264815024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x78298b74aa82553a63406b24516547b86743505101213634720, color 0x963203a5b278ab8a90765ab829b07876985348a113216076320, exclude, color 0x6a408073521475762909453b075648724a956b513123296a730, exclude, color 0xa4b69747a1b98a18506538a706584712b76546b301232582130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95428a6873b3576065967b917506482863457ba103212972310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b482375194708356b679594756856b405286734a613212042310, (packedPaletteRows 8 0x3a104d022e805110418600c12220491014)) [(0x79b513298416035368305969b4708654746789a2ab21412072830, (packedPaletteRows 12 0x7d0046101f040b4209a025cc02e501724049010c420620510c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2a49bba3628196a8935871a456704818976a495041712027630, color 0x23067b469485a454361a894752806787653297a101823193540, color 0xa765849267886a2541017364087546b8514a72b301232451830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2759a89b174a871594047a380865471456298ba301232452130, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8456307a2506735a91a1983428997658026185477912341042630,
    color 0x873a494859302764478a2a099613a0a7865296586511632021430,
    color 0x861a49879610453a75360a5847a1996a73259a745623218042310,
    color 0x743684a9a5809a232a58095756438769a96713585211242061340,
    color 0x2a3709419437895a6572644a1865670481896a258401232561730,
    color 0x5430a2688439760a45a078679317045692687a419811232152430,
    color 0x3128a58496769a6453a095489a220687356a71387901425321640,
    color 0x035792854683a0157a965406a617460498a96a731821213432950,
    color 0x598420654634151978a6973a57973a86082a74616701232132450,
    color 0x9432281680a35967531a04a579206a785349a7685671294041320,
    color 0x83742a56706514a695658913548489a7029476319a01232132750,
    color 0x534a2089360741a589a164799875379684a27368a611252042150,
    color 0x896a71a5a7024935347690484768a065715389765623121021340,
    color 0x9a57a0834a743826285705196453760a883619a76211242051340,
    color 0x35495817850763a9a9902414938680547a6784217221362061530,
    color 0x0983287aa657199a6336406759a58064772146851441212052830,
    color 0x34750a56a2397828654690697340865479a542618711232041530,
    color 0x0970a34935853214265857064a879675048682a99812131a67230,
    color 0x5448a0396a95216883a1067378476504837862a42912123047510,
    color 0x1597348556293a087269a783a140765484a98261a861232071530,
    color 0x2698604aa30591278987347431a5a834043527863912156056210,
    color 0x6354321a76a78987269674a84564905a825789131901513043260,
    color 0x1aa85946372065968a23145497a673948726148a8501072421603,
    color 0x3220859208a74687497912651a3a76950139a7585641538031420,
    color 0x48105375054726397a869a94a68a6894051867346a23121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2180] treecertify1168_2180 (by decide +kernel)

private def treecertify1168_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5763b29a461590a98560b38327a0ab65739935bab712121036520, (packedPaletteRows 11 0x46021e840f4024940444212109104868092308118108c04)) [(0x3297496a46148b57a2805aa6589087453966395bba12131036420, (packedPaletteRows 14 0x1704078082a043cc01e500f24079014c4402208104488095b08158110c04)), (0x5673925b461879a6987b048327b08b6537993468b412121035620, (packedPaletteRows 13 0xba00ac102e04170101804aa105448121081044a8123c04a98114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x82390b85691a769364b65724190647584873574012123538920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98526519450b87a738b8636b7451962573267b957401213036980, (packedPaletteRows 15 0x4e080f00554208a0414c0125015120484204142a049701436105302298054a02)) [(0xb576aa4b4503929218189a24a7838675483941577901231034520, (packedPaletteRows 18 0x17800da00bc105e042f01178025a8034c01a480d202a8905440820a1302466103302198054a02)), (0x25437698460345956aba4876a19185b368b152a9a901212032540, (packedPaletteRows 15 0x1e8023004f408390134502e220f108688104141e0913024461023022d804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5942715846734063790b6a816a06452b936a57b4ba21213035710, (packedPaletteRows 16 0x9e002e042688114089a011480aa209508488243c112a048701246104301218052a02)) [(0x67387a09460b151527982a59839865740246b895b012132536710, (packedPaletteRows 14 0x1b02155007a0154c0125001240a89054412a2047044a61053010d8048a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6372b15467a89a398a585b1986504798b7a36b5021213036920, exclude, color 0x2149a7375a8a89659844563085a746873425a65013212042310, exclude, exclude, exclude, exclude, exclude, color 0x831779846360569522a04a786459a894256a750012132437910, exclude, color 0x08172b846854795a5435a664705a8b73456b8b6312123031720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b681258906b7734849279b5947653b8b1573465602121041320, (packedPaletteRows 14 0x2b8015a00ac10560227009580269404c41020893024b8094b02158050a02)) [(0x23a631254ab8499574a78716304975a687948a655601612032410, (packedPaletteRows 19 0x46020b00574403a101d010e805724079015c50222117050b82404112e084ac20a6045b012d8046a02)), (0xa72681639b294735b8458742b0459867bb1375865603121041320, (packedPaletteRows 14 0x2b8015a00ac1056022b00958028a0434a02e204104438122404ad8412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8462579b94a3805b0716b4782130475983b895746021236134520, (packedPaletteRows 14 0x2a880b420798054902a2815050a82454112a0843024a6045301198052a02)) [(0x16574285894ba0a90897b7a689047a38539781545632121041320, (packedPaletteRows 13 0x178082a8035101a840d4043a013ca00e404510848244c11158116a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x85375689a342049607ab7148067549a848653a9121213037520, color 0x7ba068a9749206585b72479a948670a86975150121245143620, exclude, color 0x1568726b397b8a494289a640a9735b74391a565032121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0856247ab3b40b6459a4566b3185a072538969a131212062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0865653ab9a7844318981034a292790a36b7b96a1921271072680, (packedPaletteRows 8 0x4a1045021a600b2805920240915a008c08)) [(0xa190207446367597b85b906531b740b5836b86948631212532710, (packedPaletteRows 13 0x15c002c8056082b0215808ac0214409e108705098122c04a58108c04)), (0x26b01075465078853474bab7194398a5b70a52989a31212432510, (packedPaletteRows 14 0x1b80118206a8035101a840d4086a023500921087044380a3c04ad8410c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5862674634729738a950b2519740958611895b630b01243135720, (packedPaletteRows 13 0x158108a0434441a210f084a8285c122a029501236103302298094c02)) [(0x6852a6463452b835937012749740958165b971680901243137520, (packedPaletteRows 19 0x36081b010f8048a805d08228115140a89054442a2115104a8813c210e0857024a6103b02298094c02)), (0x398275460752b269a4b656b19173658a06ba78318a01234134720, (packedPaletteRows 11 0x4f000f01014409a024d009e2415110a8280c09218410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0158a6ab597317a90ab4673970ba54246b73556431262042310, color 0x094124b6ab87572908917535a0b798a73589456231514042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x963408b9461483ab74b5677625b238759605726887123210154b0, (packedPaletteRows 11 0x6402704138109c0455080e4041140a8902421060a15024)) [(0x053785a4461853a89679066b7299a6b504828745b612321017430, (packedPaletteRows 8 0x3d002d0816811110898824c21060a0f014)), (0x0a37795446145bb59884099b23a28ba5037582366312321017540, (packedPaletteRows 5 0xf500aa103c421e2043050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6523594461b8779468687639307b5429a92579a012351013260, exclude, exclude, exclude, color 0x399208b46b97a646b70b72a604765891873a9a6112323013420, color 0x58893a00b36ab2826793a4b7479158607b24860112342741530, color 0x357ab4629b585766b1096a7410895ab7a537979021323123560, exclude, exclude, exclude, color 0xb8427563a38736a16075a9b6603479854b358a5012421714320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x730219a6452780a45b654983925b7639a9a675415801234136720, (packedPaletteRows 11 0x3e081b02114083a014c8086240310818825c212e0897014)) [(0x3208b7944587605a81956472b591865976957321ab01323123840, (packedPaletteRows 9 0xd8026a015cc02e2817120b8885c412e2051042)), (0x279a18a6453b75ab348706b317a0b6873658324a5641212032410, (packedPaletteRows 8 0x9d003500a6600928099204c80820895024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x297307a456a24a58910a826709687a736489256141363023410, color 0x35a273b9705651a1607a824649b37574536180b802421614320, color 0x02b944983a06a97a386728699ab78038a724956141213032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x815436a14628709a75074678ab0675948635894aa521323023910, (packedPaletteRows 11 0x46082f0083420ba022c902e209708428221410ae0497014)) [(0x35b914854604a986a760a8a652890564797643257521323023410, (packedPaletteRows 11 0x5e8006a00b42019805ca02e481720218900c44062113012)), (0x07389685465673a31b14706492740586985b4126b921321024530, (packedPaletteRows 10 0x2b04135005a203d081e805330098904c40aa0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x41625a8894a28697936a19309462a8978365256031515023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a4b25733861709880a9b426a0894b3657a65b815632421014320, (packedPaletteRows 9 0xf802ba0455011a4809202989034142e090f012)) [(0x1a492b953704376a8705ba56970635ab995781b45632121041320, (packedPaletteRows 10 0x1340118102a805d022a8051110288444141e0491014)), (0x91a8045354297b467085b37183749805b8ab57426521312023410, (packedPaletteRows 8 0x9d004e042701138028a0154c02a5015240))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9b281a46779323514788739aa36b81095896b56020565134021, color 0x81a50595b0482b667b993816b697802973a587a321312083510, exclude, exclude, exclude, color 0x31a785664485974a5467122587964089653729a021313023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45723796b38b51607982a53084967575b4618ab012421614320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1964a927078b8743b8054586270386954395b1465623121041320, (packedPaletteRows 13 0x178109a104d022a600d240390154502a2415110a8843c412a204f014)) [(0xb34a17268a90758690a767452047396a8a1938465623121041320, (packedPaletteRows 11 0x5e802f0413810bc045e012f00474206a044490262211048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0641b74909385a96b851964897536027b635456321712042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x02a8498a47736596745170a3528374069a8865a36512921031420,
    color 0x783242a84637595a96904668412615a481967543a501213038720,
    color 0x2813569a67a7405938087646570a34965975628a4a13212052310,
    color 0x265134174679a5a938838a7969086547a37a42895601252032410,
    color 0x250036788a92404645a839a2567894a50a8153697a11321953620,
    color 0x17334a856849a957056882a954093568798671345627121041320,
    color 0x09371582467a54586aa6798a79329405638256816431241032570,
    color 0x3967840246a52a41a97362598107654987584a615801253137420,
    color 0x06495217326a13a685909a538478059267695841a821341045230,
    color 0x953257462a76876a1043a4928764150983a849566801253134720,
    color 0x457a9721a50638318a80512673968301759364575912424064a20,
    color 0x3a602967455980754a164a98356716498a2748398401232132750,
    color 0x2a1995744605a6371880198a77380549aa4972865661252032410,
    color 0x04371365469287a8a90586a93287450967294a616551321024730,
    color 0x1785a02669759a1379802489a0364795a48937615632421014320,
    color 0x87294a4698506358a06372a560a62547835487a95611213032410,
    color 0x263a8035480496678aa4977592a9371a850574365912126071320,
    color 0x1927726445356a85495308a68547869a464381799801213032750,
    color 0x862750484a073194323865a38752934806354a97a912916076210,
    color 0x738214674938509a585aa7196284a5976659a2485601213032410,
    color 0x2447805968a7546a7860359210a134875938176a5612326013420,
    color 0x8327454636429257a5897619518765a4064981735901213038420,
    color 0x86789246237532a614086a549974150865974a63a501253134720,
    color 0x8419a36a0672973670584578a3a907456a1867595623121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2240] treecertify1168_2240 (by decide +kernel)

private def treecertify1168_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0159278a973b08628b8796b39527834695046b755641231031420, (packedPaletteRows 15 0x56202f0109402298054a026404d120a86054210e084f02488095308298114c04)) [(0x2789095a7232b565478a20b35a910349a854ab875641137031420, (packedPaletteRows 14 0xb04058087a2035082e81152809901344822220704268125b08218116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49587919a248b678b70a638a69218a49a267856031327021430, color 0x8954685760254a6746078a36214087933819579132125031460, exclude, exclude, color 0x175304a29abb79606785a28998b137a58615469203126851320, exclude, exclude, exclude, exclude, color 0x7a80b568b328aa2432ba0938650456b846ab556141362021430, exclude, exclude, exclude, color 0x0a78ab623989356650b89b75186540b93956856441123031420, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x03782ba937a4b4759250868b721a508bba45956421139031420,
    color 0x0a93452751b2a84b647905a4163049abb946368231627073120,
    color 0x09784b643720ab517262867535867b40a358b562415a1031420,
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
    color 0x6936542945a7397528b32a64c6359ca473590021161731420,
    color 0x936784835ab69404677895ba08473a5768781152212032510,
    color 0x28778a492b384a57172bab0a495789ba83560341123031420,
    color 0x065789210b3b456386249718526a035678a81472123035740,
    color 0x459947a485a22687a82653785964064895b00321131631420,
    color 0xb34a8197bcc492570878b91097582a1546ac2051434175230,
    color 0x08957605752a2869a4682371498604a965561321435034120,
    color 0x06a7286a94788a20a7293183094a734a76564921136031420,
    color 0x8565742609198ba047769380529b473451943132621013560,
    color 0x097a264a0527481397a89635478908639a563241851031420,
    color 0x082499ab75b7c5c5088b97398a041457c9561241725031420,
    color 0x01947b36098583b727b85458a7190a3584567241523034120,
    color 0x140207869c6387b56bc29309754bca7c34765239121b41320,
    color 0x8a4257260863971793b238976945b34b5a560b41621031420,
    color 0x38045942766429763b7832596817051784a71032514615230,
    color 0x78429a2709698758976a51a96845734569560341123031420,
    color 0x4b0ca15126b33654a47b38516b7c076498672031272548130],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x63a9285290a7475498056b376575638449587ab021131631920,
    color 0x832958467430a75a40b759785096b23aa6b93ba261121031680,
    color 0x2138459a0297838697675a834986a57367348560415a1031420,
    color 0x08195862a370b97a67553648374691807a198b8152232036150,
    color 0x429b36821933a6776581b78663841a909a8b2a8071412024370,
    color 0x647826719350ab893309792ab804ba9678645ab231141042630,
    color 0x03249875608987a1729a9853834697506a54856241531031420,
    color 0x038a924560b692b8329a5b6817456380b98a656421159031420,
    color 0x369580b170a3942b90872657b88094157664579241312526430,
    color 0xab826753025846359960a493a654678374398b4021141a31520,
    color 0x0729a8b326957a85b857092b73b0a491637a956141235031420,
    color 0x0569a05730824a5896aa798634876590b6a9748221131731520,
    color 0x815a3615329678423177a6584278063a3a746b6040501271452,
    color 0x7a82a035b8238252b0a92876106a74b86b57356441163031420,
    color 0x68243693b4a08a4b87295b3976a5b2988249656051131021430,
    color 0x16b7959a0823534526704a860534a168576ba48231217067520,
    color 0x13845ba2594086b298798b267986435b349b556021631031420,
    color 0x568382760a748479703b43650579a284a249648231151051230,
    color 0x32297bb4a58a8948529675824380975a7a93b56041131031420,
    color 0x18297253a4698756970a3167075ab9413948556421838031420],
    shareMany (0x0292458b5338b679a7367930836b210852667b425641157021430, (packedPaletteRows 9 0x17880ac105508228109300990124482e1095024)) [(0x0282763356483a9ba79bb9a063a5210a5269b4625641159021430, (packedPaletteRows 12 0xac105e041ea00f3008940448092280f11078843c41121817014)), (0x07a34879546835ab37a68930b265710a2562b6455641128021430, (packedPaletteRows 10 0x2b40178082a014ca02a4049120b8843430261091012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab793563925764a74b65803479164b70a9364b78921123021650, (packedPaletteRows 7 0x5e8026a015402b9404c480a0885042)) [(0x059748223b357861849b780bb9a16459072a36946921613072580, (packedPaletteRows 9 0xb4201a022d0092601520238a024420e0a0f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07574b63a153604b46a483785a6a1b70ab48239221513072650, exclude, color 0x5787a6a3b20ba94643b879830643587ab846339421121071520, exclude, exclude, exclude, color 0x03829aa45578293a5670353976543089847a5b9421121071420, exclude, exclude, exclude, exclude, exclude, color 0x0788a364a54634975370a97812497086a867556231125021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x031856774a25849bb397a063a4786405a93a95324921162021870, (packedPaletteRows 8 0x5a802c4816220b108888244211a0911024)) [(0x0a579844382536078a183ab496836475b907b39269216b2021780, (packedPaletteRows 11 0x5e022a81154047a012cc0164053110b88424300e0483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x38973b726b7a5a705864826960ba9437b953456241121041320, exclude, color 0x08875393a640bab47a8b438965a4239056ba339221161061280, color 0x0a87944158329486730837a696b0743a3467bb922119106a280, exclude, exclude, exclude, exclude, color 0x0682598579402a77385928671794a8504756956341123031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0987386a842a036b2772a9b36971a7468904a9685641132021430, (packedPaletteRows 6 0xea017408b8845c120a084f012)) [(0x28730b4b9132a667299058a852b1b387056468935641ab9031420, (packedPaletteRows 11 0x16200b02158088a100d011e600f240790134480e0903014)), (0x078b384a362a9b672b9270ba36818b04796497685641132021430, (packedPaletteRows 7 0x4e041a840f40889401c502a1085042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49a56b379874a2957b0927823527596a6a2b756031131021430, exclude, color 0x2137a8b949b72486b36a592880b4a397739ab56041821031420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x904b38537367b12968b0a6ab51785469a154646201432128930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x473158938a802469695a9a7327a35264a75a46785601128021430,
    color 0x9a637588a56294075384047354810364598476a5782112a031620,
    color 0x4137524829206a84a87695679a33a476958983765601a21031420,
    color 0x403905775418250694a6895794a32769480862346a21131837250,
    color 0x014a8926a55372792892a023a58375049a6864a55641731031420,
    color 0x5846a0517a3a98657368427068231901267585460921314742530,
    color 0x0695847973430aa3763a9672a38182a479048a975621186021430,
    color 0x76982455347908a257806a931a20a38754148a675611236031420,
    color 0x015a6a41293876629587909872a73409581389455641236031420,
    color 0xa53446967a801739734a028519a7656904a875469821312052430,
    color 0x08379a464523968aa97315708a25720956a759465641321021430,
    color 0x0778a54349439a6769381530a9882406579965275621821021430,
    color 0x056848a74532a496a51720a96789340856a839755621931031420,
    color 0x03653488a49a07a497725897563187a54604875a5621132021430,
    color 0x893251790374a62a59a0797586294608573637855641261031420,
    color 0x7a2543684a38470562981792a3576257948984a55601631021430,
    color 0x4356073248689a17978480936527528306435746a912129065710,
    color 0x738a467a252954076845a39728614a96875386a75601123031420,
    color 0x84560689a3a97231a945706712810357689357467821214045320,
    color 0x7924345639867497688592a256318205a464a8975601137021430,
    share 0x354a94860861746715a91573ba9b47653a0895a65612232032410 (packedPaletteRows 0 0x0),
    color 0x12795a87037864398485099753a604892572a9565641321021430,
    color 0x82786a7503a4582a596902952a71074698a39a685641173031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2306] treecertify1168_2306 (by decide +kernel)

private def treecertify1168_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a59348437243b9589760856b2817126a37697825610145021340, (packedPaletteRows 14 0x2b8017808aa8055082a810d40239804ca00a48171083881041422048ac20)) [(0x9a8712854b320a474b63076525b7864397887b64b6301219a1320, (packedPaletteRows 15 0x57002710138209c084e020e8815420aa0455012a804b28018812c2121840ac08)), (0x3726548ba4a48b23863a0765285964a60b8163749b51127071320, (packedPaletteRows 11 0x6041e8415240589004442a0a15048a8212409258812c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x95ab82a3b42839a8740567729b446a0b817b89546461125051320, (packedPaletteRows 14 0xf10138200c082d08128087280190104441e21050c038421b08298106c02)) [(0x12393a5523872a7ab40675a84b6b643586b5a1944540121061320, (packedPaletteRows 19 0x3e0822880540899804ca01a405114038901c40a2181708408285c1122084f024b80a1b08218106c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a2743479b35479609a873896546781298476b110232012430, exclude, exclude, exclude, exclude, color 0x829363a7019a1390586196a82a43873a96b2446540125825310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14a786b2028596593a985764b2a395486b659134a530121041320, (packedPaletteRows 13 0x178024a103cc01e4051108888104142e085701226203b081d810ec02)) [(0x7325187649b657869a08baab698ba52732a743199130121023760, (packedPaletteRows 15 0x2610128807408590124500624090c0b84204141209090448812230809810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2398a26048b599a737aa847246a789715a83656130241041320, exclude, exclude, exclude, color 0x16b596a32788672290b35ab97065ba973416540028131531620, exclude, color 0x96b5973074a256a51a56b82a3947618343b677b110245043120, color 0x6441a92029586a873ba575762a54b6715a63485330121041320, exclude, exclude, exclude, color 0x2596546702b649a0a797b29aa495b61765834b9330121a41320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x203497843787964575a6a6b0b8631156ab9695385910212b12470, (packedPaletteRows 11 0x56042f0111440989054442621110c048425c12220895012)) [(0x295687a437073b95a563b4681854a3a618578b696910212012740, (packedPaletteRows 12 0xac105e0422a0134209a044d0116600928059012430020a07014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x763084437692584365894a54311768539853729012219517640, exclude, color 0x739280437b0955897804aa45b3076841b5a799a115232412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13562a7874430892a5730865b47983a47795a1646420121951320, (packedPaletteRows 8 0xac1025100e805710898425c12260493014)) [(0x2745347673130b9a569a08659b7a394b7895a264b410212652310, (packedPaletteRows 13 0xf420aa023d0092501120218a01c480e20430c068424410960495014)), (0x14639a828584792ab753057675bab73483987b545620121041320, (packedPaletteRows 14 0x2f04038029a801d009a600d28069014c48262213108082844122a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x9642a5359098678348a04495087a51a25863956113262012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x396412a59b284937b80576a2b954a3b688137ba47670121041320, (packedPaletteRows 11 0x1e802b01134048a0134c016500d20228602c21020a09024)) [(0x16a72857984839a2b3057692ab537ab588a9b1745640121041320, (packedPaletteRows 10 0xaa00d4086a02350092481310838420414120909044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7654789a619a7484665853963840572859a31a3012231012460, color 0x17938668b026893a45b279b48457b9493715656350121041320, color 0x164325a8b28699b04972796a746b38893714556350121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x193ab728524398505677658a4375b8397618457640121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb735a34287189443ab06756482754637897b61a48120121056320, (packedPaletteRows 16 0xbd005e202f02178089c013502168093402a9801ca00e405511068840414160493012)) [(0x17392a563a4839ba3805678457a947568a8971645620121041320, (packedPaletteRows 12 0xbc103d0822810d28049201c80ae240510808284c09260295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x205733a3a4a9487186944190465589617687923a9710252152340,
    color 0x4309a9623572438a68545617a595680a78671354a901124871320,
    color 0x4987523834620a49a3067529a685763983759814a110121657320,
    color 0x1297635489254a378a05765a428675398836a174a490121061320,
    color 0x397624765404153279a5a168825a9467a19a89745810323016720,
    color 0x1484238839209456a405769a6586753983796154a970121561320,
    color 0x14590252208796743a8a655678a6a5480a7681349833121041320,
    color 0x7329484a26a83993786075a582459304818635744a01126561320,
    color 0x24488693570193a4967369575a37675684a3a458a710212012490,
    color 0x120938a637843165a89556704a619426827569a49570125427310,
    color 0x852a09351443871a367460754869430a8a7385947912215062310,
    color 0x53297a09a5310a8745409668934084567a7584918612231412530,
    color 0x723828049716431a675067a459297654865391848603121459320,
    color 0x190694737234a853686570a475934567898a73548a20121561320,
    color 0x680352892527a9147536493084796a93547574363610121478520,
    color 0x2a3953863505971a7869972856447963a8241736a610142042350,
    color 0xa23498076923087a593a658a74969348718573644701125651320,
    color 0x936521448104896545a781867a335976452687a97910232032510,
    color 0x64381344950a5873a80576a682995a46851769348a20121961320,
    color 0xa69a2545058364684a739a54189396154423617889102120326a0,
    color 0x6234543a0483a997a6a9828a57679853628391755610142021340,
    color 0x7495629aa098234a630576627a434679817a98545681125041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2308] treecertify1168_2308 (by decide +kernel)

private def treecertify1168_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x41a5067784a0b63126488b57b286584b2a0359469721313025a10, (packedPaletteRows 11 0x2604165015240a8a054301a109504288094b10258412c04)) [(0x73a914343726980a6b8a0875564807b5346ab574b41212a061320, (packedPaletteRows 13 0xf8202a201d08168107402998024a00620850c088425404a5880ac20)), (0xab750676544386217b38305a24b185970248a47b9421213035860, (packedPaletteRows 8 0x6c4056082b00975001a021c04a58812c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb476a416720153435b74886978265a49a5b765a021313026710, color 0x763a588562a1409685478ba70896a3719746a49112235035620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x092b84934a1a0763854978756a87352902738a955651124024310 (packedPaletteRows 14 0x2b008d4209a045cc00e501720268901c301a049501448095b082d8096c02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, color 0x579aabb210158148389456873954a03a298759b231472072310, exclude, color 0x38415357639a594067876562093475982567449201128786310, exclude, exclude, exclude, color 0xb5a26534743067684078a87b604758912ba7558113232012630, color 0x07a8693471378935b49066b285b067724b39556251124024310, exclude, exclude, color 0x677960a54b8583219854563085179b249531782031262174360, color 0xb77528b32a953829a8b4651437a890824ab17a9001542147350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x913524748a26013689758bba70b56897a6894532a721613035910, (packedPaletteRows 11 0x6012e811124028901441121809084882404051e0256c04)) [(0x6245057410362ba7b9398479aba74596093a46758b21613035210, (packedPaletteRows 13 0x34402a1015010a8053202a8905c4106181701486202308218090c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x473b48180b65a286b72627a9876341351764b56021535031420, exclude, color 0x216537945688749396a6894098a13575a4238a8031212052460, exclude, exclude, color 0x690a38526744982249054aa834795617648357a023131561820, exclude, exclude, exclude, exclude, exclude, color 0xa767b24950a72ba80464a8064b5187196427358331212063ba0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0498a53647759602b3a6579387b16329840314ab29211250b1a70, (packedPaletteRows 10 0x2f0409440ba1025022a601320278a054412e048b012)) [(0x0a379546488549017398b86316a263197404236559122150b2480, (packedPaletteRows 13 0x17810aa8045101e841540439403c48262213102b82844122e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x088437649670173693789153259138409b645a9512216052470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x693b24a87514360a53a7096846578691aa289371ba01242192340, (packedPaletteRows 10 0x23100b8206c012d0826810728058900c3016048f014)) [(0x46b575aa9830819613a608479b2803a95274935a5621124024310, (packedPaletteRows 13 0x17a004c403d400e880d4086a013cc02e5007240b9013c481e2091024)), (0xb53929584713460a958306784657839616238b75a801242162340, (packedPaletteRows 8 0xbd005e202f0817820bc080c3006084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08674a224a359807b858629b476398a40135476aa921135051720 (packedPaletteRows 12 0x4a8045021e809140269400c808e281712048881c300e090f024) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0783972435a0b8a97625b8a6587390b38924a49121152057310, exclude, color 0x76a826809362a4650a78a531709458a45798298123132071460, exclude, exclude, exclude, color 0x69a2703843897a3148a465573a918082a356770051262162340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3554018a64837983849b465963751a0b3582a10701262162340, (packedPaletteRows 14 0x2f00555007a105502268097402b9012c4816221710298424c111a0851014)) [(0x25b76433a9a49713879406465753a619b897a2310601252152340, (packedPaletteRows 14 0x2f40118025a0134c02e5017240890134481a2055050a82444109e0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x917663685818a750489456b549306732894765b231212074310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x752393823a104798a576a646586947a3598a57326401142052310,
    shareSome 0x0531467a6562780b94458998a3a95746087a64327821132035610 (packedPaletteRows 11 0x5f002f4017810bc025e009681174045a0154a0064817202) [exclude, exclude, exclude, exclude, exclude, exclude, color 0x54b9871a632596b406863a9710b6833ba8417a8721214034520, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x260373853997488497764a456a84913601a862599501252162370,
    color 0x84957699a3042a362735a2076a8305879a637a595611142021340,
    color 0x0925743a48875383a64a9065929307a583789a255611124024310,
    color 0x2349a58a831a06489760975640576893a76832549711252042310,
    color 0x14043273632a48896a5680a590896453735a61747a92121851320,
    color 0x244789aa36158907695390565640a169378682a77831212042350,
    color 0x09386a7a79748a032a348295456386970956132a5611462021340,
    color 0x658078a98632649a47a5a3085149650875a394760921123731420,
    color 0x301a74686369a8078352944659578a340a7345280421172521360,
    color 0x625a347a8973a125a984024651038467993782417901562168350,
    color 0x248754837930866a5316a556430765a199386217a501242172340,
    color 0x395604843a2019a8a5869a5776584715690573466712213093420,
    color 0x9a48243a46378152193a567076926347863578a48201125096310,
    color 0x285a873a7813470936a95646594365a78795628a6501142042310,
    color 0x46076087495071322a384989425a9387093527a6a912156356710,
    color 0x50411302692648a947078579a987a403685a39746432125851320,
    color 0x302404765610949578836aa98698a574047685397a12213532410,
    color 0x9713883726430a596408756a9750948363186574a042121561320,
    color 0x5625798a134096a79375a846534701a6982396716901242142350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2312] treecertify1168_2312 (by decide +kernel)

private def treecertify1168_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23871b94750428a99a735bab485b957a3828957a6530141021340, (packedPaletteRows 12 0x2c1016022a8103102b84204112e04910126620330819810cc04)) [(0x72498b5594028b963ba44aa8514136a859bb96326510182021340, (packedPaletteRows 12 0x7e003e201f080f8207c043e010a840712088810411298406c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x798416137275424a5ba5a39b05476189ab4878b310532029430, color 0x13984654778a676a349a87540a5793869615765230151021340, color 0x3659a88023674478279a92651475689a894a356210153031420, color 0x739758902643a845649264a8a12967389a856651301a5021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324946b8b36875b931721a78905ba9364a2943b65610152024310, (packedPaletteRows 16 0x8c4015082a80533008940548092210d0c088423412020895042780a3c0491810ac04)) [(0x17582844973a9867ba9bb49650345a798a8697145620251014320, (packedPaletteRows 18 0x78003820bc0456008e880f408a9011c500a2405108386004110e084d024a8095b080d808ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x148a9a6a95235a968425760976834a736914556270121041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327b159604b829493886a2875914b8765789143b5650123031420, (packedPaletteRows 12 0xac0455021e4043108a824041126028f012a6203b08298094c02)) [(0x01837968b528a7a34240247599730645a69a4b375621591041320, (packedPaletteRows 18 0x2f0815820ba200d008e601724078905c30221097050b8245c111a084d01286104302218090c02)), (0x493b816a084a9667b317758b1396ab5802a795365612542042310, (packedPaletteRows 16 0xc2026021300898029a104d020a8051300b9205c8082280f10888811c212d8414c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5786645437a284b5286a9314a76075861ba3a29bb910212017540, (packedPaletteRows 8 0xac202e0822500720238815430020893014)) [(0x186b79a392b7392893282a42765086b7459a83675640141041320, (packedPaletteRows 11 0x5d1022810f30039403c482e1807084b8285c12020897042)), (0x532685a4370263b514b671a872997a3685bb57a36910281017520, (packedPaletteRows 14 0x2b01115003a101d02268089280b9014c412220490c048420411260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7a943843769353265b869571154960878b64558210212017430, exclude, color 0x2983564377a46543979a5871160a53846328a89010212412670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x739208619b2058968367ba65924a38b974817b395641241041320, (packedPaletteRows 6 0x1f100f8407c0404412a1095024)) [(0x87422519b6a98b67b748631567204a5693ab79415610253031420, (packedPaletteRows 15 0x26802310118083c0155100e8049280a92054500a2415050a82404112e048d012)), (0x73820a51932097b6a3b968b582496a380481a7595641241041320, (packedPaletteRows 8 0x7c403e081f01075003a0144c022500d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x984a79ba746ab3937482163b487640588627b5b110362012730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x526313897b069471a4698a465b8a0635439475867b12512042310, (packedPaletteRows 13 0xba000c2056082e8085402994054482e209308408285c112e0497014)) [(0x1ba901735890723a67388b26543a578b078539415642951041320, (packedPaletteRows 12 0xad000e202ea00d420ba0154c02a40530489822240912028f012)), (0x361798479802796a4835832a5b5a76491a4951865610523031420, (packedPaletteRows 13 0x178043c0125082e8083280a90114422e209708408225c09220295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x329809b89360872b73b942765a53764b017b45365641521041320, (packedPaletteRows 11 0x56011a88154041a013490264055104884254112a0495014)) [(0x308b734a262573899a16562ba4a863075b46a5176910421514320, (packedPaletteRows 12 0x8d001e00ae804f300894044808a281312078845c10a60497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x387495a43293a01670656470a36895564987a98121842025310, exclude, color 0x7896a8330a4729a09427566a439875149785a56231621041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1756a9b8232a593a474b9452607a3b496b96417a6530121041320, (packedPaletteRows 10 0x2310178027a045d0096500b202a8844430221081044)) [(0x1285387a96b923975678427560369874568341595640121041320, (packedPaletteRows 14 0x2b1013420398054a02e4817140389054302a1097050b82404112e084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3847a39864a03a769086a74206a589123986a56291421021340, exclude, exclude, color 0x3ba271328aba85b89427650538a79b698453156140271041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2497125964085697433a5a781a387546987a94356510182032410,
    color 0x178692a953294684a7472a46507398a56a3671895630121041320,
    color 0x24a5386637013495a76487965787815469a472a55910232012430,
    color 0x284936556a7a89783a46a17950a278369935642a6510124024310,
    color 0x1329457a08462993768a76983a789654354681796520151031420,
    color 0x1375a42608695a7486829a287a947835663581495620131031420,
    color 0x67a384234701896578a393259a452076a98a89754910261512730,
    color 0x327508a6a8203945a4768797a36891a50196478a5641932021430,
    color 0x4a57283781039a16915a87564a6394875326475a6910262052310,
    color 0x238935a94501732878495697aa86435977a849656510a21014320,
    color 0x175698372aa925896a472495608a73459a3471856530121041320,
    color 0x1379895604a3528a736842576a8963754376a1955620121041320,
    color 0x9773285a2809a416546a85683923a475896564374510121037a20,
    color 0x894812324702a973564a65a7548659487913a8647a30121061320,
    color 0x4239278a360835198a595665474965a38658a3729610142042310,
    color 0x428439729a0379a465569a3486702854975a6814a810131562730,
    color 0x97a426342825893517876849a0a8573697359a615610a21014320,
    share 0xbaab26160713549638495947a730458b6327496a6410272932b10 (packedPaletteRows 0 0x0),
    color 0x79617a190348a518348195627278946a5325a8975640263032410,
    color 0x6828a83507325975a6984269aa9537486349716a5610241041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2320] treecertify1168_2320 (by decide +kernel)

private def treecertify1168_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09352b7164741605b48769697a845a87360364a1a821231032490, (packedPaletteRows 10 0x26a013420598014420a208f042b81244048d810ac04)) [(0x0845627154985602a94b8136b9729347b8071539b721631034260, (packedPaletteRows 11 0x1e022a84114087a014c9026180502448095310118106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x31b87aa51a4b8497821975b3203547ab6285a56041636032410, exclude, color 0x0638ab915460b45a859b296a978243603298656241135032410, exclude, exclude, color 0x08639b9371b394645752056b78704568a467989221131052430, exclude, exclude, color 0x75b1468a994739834284869a523871466735aa3010150256792, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084319545693b8ba7960a268767203a98287946b5613124024310, (packedPaletteRows 11 0x560222840720278880c42261813048282134092d8116c04)) [(0x829b456374a70596059612b787b83692464398275631185024310, (packedPaletteRows 19 0x4620030209500aa205cc02e5017202a8a024422a1815050182454112a084f024080a4b02298088c02)), (0x084317545a93a66b790bb2a95a72b3095285947a5613124024310, (packedPaletteRows 13 0x17808ac02454022880d4208a0445010e4043108986014109a0494c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04558a7718769b69270596354342b5089a984236ba21131032870, (packedPaletteRows 10 0xf00895004a1044c0164043042681254048d810ac02)) [(0xb52194278a365446046b689b12378b05a368ba92a951134032510, (packedPaletteRows 13 0x17c000c082d00a6601124008884c411e18050848828531009810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2a4b85773959580911597b4973a8b5386724b56031242042310, exclude, exclude, exclude, exclude, color 0x70a9804167945b50a638542a476085639758258221143632710, color 0x38b83a6a097687a940b6540549a38149b312a27112262041360, exclude, color 0x83615a39832b896055476a2049a638a1638427a052141241350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36255977a887b406940682b9a611074596a46357a812313013420, (packedPaletteRows 9 0x178085a8045100a500b11058844412220891042)) [(0x49b0286728382a9ba56705856a456739048157640a31121457320, (packedPaletteRows 12 0xbd002620268413408b9803ca00e481720228841c30060855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0828701366075a5471a749a265a498703a64859912291481620, exclude, exclude, exclude, exclude, color 0x83659864747510323a0629564b3789647b3681b021152428350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a49b8693156b47458760b3972304869284759b5621125023410, (packedPaletteRows 10 0x2b40178087a104cc01a5003240a9011c41060907014)) [(0xb3852b663a08975b457a01576a3197a68a28b7659601232182b30, (packedPaletteRows 6 0xea009420aa010490061089024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa8485a3974a3896769062785074658574931a15231121067320, exclude, exclude, exclude, exclude, exclude, color 0x6ba25013595274b468760298738651547681308301424173520, exclude, color 0x71b5b8836a56b463047a457160745826a738598021123423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a7395742958426b5280346a8637509453a84171921161087520, (packedPaletteRows 12 0xad005d081a8047300a9404c900e21130c098284c12260851024)) [(0x064827354a8536b29a3704b4a769a308ba3b75181921121087520, (packedPaletteRows 10 0x2b004d5008a2035081a804b28049012c21220915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb235708a6804994602b4650935ba685269834a6113512842310, exclude, exclude, exclude, exclude, exclude, color 0x36894556a20b9a846140676427415aa9243588b0a1323123960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b8535658779a6460481a97b516409857638a9459a01323143620, (packedPaletteRows 9 0x58802c045d082a8117404ba013c5006108f042)) [(0x089376aa541608b229373759a689435a042385965641152023410, (packedPaletteRows 13 0x158807a80450822810f30099400c901e208f1026842141406090d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5a0405379963126096863587841960578975276121432824130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6723745a9605485805868496a286043a791387244a13121027350,
    color 0x824a0a9a571035464792677368939874a607928a5661132032410,
    color 0x02a598463796a445a76078935847052a3324a5895611126023410,
    color 0x539a908614a739456870732a802847569a7492658021131652430,
    color 0x0a26654a31970878497a2a795983a765087534266513124024310,
    color 0x078349635721598474a4069637a59a360878a5736a12251013820,
    color 0x6019890a35725a49460536587614760583a465899721123823410,
    color 0x927680528317502a4660a459803479658a4786935a31121943720,
    color 0x04a29855a435a6796802796a88394605747386191621131034520,
    color 0x64503988a724654675412975a17206958935678aa801323123640,
    color 0x355686a72794a846194084a2570269158a2893659801323153640,
    color 0x6558097a32207a1478374684a5996235840468354912191065270,
    color 0x639472829635916a458750128a7a47862a8729465601135032410,
    color 0x654873554320791a8937084830624853a9382a64a912167064210,
    color 0x1794247421738609396aa8351856974a369238575601582032410,
    color 0x829a24756851344663a71475a3708965475a4682a901102302813,
    color 0xa8257946095864578017436a237405a69941753a6a12231031520,
    color 0x84036475192a53a7604792a7875986032285796a5631194024310,
    color 0x582a66473570984619748794a76309158a2893659301232152640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2336] treecertify1168_2336 (by decide +kernel)

private def treecertify1168_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x794a238b2342973951086586b4113098647587346b10125758320, (packedPaletteRows 13 0xf8207c044d02268055300a94024900a21090c0b8422b08198114c04)) [(0x8b9730a249940a63510786ab29110746395586744a12128678320, (packedPaletteRows 13 0x118806c101d402e8817420aa045d012e804730038814c14160846c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x687515673b75a83b95a6b9a820a23697821647834b30121021750, (packedPaletteRows 10 0x1b040d8082c014c440e090101498092308118104c04)) [(0xb91a0292834b4783691018b7a306857947a586925635752042310, (packedPaletteRows 14 0x130417810bc025e00928413408a9803c80a2180d05018240b08118108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4685397b3b1720568894172308a4573628b54a7120136546210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a496843773b5354b864918b3407856193b32a76910212018540, (packedPaletteRows 11 0x56800b04135007a204cc02a501310898813c12020291012)) [(0x2b34409798650296835a78854290798435615674a831121754320, (packedPaletteRows 11 0x6012ea00d440ba105d022e8087280692034301a0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x277865a8264859683b4971527343b2715049559310319012860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b93a34256540a64ab06578a26b3096587b6a1344072121571320, (packedPaletteRows 13 0x13a008c0445022660132407901544422211510438422c12160847024)) [(0x19b721a7863a41837905764968b6b37a8a2b83945640212042310, (packedPaletteRows 11 0x5e800701158023a2045082e500724068823409020295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x72b5403570b8494a861b98956a4965ba64a78a8102251916420, exclude, exclude, exclude, color 0xa49538b897193b80576718b4639578275893456140212042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3692b797a1648789680ab45904893ab7b2a38795613212042310, (packedPaletteRows 8 0xac105e008e840d28069010441061801044)) [(0x98b33b46a9251712a807184565409b37a7b38a92a810452724310, (packedPaletteRows 11 0x36202704138105c02151022808d280b9201c481e204b084)), (0x97358b62681379b89a0724456a349b5785b293866a10512072310, (packedPaletteRows 11 0x1620270211500aa023d008e5009108186054212a0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7491289b726a33667b482a9b03b768a9b1963785640121041320, (packedPaletteRows 8 0xac4056042301158027a0424808a1801014)) [(0x92470636ba17b33ab07a74b868a349076a386b915612421014320, (packedPaletteRows 11 0x4e802702138088c0215022a804920288424411220491014)), (0x427a0b69858397a91056b78453968b0576ba43185612421014320, (packedPaletteRows 9 0x78042a043cc022480f202a8901c212e0907024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4278b5693645602413961b634795a8b5942767b110732032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa7852376743165819604589358a56a48971269474910232012630,
    color 0x128a0347499686a95078a95679508347663781544732121651320,
    color 0x843a28797158175a961a51a9404735698a2985376530242042310,
    color 0x7965a49825a6314750876a821083924568273694a413127058310,
    color 0x29987a634758a665748394416830743518aa4276a610212312790,
    color 0x98871a3a252498435705677a285457398317a9645660121041320,
    color 0x24a9785938357a457367948a9019458635a342188610212012570,
    color 0x35a29377944a954681a6586430682a75427458196a10231012730,
    color 0x178473529a633689a0899826a039a85465a631876542121041320,
    color 0x13879a863742958304a642a8569573a487a431855620121041320,
    color 0x968442a259781aa758395668a920a317468463575310125069420,
    color 0x98a07a45232098694307564628560745815769348431121567320,
    color 0x943663948772492378a7266450a51389452817398910152051360,
    color 0x24691377a58a36439857a8569956034a831849565602121041320,
    color 0x439a628546295a6538a7a95740573864976a41858710121093620,
    color 0x43795186372597820846246a9859641a76a54983a610213034520,
    color 0x9407a497265a3781605872a898a293067a8396745613124024310,
    color 0x9519a63773828943085447a263487a569a1548975620121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2368] treecertify1168_2368 (by decide +kernel)

private def treecertify1168_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x94580973642516387b2602b96485a147086b6278a831532014750, (packedPaletteRows 10 0x27100f8209c043d0812805130028605c10860483014)) [(0x08a3549693739405b8a647a814672918630238a65621125021340, (packedPaletteRows 12 0xbc103d102e841140869403c902e240f0c078223c10a60493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a9663830b42547a305767861a10a768b75845684112b041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a4013b659379854b98a80429761879302b728b95643175021340 (packedPaletteRows 7 0x5e082a8817420aa0255009a500d084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x24607556b8394358484b098b076385b115267ab713262012340, exclude, color 0x8a23b4605ba633b485a046981065a7982571676413212012340, exclude, exclude, exclude, exclude, color 0x468727480352a36a9a9075460a76918474a939b121623034120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17365a44370a3176b8980487b2520835ba1a1b865642256012340, (packedPaletteRows 10 0x2702038086a803d011e804d12098884c14260293012)) [(0xa35839776404b6131b6502492a520465789954abb172131029730, (packedPaletteRows 13 0x11900ac4056042b00915003a042cc0222811110888444408a048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa24576487350b62708a53ba90b8172a63a964b8112534034150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x649346189b0793158a708bba5715730689a27564a823124024310, (packedPaletteRows 10 0x7040d8106c045d02225007120b8842c2116088b014)) [(0x7850896934a738b9711a4035ba14015a9872a7b96b21532025830, (packedPaletteRows 12 0x7c403e021300874084a024500a65015240b8902411120485012)), (0x28369544370286b4639b0478b15109b5372a37965671156021340, (packedPaletteRows 8 0x2c1016022284114048a015440aa0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x925077b41896236149405737b84b5642089856a1a632831015230, (packedPaletteRows 12 0x9c4026042701034402a102ca02e208f084b8225c092e0289012)) [(0x19625a2939a48b58b906754b6a2ba435068851647503121861320, (packedPaletteRows 10 0x1301074409a044d0126805528048845c410e1817014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x039843979058573795812b6468217390a5762562411b5021340, exclude, color 0x06985725864a59b3709298538137b045479b856143126031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x89247893450536716aa567567122a307958645890913124a24310,
    color 0x2469415973590a18a60738a5376508a4196872456a31242082130,
    color 0x05a74437346285a23578092986a819a6072923756516145021340,
    color 0x436a0498a405983671a638712968756829a405469712251012430,
    color 0x8960267154978543265aa0127348645a096523a94a31732091570,
    color 0x2a61045734062739478685948a594786a50a67825931132021630,
    color 0x6a7823537413460554096aa4198405769a126a745891232012730,
    color 0x246937535407264a680869895a35680749179485a711232015430,
    color 0x04587764a29603291445a893a51176954a0652798a31232015630,
    color 0x653189443707823679a680a4a4259705a39937565621156021340,
    color 0x377089653440652a865aa93884795a76140615972a12213013680,
    color 0x15674354a739a405a17292932a82648975a896155702631016430,
    color 0x357048596483a675466091286a959723084a13484a12231012760,
    color 0x208174a486306a3168a5075689172a35896695240a93124524310,
    color 0x43676a5427890aa49108918912390785426364575a1223a036410,
    color 0x24aa685797683a793558706a79432049586198244603121521370,
    color 0x7012569420764aa619478185a69548a73201978a9a32531035260]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2562] treecertify1168_2562 (by decide +kernel)

private def treecertify1168_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x59b346a4371456863b09786b72927a05396a69757a10241512340, (packedPaletteRows 13 0xb8205c041601228407300b9405c80a2240710218285410a20495012)) [(0x8b6049b437145675a69a7852789276a539039275a910214512380, (packedPaletteRows 11 0x4620230401500ba205d082e811740439011c40860903044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a820497931938b8350567678a53750a893578a45612214014320, (packedPaletteRows 10 0x131017820ba1035020a240510818240c10ae0493012)) [(0x0b2687b34848a7a593190597a4b82a017721a5385631245012340, (packedPaletteRows 16 0xac103540128817420ba0134c00e500f20268a034481a220d10868823440a60911024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069234b396870ba4571765b8a758a416048a156b5612283013420, (packedPaletteRows 8 0xac104cc0124045120288444301e1089042)) [(0x34a098b8a9b64515766b507182053b7499435a285621126023410, (packedPaletteRows 10 0xf1007810ba204d00a2500f10888425c1226084d012)), (0x4b38039297072b65a4a3789ba174a398b789b5415621525013420, (packedPaletteRows 13 0x9880ac0845401a840340489801c809a241110808280411060495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068598a945310a264a76b57291893675071a6485a632214014320, (packedPaletteRows 11 0x5e021f004b5006a0444a01e404b140b8841c302e0907042)) [(0x0a21475469980a5879b6b39a787362b9038569246521134034210, (packedPaletteRows 12 0xbc045d022a809540229800c4806211108438212c0922028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x7a98b732b3986160764a28038476954936a18ba210421914320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a97275490ab5630867645827045389b39781545623121041320, (packedPaletteRows 10 0x2f04114203a014cc02a405712098884c421a090f024)) [(0x19a3b23505a88739b8096547270a893b449831b75624121041320, (packedPaletteRows 9 0x178106a043d012a501520268843c211a090f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073925867a1781905475b298a43056643571856823421014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0237145297064a183821a7968896a457056a89376514562032410,
    color 0x04a459752308197885a9a291768273a50738a9545631124024310,
    color 0x26905363478a95785449a0a348750876491742686a11232012530,
    color 0x43a30497966a831875056792815a750688763a245621124024310,
    color 0x842a06837a93285387094a257715360a84a739166516214014320,
    color 0x57626894a803154a7056a96483190746883517949812235437120,
    color 0x97a51983a935823a2607485690384769564a37287510412624310,
    color 0x9761585903823897a069425a773806a451a439685624121041320,
    color 0x87242a5794a613649805975837293405871573463a10236165420,
    color 0x846407a938398619350567a761253706878239545621124024310,
    color 0x8792908a855a34453776585466a4137803267a1404102a2162350,
    color 0x42697583458a37136a457981625308976a8936275601124024310,
    color 0x6987a29247a78554560198a3237019468438a5670510325163420,
    color 0x657540262914a7363a989278a49a756108645a310810243135620,
    color 0x2a934357892a7465086762475a370468557869344610121581320,
    color 0x898a5a363129658716077a9460436789541693a85920421714320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2624] treecertify1168_2624 (by decide +kernel)

private def treecertify1168_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x79402a88307a916984b65414576a5614830263585813212062370, (packedPaletteRows 13 0xf8207c0856010e88134089a022480ae2215084b82854092a0297012)) [(0x76a9248b803954597b05761456736805149263a44813212012370, (packedPaletteRows 11 0x4d401a841530098844c40a2181708488284412220847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x46591382087a26b7458905762b93754861b87a34a503121941320 (packedPaletteRows 10 0x13010d5006a10350082480b20298904c41262047024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x0183a379b08926a491665872896a3071a964856243271041320, exclude, color 0x279720a053a1984a658a66546358743a46872b9103712542310, exclude, color 0x2910a661a788a643720a819308a956792356a56434912032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49532872a05649654a08927638ba04195176458aba13712017430, (packedPaletteRows 10 0x1b04075009a0154900e2407110a86044212a090d024)) [(0x3b9719b240325b658209a8a878750a94318734a55624171031420, (packedPaletteRows 9 0x78204a2035082e80974029901344822108d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0826249350aa1943b976a1785b963093475b256174162032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4a1b3455075629296078786a496207ab135876198912343013540 (packedPaletteRows 11 0x5e402ea00f4089a025500ae6017140b8885c422e204b084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x643ba622b06a50198b562a89045367543a89690183421514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036b46a2702618b98609a287b4908536757a43819a13421714320, (packedPaletteRows 13 0x179005c011d0816805730059015c442e208b1027860541216084b012)) [(0x0a92b0713a96b8367a8b46b1864835079824ba765713212642310, (packedPaletteRows 8 0xc0855082a8115404890124120e0857024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2187a3a017ab1019b971a4408356978ba927656693282042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07a382451908839197ab14b9ab847a35069835725621542042310 (packedPaletteRows 12 0xbc023d081e810d40269015c411a205708448215c0926028d012) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x0698479a635a1170b49271b2463078789653256231545042310, exclude, color 0x5904762478534754a908657a0a8367173a698a8213621021340, exclude, exclude, color 0x186a2792aba57a5087468b40835697987514656393141041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x067591a4830923a839728a217913a4670784a6515642565031420,
    color 0x4829a5736078258241530a753690793615863849a911264043120,
    color 0x729218aa49a80683760a57685920785a615674395634121031420,
    color 0x938a247570943a3179480648507a538612a8361965162a2012340,
    color 0xa842609980a71645754969583039754683278a565711232632a10,
    color 0x78902a88065a15766917a4591439758a02a473955631242042310,
    color 0x945674103642a21808576759a73a0584135841928a21632035460,
    color 0x6440826579a512367a8a9027956a0876354573469513121048320,
    color 0x62a1349347380a7a98285691a758a6947897162a5604132021430,
    color 0x8572a16630654148a7095a397974058635674328a413212089610,
    color 0x8727418413940a693568a1695924a678538592675605213032410,
    color 0x45a261967931086408748395630781a599287a515714232032a40,
    color 0x37a2195119869a53486a86475648053797268a455903212042310,
    color 0x3961342875499526725aa75861347508984a79315a01642021360,
    color 0x8392aa654708983670122467903789a5647a95385612541041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2688] treecertify1168_2688 (by decide +kernel)

private def treecertify1168_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x2b5a443706a975685974b8179649502617a825b63910218612540 (packedPaletteRows 12 0x2c045d082e8117404494054482a21111029842041426028f012) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4329725a9836954a756854a2568394701675498030121761320, color 0x4739582b9346859b6505a486056487391675497230121861320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09717479284b65b458895065b4930879ba1859375623121021340 (packedPaletteRows 13 0x17820ac0135022a8049280a9015c482a2047084282414108e0495012) [exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x4a2989131586754967a57a8975a068637514208120434632190, color 0x92768a3280547b20657614b91364585376914ab304217516320, color 0x06a8223ba0579588527421981b7930978354156341945041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b69875a3079541937830aab107a2984b2854ab75621153032410, (packedPaletteRows 10 0x26a017420694034900a405311098844c408e0845012)) [(0x850277ab390746a74894084656085319a12389a6b613212912340, (packedPaletteRows 7 0x462016840d4045a0154481e108d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x381a9a30291689b720aa87092648a3278a3695641461b023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xb073b85b19367a459640a379b24809567579a8416012231412530 (packedPaletteRows 11 0x46202f0215808bc025e00aa810b40279402c80aa21110c0) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x0965814a3b846b83710296a750b968483b95656142253031420, exclude, exclude, color 0x892a7709653a7059249a2864308a97317564856123641041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b869286793a83524a01987445a0786937462585613512042310, (packedPaletteRows 10 0x2b040f42099405c902e4043108686034141a0909024)) [(0xa74128252809673909b595b8730957b48b1597345643121041320, (packedPaletteRows 12 0x8c4056082b0215808ac0256009a841720268901c210a090d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x236573570195a4a65984639764849a86730a32677810212412a50,
    color 0x4983a5a4736a08a75908752678904728a92875416511325021430,
    color 0xa780593441839a596a70654863694507828a5374651221a072310,
    color 0x35879a64076a38459104483a920749568594781a6a12231012530,
    color 0x69835a7539141a34057851496428a305678632549420127a67310,
    color 0x327a9457960814750a819817a803a746226a89376541535032410,
    color 0xa55637394296852a8904718762a3971a058475369810234147520,
    color 0x64383437075246958a709a19758a75938a8956325621146021340,
    color 0x788235a70365984697695156434081a57a24917897102a2142360,
    color 0x782356494a6305a597499748213a97862893a6755601185021340,
    color 0x9882456974356a6569703a58103a17948427a981a710232132460,
    color 0x25349735387aa986648912756876a923098463575601124024310,
    color 0x568296957a846a353761a84764381507972a54380410242132560,
    color 0x7a537590a3842896690215746038967a5826975a5641142021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 2816] treecertify1168_2816 (by decide +kernel)

private def treecertify1168_3074 (α : Type) (reject color : Nat → α)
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
    color 0x42862a05379076347639857a195827561a4a54833a01213415620,
    color 0x8673a694651358079547025994a5072846aa48677421313012890,
    color 0x23407951985386a4a87019986478623709aa76286541521021340,
    color 0xa7021536244a98359a870549a825864a379156749603121871320,
    color 0x978642a585602753a1a0316279434576a89465371701421389520,
    color 0xa572438436126405685a86799576a897345795833901212017460,
    color 0x6567049293a7816585714830382035269a73754694121240a3510,
    color 0x75826078a319a082a5934364397438a9576365479701521416820,
    color 0xa5307419482017368946898976a659a3870365477812524025310,
    color 0x47421536288a94357a8905a698257a49386156749803121071320,
    color 0x8934058625601459a70a677819aa603584934a986412312723510,
    color 0x4656353772398426748496985a117956083387a5a901212015740,
    color 0x6a703537153864429879509852a8a796234324982601261417350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3074] treecertify1168_3074 (by decide +kernel)

private def treecertify1168_3076 (α : Type) (reject color : Nat → α)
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
    color 0x0791758a839365476a39840a5623a9087219a3865642121021340,
    color 0xa391398746073a598660a42574690a83781a57295642821021340,
    color 0x2381a79a36042847a3056776259607358913a8648954121041320,
    color 0x4397418a2367097a9580146589a087539917538a56a2521021340,
    color 0x483382967a2a740954970561925a871453865437a910326156420,
    color 0xa5332404897a9815957a897065469731427348610410262162350,
    color 0x83a1096a820324577968a9457269758a061593a85624151041320,
    color 0x759378668445a7015494a8a249685726123681970610323123540,
    color 0xa632839758120a327a06579a568146358816a7945740217416320,
    color 0x957345a6256904a827726849a17895a61637281a0610343123540,
    color 0x341a92a8907a2367830576a296410659879651845684127041320,
    color 0x430896830358a4a5979a477461286a930293a5685612125021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3076] treecertify1168_3076 (by decide +kernel)

private def treecertify1168_3080 (α : Type) (reject color : Nat → α)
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
    color 0x0a731696489854a7942a805714670928573425698512363023410,
    color 0x076246a9847852a149893037a4a80396153a18466512525013420,
    color 0x630581799867132483427a5648374a0697a35928a901512425310,
    color 0x037759054690586a836a68434172683145035829a912729421570,
    color 0x37542a064326798aa38757608945371481a685349801216415320,
    share 0x6563459237107a29a1370846507a853967593a61ba92421014320 (packedPaletteRows 0 0x0),
    color 0xa6705342495018265648933a97698543093657a18912721017520,
    color 0x67905782733a2491834a91546349687a01345a97a682521015320,
    color 0x4377a98660a534a365041754996705248251468a8912321021630,
    color 0xa544217a327894986576802a58351964a45367a16901237031420,
    color 0x6018989240a627743a2768a591597436098714535632158031420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3080] treecertify1168_3080 (by decide +kernel)

private def treecertify1168_3104 (α : Type) (reject color : Nat → α)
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
    color 0xa37837572a680359106749a25083469a59456a186521421014320,
    color 0x145733270398a6759804697828049a735a489157562a121041320,
    color 0x538453793480a627690781a49652680a97342a397912651014250,
    color 0x164926743537480673854aa87593871692189a575609212012340,
    color 0x456385993704a3187a6702645a087493525386798912142026310,
    color 0x2978943a24607a2875054a579049a536838a56145613621014320,
    color 0x345037a6a8638975a09189a25985430a614896a55621421014320,
    color 0xa87051462850644a6097567393908517493857a27a12312923860,
    color 0x74523289925703a9806a679a803a75684398a5475614121041320,
    color 0x436707841a0693549085835a705829467a4675816721231912430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3104] treecertify1168_3104 (by decide +kernel)

private def treecertify1168_3136 (α : Type) (reject color : Nat → α)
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
    color 0x1380a5697652a913978a429680a84396584a59166523421014320,
    color 0x639742aa8726138a3907855286993a06851753464610424157320,
    color 0x76310a528a843939580567976253960a8a1987645642121041320,
    color 0x2a4085753673a136898a62645473198a092783616910452124350,
    color 0x14527387a69a05a3896169758349a876581694375602421014320,
    color 0xa64839528a9725647904462a107419856358976a5a10323163820,
    color 0x948a2596357456a4841a7a48963705189273a6850510232132640,
    color 0x245989738702a85604a6627593067854979863455613121041320,
    color 0x48375a970a939562640817562708a653938a94755621214014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3136 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3136] treecertify1168_3136 (by decide +kernel)

private def treecertify1168_3328 (α : Type) (reject color : Nat → α)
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
    color 0x953372a8746025493506818529a68a1397556437a710424168320,
    color 0x67a4892434792a589a067527a58495038a9831648513126061320,
    color 0x3472369886701a9857a49565453a819407245a310510262142360,
    color 0x83519a1624a807786279427a66748539a9a176585603241041320,
    color 0x24a3559685706a640689649719841725a7258941a710323123560,
    color 0x76418235376987634958a58923890654791537465602121041320,
    color 0x42779665a084836536199a84702765198589a237a910243132540,
    color 0x3987a1081a39a1978017175646940853a23875645642652042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 3328] treecertify1168_3328 (by decide +kernel)

private def treecertify1168_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8956082425862a317974a7a90a36794075986357346341121065820 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6146] treecertify1168_6146 (by decide +kernel)

private def treecertify1168_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x267a043152843892a39786057974a55940a8a893764851126061320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6148] treecertify1168_6148 (by decide +kernel)

private def treecertify1168_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4235735a8a72486035978a06964506a1973568319a2971142021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6152] treecertify1168_6152 (by decide +kernel)

private def treecertify1168_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa164723838a2359061769518a967497a583695834a7560421014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6160] treecertify1168_6160 (by decide +kernel)

private def treecertify1168_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x09a0623998534768a6475a083a754680715927185945a1232412630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6176] treecertify1168_6176 (by decide +kernel)

private def treecertify1168_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x624918063a2472875945496a6739278593609138a57830131571240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6208] treecertify1168_6208 (by decide +kernel)

private def treecertify1168_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa99a72486805714643503693519a468053972875a64571212032810 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6272] treecertify1168_6272 (by decide +kernel)

private def treecertify1168_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x98673553a7a532445798679a14861964803a32a8615240212018370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6400] treecertify1168_6400 (by decide +kernel)

private def treecertify1168_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a0947453273518386a70696295a93286075a479368561124024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 6656] treecertify1168_6656 (by decide +kernel)

private def treecertify1168_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48a2832a6973508736905618957260945a873479568561421014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1168, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1168, 7168] treecertify1168_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168 : Classical.choose (branch_form_goal 0 4 [524, 560, 1168]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1168] [1284, 1344, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [54, 0, 54, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1168] [1284, 1344, 2066, 2068, 2084, 2114, 2116, 2120, 2128, 2180, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 1284])).mp certify1168_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 1344])).mp certify1168_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2066])).mp certify1168_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2068])).mp certify1168_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2084])).mp certify1168_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2114])).mp certify1168_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2116])).mp certify1168_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2120])).mp certify1168_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2128])).mp certify1168_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2180])).mp certify1168_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2240])).mp certify1168_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2306])).mp certify1168_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2308])).mp certify1168_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2312])).mp certify1168_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2320])).mp certify1168_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2336])).mp certify1168_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2368])).mp certify1168_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2562])).mp certify1168_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2624])).mp certify1168_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2688])).mp certify1168_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 2816])).mp certify1168_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3074])).mp certify1168_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3076])).mp certify1168_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3080])).mp certify1168_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3104])).mp certify1168_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3136])).mp certify1168_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 3328])).mp certify1168_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6146])).mp certify1168_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6148])).mp certify1168_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6152])).mp certify1168_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6160])).mp certify1168_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6176])).mp certify1168_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6208])).mp certify1168_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6272])).mp certify1168_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6400])).mp certify1168_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 6656])).mp certify1168_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1168, 7168])).mp certify1168_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1168])).mp certify1168 ht
