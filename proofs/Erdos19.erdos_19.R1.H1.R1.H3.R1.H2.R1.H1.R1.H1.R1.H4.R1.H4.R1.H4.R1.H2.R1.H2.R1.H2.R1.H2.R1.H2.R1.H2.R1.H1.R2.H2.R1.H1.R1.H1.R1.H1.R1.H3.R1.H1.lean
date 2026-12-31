import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1104_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 13,
    reject 13,
    reject 21,
    shareMany (0x472053094263137289b1a564b9a766ab437a38598715021615320, (packedPaletteRows 19 0x27001304098087a105d021e8055202b82454109a0490d008610130221241090804824230290890824)) [(0x09683a51719b426357b595646784924086732987b813021421350, (packedPaletteRows 24 0xd0056402aa00f420a98044a02a2815120a88854422a2095102482153081d810ab00a54052902d240a908a4601212290888824)), (0xba703159798a42635795b5646a2492408673b9a78013021421350, (packedPaletteRows 17 0x17a00bc405e101b01178041a8055081a811309048213b02156010a8065202a42290908824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x130b924757890aa675609849a505674875a9b4a322131612730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8620b23a9167398b27581649ab87701ab937aa0513026156320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7018224376a993604a865198369a55674497a816b502a31412730, (packedPaletteRows 24 0x7c403e0822480511028841440a6089502448095b40058416c08b6015ac02d5016a4025015a502d2408908b4811a302d0916842)) [(0x3694a02a8a45b76389147257783b5894a15824a65602131012430, (packedPaletteRows 20 0x3c405e101aa00d4206a045c900228170c0a8485c112e0851024b6104b02158056a8075205a8089210e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x7219b82504a63a485683a79976096b3468a9260183012412350, exclude, exclude, exclude, color 0x1968952327a7a5494357a65581968632a681960043012412350, exclude, exclude, color 0x2a87936491806a854559b3a2b98ab6473b52865104125023410, exclude, color 0x38b604957844072595aba8bb25195a64946852a1123230314b0, exclude, color 0x02976a5047394585ab5764673898143186924a8123035426170, color 0x03871a5b8846377a2890a2376aa704164a52865421535021430, color 0x26370892895a194674535b7937684759b457265102381012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5487407653a9b064587ba39462b879a8019583272612123013540, (packedPaletteRows 18 0x2f08094204a043ca02e4803202b8604c112e0855012b6044b00a95016a02248452302d1212842)) [(0x35a16b432795207ab895670aa5193065942687159b12434016230, (packedPaletteRows 21 0x7880ba8045082e6011120b8885c422e209710268484340218114c0265404280a1281091084844230211210848)), (0x364120a36875257437ab907ab875159064658291a912834016230, (packedPaletteRows 17 0x78086a044c242e090b01448095b00a96016a80b5205a80a92810908a4815a302d1216842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01294398b518792b457084a8b375ba89ab71236a13432025140, exclude, exclude, exclude, exclude, color 0x0a2785464353912ba977409586379b052894bb6112834015230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a92395ba6a44b0774121873b2785374a808473b5615251013420, (packedPaletteRows 19 0x5e022a84154088a014cc00a501120298a04c4826221310898824c409a180d090b6804b08258110890)) [(0x7849b20a4b950768a897135a627353a945743ab95616261013420, (packedPaletteRows 16 0x7c40454022811140229804c900a24170c0b848041111840aa8084900244012086890))] [exclude, exclude, color 0x05667384b4548a1a34918598a375061491b6329122729075680, exclude, exclude, exclude, color 0x043a2b97279a464a78903b29851840ba3849556515213013420, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x653400248ba5654a4b717369a635976a763ab9b212021713540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19526340aa794b7569b502868379a56477ba5294ba02131412530, (packedPaletteRows 19 0xe082301038023a80350822810f20238a024302a120904886101b0221804ea8065014244112116902)) [(0x2688b354aba7a98616b7039894ab2564741962b57902121015630, (packedPaletteRows 19 0x1d400e600920238a01c48022207108b848241092024ad0086103b021d804ab0075403a48152106890)), (0x21794034878b851a3a95b5a9a1b976b7449a37b85603212024310, (packedPaletteRows 14 0xb04178102c013ca026480111068823c2422090d024680a5b0211500a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x275378b5a466873863903655b63194789842b41101412025730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3694a87085328495a8901647243a65477625849102321a16530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x657731046a4bb935329895a846508965129b57a68b13042127340, (packedPaletteRows 15 0x36201b040540279405c5006240310298485c110a0845012261002c00d4054910)) [(0x38990084aa472375b2766519465769a181a253675713042129340, (packedPaletteRows 19 0x1e082284114088a014c80ae240110468485c092da012c0285805aa02d4050920b4885a41212056890)), (0x32584084a17b53769b86b619465709a15a2753b46913072124380, (packedPaletteRows 17 0x7820ac0115082a8041300894044902e220b0c0b80a5404958414b0045405a48212214890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x36805479b68845157b8ab695910a484a362b120122023136450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94578373a3048a2768591465107936263817a6a015242125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26708104546b3485a4863286ab759761a7532a169a12073132540, (packedPaletteRows 13 0x178402c045c900621170c0b8225c10960496c2056014280ad2100904)) [(0x1544920a77b83245a68b619823b056748b71856a3a23031681720, (packedPaletteRows 17 0x178025a102d022e804928049011448262113048a8125c04918108c0205804a90254056920)), (0x57a0830574682415ab269b63b8917a698268397ab913052123750, (packedPaletteRows 16 0x5c043d081a810711088600c090a0248d0046102302118048a4044902242012088902))] [exclude, exclude, exclude, exclude, color 0x874954805b129629126b952606574837189b5a0313071678320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x472a6a8b5230569285489b7628035ba69b84565114a31031420, color 0x21770493b6935a24a5756a92b46b9735681746b013021451320, exclude, exclude, exclude, color 0x4639a740b7b49719a1226795506748a28651709352031512430, exclude, exclude, exclude, color 0x59a24546374b583b7b8a982110a8472b471a978012053132450, exclude, exclude, exclude, color 0x876530934271b3489567a548b08357163875409216021456320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6478057a46352578b19859651780941aa23468b2a12023136450, (packedPaletteRows 15 0x5f002f4017808bc024d022a804130079403c80a6091504218092340118406c02)) [(0x3b407a068452346983925656a181576a88a269717813042125340, (packedPaletteRows 21 0x17c003c015d402e840b408ba0154c02a281511098480c09260292c2046045ac0294056920b4885a42012096902)), (0x95aa886404526364ba72b6b561707541813247853013032125460, (packedPaletteRows 22 0x278013a009c804e082702138089c024e00a2a015280a9205480a2241110878485c12060256c20a6045300ad4056910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795690a5b43308798263a3874a861584690274561611212024530, (packedPaletteRows 18 0x1f40178807c103e021f00935004a044d009a50170c0a8481c12160495014a8092b082d8116a40)) [(0x695734b559610893b28304873876a87065b26459ab11212027530, (packedPaletteRows 14 0x1b040d8104a804d080e810f3007901245012240910848820c12298412a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x24a179a8b97904236755a6428a507648a845998011323531720, exclude, exclude, exclude, color 0x543838aab7ab32675170679a686075488b57ab4011232621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x975534872a961835349ba25818b9789a4b7162490603012412350, (packedPaletteRows 17 0x178027a105c809a2815110488434301a090d044b82144092a024ac20560452a02d4806a02)) [(0x817532584a961735946aa2b875a64ba873b267840603012412350, (packedPaletteRows 16 0x8e004e082301134201a040d00a6240d0c068224c092a024ec2096044b00a55016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x187229753aa4ba9b30ba7785b9458994ab57265302151012430, color 0x841528640274936a59b1567295a8945394a6879106323031a20, color 0x43a8583a1574b7b8a9236a7b1256476175ba409201013473520, exclude, exclude, exclude, color 0x755386498174538959b6849876a9671a7693406203012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb529a04b754238911873a78b465807ab93487ab26913052124350, (packedPaletteRows 12 0xbe002d4002601328039013c302a1203024261032a00d480ca02)) [(0x09a8234ab4713b86a96b780a4b727908b6b837a45613216024310, (packedPaletteRows 13 0x134089a0144a00e240d102186014091a024ac20560122a0154804a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2185a538b936b9a95ab9146560a48b739128aa4013262061350, exclude, color 0x675a3a63a87b9593280964659873a5129538a24011272051360, exclude, color 0x3a590677487962ab3804169592a076487653956113254024310, exclude, exclude, exclude, exclude, color 0x853297414570ba93b0957b424a0592a7b9384562131a7024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9361a849a365403962a5b447b180567482854a617b01232821a30, (packedPaletteRows 16 0x9e000e802704138089c024e008e810b24088902c302e120b048b80a5c04998114a40)) [(0x2ba8972034a98635a79546634a105674816849a75011032782930, (packedPaletteRows 17 0x17c002c401600aea0174206a045d0086404f10898604c112a0486c0866014aa02d4816a02)), (0x43120684a76987345b7a15834950576487698514ba22031512730, (packedPaletteRows 14 0x27080d500a9404c900a404d1206884044126181509098220b08198052a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09714a8bb3a28605457a5682a69397a60652394b5614125023410, (packedPaletteRows 14 0x2f10134206a010ca00e2095102b8603c240a088701478093b021d8050a40)) [(0x53806a94b276482945835129a7510876997b531a7b14023163420, (packedPaletteRows 18 0x17100b8042a0404c02e5013202a8a054412e181109068243410a20250c08760152a029480ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x823a37869106575059812657570986a6874239b414123023410, exclude, exclude, exclude, exclude, exclude, color 0x58168a3929ba74637959b356623058849375670014127523410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x10963357264407b5a970a58a769980576a7658395423121816320, (packedPaletteRows 13 0x38201c015d082a404712048242411120857024b6045b00ad5016a02)) [(0x681394305b6749b8651394a4985056847974b1652022021571630, (packedPaletteRows 15 0x56022e84154088a011ca00e4817120a8840c241e0917024a6103b00a9500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x73a2889609b65722b0398b72506847169b358a4411413053620, exclude, exclude, exclude, color 0x2a635164907a853b06579ba55794ba35687b484013212726310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06351b56a64347057298b948478398576b02b9859811232021630 (packedPaletteRows 12 0xac40350812810d402a9400c440621070c0a848534029840ec08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x02651934377063a8689a572548987250a785665141326024130, exclude, color 0x8b204258439263791196b6a891065748978b454711023638720, exclude, exclude, exclude, color 0x2859763470645a4b80a579b5a2170a584a283853121230134b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x134403986599a82675a214b98437065488a217495871032a21730, (packedPaletteRows 13 0x3808ba0404c01a5017108686034242e0913044a80a5b40198416c02)) [(0x2a9b08377363b4167541a59452a5068476a1247b8752031412630, (packedPaletteRows 12 0x2c0855081a8041300b9404c420e090d042868033082d8112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0856747898661751a35326a7890547a35641875243021a13420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43b59086603749a275861bb793819a5802814b697a14232021430, (packedPaletteRows 10 0x13041542099802c80a62411090b8245b0815810ac02)) [(0x27b06059416785b7843916a823494a25853a87948a13026423510, (packedPaletteRows 11 0x16009aa00f408590134481a204304898122b402d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb0327405059644ab873a6a98b16158706b37984123214713520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x652724b483849787b54a16916a2057648198a6b7ab01023931520, (packedPaletteRows 11 0x1e101b040b402b9400c80a22417090382124048d8406c02)) [(0x1369842b553b2a68a54a1974298057648a951643b701023831520, (packedPaletteRows 11 0x16200701074207a044c902a405110248483c12098112c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a897a0498136574052718456507485846237a9133612762310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0427a3b6ba934a781675529469345750648842b79812031512b30 (packedPaletteRows 14 0x34017880aa8035022e5011202a89054442a211510488811c3016120b012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x8b209ba3a66453965214b43a28506748a48177b152031812530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18a923a8745907424a796508b7507685938945675623121013420 (packedPaletteRows 12 0x1c100e00928415280a9201c80ae21130c068484c12120487012) [exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0a4b389b13547b86756a44567509a83ab768967213012812340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x29a734a08965682465b39a7a28905674818697a44013021513620 (packedPaletteRows 13 0x5880bc083d020e601711038841c4096181709058240c10ae0283012) [exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x1a4239852790a6a059679246306b9a4a9753856834121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x186053a45b7a9693762547796b54a01b8381b7460623012412350 (packedPaletteRows 10 0x2f08038088a1045021624170c028481c10920485012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6508209757476312a9454a813284984a517753469313026168520,
    color 0x728a2053a7693574396865a95486148a748179620613012412350,
    share 0x945839a065982367a3287a5164540b159275a1940b13062124360 (packedPaletteRows 0 0x0),
    color 0xa35a324678996083176575247956507488197a424902131812630,
    color 0x42639065a9858a765435a72a71907826176893148413024123650,
    color 0x785a13969179a382a54706a614834769829438756505212024310,
    color 0x94a04a6955263426a885766375878014a37541920913032127460,
    color 0x3a877a78609361a295408a5614a93056724593766514212024310,
    color 0x3a83694759470326750549798a550764862581a7a811232021630,
    color 0x6083a957aa98563a5645721894791047874832190623012412350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_1156 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 1156] treecertify1104_1156 (by decide +kernel)

private def treecertify1104_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7180430863b7ab6528634564ba6284529a3b72349217021517360, (packedPaletteRows 22 0x1f01034204a0254902a281710858485410a20490c8096104b02218092a8095205a5029210090494602a2125090a824)) [(0x746800a92b3712358b583564692ba93b8564736ba817021517320, (packedPaletteRows 22 0x13800f8084a044d0122404110498424c1126049301466403308258108b00b540229009281492044845241110908824)), (0x094872307639123abb5a4564692b44ab95637345ab17021517320, (packedPaletteRows 23 0x46800300934206a0444c022501124089012c44199010c2086044301195010940549042422120848c084424212210890824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025b84176a793685378b7684658640371aa499b123052124350, exclude, exclude, color 0x057a63184ab84a4a86b5829176826059ba92565134213023410, exclude, exclude, exclude, color 0x2a189074b869856746b896a74b039514763ba76172032432180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b47840861a329a617564694b7028a3b979b870213021a14360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38b79073613b95847b4a8198a86b32469b7425675601261021430, (packedPaletteRows 19 0x1e082b0111404490104502a211304898211409298414b00a540529009404a94074842a30150914842)) [(0x3789405a81a76a3b4b743163ab3872b758a426575601251021430, (packedPaletteRows 22 0x27401330089404c90264041140686044241a090d04428124b20218412c0845801280a5281292054844a30250912842)), (0x38ba764b71680547aba4318b98a5b25a487425675601261021430, (packedPaletteRows 24 0x3e001e800f10078403c043d20228413408a90104501a210d10498241409259012c2095804aa0254804a0294a04a48151812842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x25b378053a601895a42364b496ab8ba9b842a9a151312027830, exclude, exclude, exclude, exclude, color 0x2739a9617483048a846b6a693748a9675b79865011232021430, color 0x3a4650787b109854a54862614ab86a2458a1392112723036570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23487109b87669a814655a429387b056437a6b717b12032132680, (packedPaletteRows 17 0xb810ba404d0206210b090b8422c04918100b0055402a901540549105460422415090a842)) [(0x0a968837157bb215a35947089a24874a60924a755611325024130, (packedPaletteRows 19 0x5e102a840d30069203480ae281112088822424260917044b8214b202d8106b00b5402280ad2206908))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x3271548a486931893029368357ba69287928456011674024130, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x097b6431a378498b6a406794ab2ab90732a6b65118293023140, exclude, exclude, color 0x65b9048752113678465968796408945b32598a8211032432160, exclude, exclude, exclude, exclude, color 0x183830ba9029432b75791b925895867b7625865441631021430, exclude, color 0x16a883439a7702a557b0761ba2730b68246b565421931021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a34087475885a251637056a972665893074168b634121014320, (packedPaletteRows 18 0xb80134809a10344122090f012a64053082d8114c04b5805aa021241691084845a412d1216884)) [(0x172346074758b5829a3b09a626957ab69305456b8534121014320, (packedPaletteRows 19 0xe081e840f40439805c901a280d12028845c302a1097048a8222c04a18410c08860242a01d120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4a830098279572a6734562a978865349a79547b131021651320, exclude, exclude, exclude, color 0x1253427479865825a36967689b80653794968b8034121014320, exclude, exclude, color 0x38a9048967327b4ab4372686817a1569a8705b7412312016430, exclude, color 0x89b0047a45436b5a9736167318167ab249465a9312025157430, exclude, exclude, color 0x268005364373a45a9181378862974a2856465ba712021516430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a396478541b43aa78908537398297a641426575601625021430, (packedPaletteRows 23 0xe020a8091280b9205c501a24011106884443022108f048b8214c05159016c2036045ac0255012a02b4905a442d2116890)) [(0x1837a358a7b465982b6a047698463b94158426755601232024130, (packedPaletteRows 17 0x3a001c104e022a901142008885c412a1815090a8425c050d9012a8095015a48152112890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2386437895275936a980764b165854a67846595102139014230, exclude, exclude, color 0x3849017932a78ab29728a9a7360a64796879b56411362024130, exclude, color 0x53a007328a637457a5962874568963459658ab9112012812370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03481b97978b7684a3b51a036932874109b459b85621525021430, (packedPaletteRows 15 0x5e402a840d4082a022480aa240d10898604c241e085502446105aa025220e890)) [(0x1a439b069ab875948354085168a472850ba254875621321021430, (packedPaletteRows 20 0xbc804d202a840d40839801ca01e480f140b8885c421e181309098425b201d8094a8095011a481d208e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86771b2833926a92826ba456034a18b99ba415a013042147360, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x29750636537367bab298a194653b49171982b74014042125360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a77a13824636408b86a409a853490865476b9785412132072630, (packedPaletteRows 17 0x13c009c105d082a811540419800c480621070c028485c0912024ec205604529029404a908)) [(0x9531b307a692469bb6258245459b7086547675a97a11032421630, (packedPaletteRows 19 0x4e08230215480ba1054a00e2811110388444240a085702488091b02016010a4085014250212410908))] [exclude, color 0x62518809b5427383786a7b375906754879b6250411092421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7399054245436871657621b58b316547b47958a012032162930, exclude, exclude, exclude, exclude, color 0x42756099533284b5ab2a8341b68708564765989711062471530, color 0x6b371894954089b57203b8a6b508574675b69a9312182062430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062a44383852a706857675b9378185a7490976585611932021430, (packedPaletteRows 19 0x5e021a810d404a9404c8092241710838605c120a0844c20b6025ac02d4808a0234a05a48252116904)) [(0x0849a18b4973264b6b2520b967873b650a8a729b5613741021340, (packedPaletteRows 15 0x452022841330039201c302a084f024280a5404918110b0055202a80952412908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4278093b37625a89ba456a6b8435ab87359747a011021451320, exclude, color 0x2947538a7b30a75685949ab88a3594b7b739556011b41041320, exclude, color 0x032a5a38b4b7648a657764b59780345663ba4b4211021651320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b9a5174648870246b0893921854085ba977a2455613213023410, (packedPaletteRows 12 0xbe005d022a600d2806848342126091104228125a809d240e908)) [(0x349651747a8a90b45808a382795208596a79a2855613213023410, (packedPaletteRows 22 0x2f0409480ba1025011a600d280a9203480ae2403108a8241409260252c20b6045b011d6014a0274905a442d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x01235872496408479796893815a95730b768256415312032410, exclude, color 0x31885769476b42475a372615405869b7b947556013213023410, exclude, color 0x2b4a6518a75486a1073731b63a56b47859876670132b2023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2317365a978b5983486a5a42875ba18473694b170602012412350, (packedPaletteRows 15 0x5e102a900d300a94034501a21170c0584854212e089301296405b08058106a02)) [(0x1924928a8358ba3273690a56b48653a9684653985604121014320, (packedPaletteRows 14 0x704038027a104d0212500d202789014421e048ec8026043aa01d480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1a79658294208937a3846582764857693975865034121014320, exclude, exclude, exclude, color 0x138a4883a5437762a0761a2658974a525b46a65201531021430, exclude, exclude, color 0x39a509723658739946526454a761463a813a760172012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7523804957a2a683b38764a8465804961a716792a913052124350, (packedPaletteRows 17 0xf840bc104d202e840130099405c481a2213090b8120c04ad9004c20b6025aa02d4810a02)) [(0x283b05a6a5314678a6737b62465074b135a387919512042142360, (packedPaletteRows 15 0x450822811140459805ca02e4817202588804411e1212c8096104b01255010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x21a6b878533a1894b54a64653096a85b96578a5013212026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138648772650b923a3b54b2a568b5a3476997b655604121014320, (packedPaletteRows 14 0x704038027a40150222601112088823c24020884c8086104b02218092a40)) [(0x13a6973827ab8729a36b4b278a504b53a899b83a5604121014320, (packedPaletteRows 16 0x1c100e008a810d300694034901a404f120788224242e090104426402b0815500aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x14a7953826389a7568b62745046a573995b6756203121014320, exclude, exclude, exclude, exclude, color 0x16a50973ab573693b97964a7b2934b678274b60241021421350, exclude, color 0x847a299b280153798b55687237b6a859a3b9765105621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb136508426787169a82a789874530951476769b45912032432180, (packedPaletteRows 14 0x2f8017a004c405e042f0117804aa1004c0262107044a8121b0215500aa02)) [(0x5a4ba0789759386143368a78542601527a91b9a72712023635180, (packedPaletteRows 16 0x5c082e00a2901540809805ca02e480320298a0342126090902438092320218108c04))] [exclude, color 0x2b75089a2b8231670644b87a64397058397baa8634121014320, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x68820714b620958b547857a64356742b9357659312131036280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b38576275a9783a6904a9a27b648936b5769b585604121014320 (packedPaletteRows 19 0x5f000704038022a405d082a811130099203c480a1809084982404051a0246c80a6101302218092a02) [exclude, color 0x863527a59644586045736785179463a872486b9101232037150, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x96b5a71394567b7450145465397239a4684363a201231021750, exclude, color 0x297557848697456b6426a38443815a9031459a9102132032560, exclude, color 0x39a70872b55b3957a2a784ba518397b4813ab60142012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82303051a569674365787128b4892579628b4456a921031471530, (packedPaletteRows 11 0x5e020a841740899201c4226181704898213c04a99006c08)) [(0x87a52579b5447603a684049113ba93091a8b5658b213232081740, (packedPaletteRows 12 0x9c4046021e900f4201a043d0126500512048243404998412c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x539312b57481a9b8a2758ba483a8597b1445680012032742130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x763830a1879983a5b7ba952986701946a28427565641235021430, (packedPaletteRows 14 0x1f020f8046a100ca022405711038840c24020893042080a5c04958406c08)) [(0x86b239a7a35b0915869078a375807981a2642765561123b024130, (packedPaletteRows 12 0x4c0135201a810920238a03c302e084901246402b08118108c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x12709a4b8a1a2570b5335a677469501a69a2456431962024130, color 0x2a80479853154379870a2a31b819a0b55b4a965492312012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2635087897065a4b899a64b4a19395a681015438a612132032570, (packedPaletteRows 12 0x7c20160412840d40848905c421e180f04848124c049d8406c08)) [(0x07b534724a768b8956b20a4a39565a130b4164359312132054670, (packedPaletteRows 16 0x8c103d201e840f4086a0254902a2817110286034212a0851024b8094b08218110c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x98743a136785a982b54a53b4704a59186245748011032592130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29868b1a7a3b0649b707a51a367306b49a175a485641238031420, (packedPaletteRows 12 0x2c4016080b01134804a104d021a405114088905c24219010c20)) [(0x18a39a2582350b657870b6b842907b64a354b98a5643121014320, (packedPaletteRows 14 0x704038026a1045010e501312078884c411e120901226404b08298112c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x395a70817a6257a9498681b5a46586984a7b836a0621021421350 (packedPaletteRows 12 0x3c801e200f0807820bc014d022e4049120788414120a084d014) [reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x2a883569a407293a770483586a90765a4168956142531014230, color 0x0784162b835b4ba75270839b71a860395647365142612032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x761890a21a9ba62485965478ab9098471a3437563621025457120 (packedPaletteRows 9 0x178406a4035012e481112098885c302e0897042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x426307584991453a90287b6779b4206517b8965832638012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b7432528760789367a0894986283a046959a3575654121014320 (packedPaletteRows 9 0x38022a405d022e8093202389054442a1211024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04158792a7a805b3a49218a9861386a9470643975612362032410 (packedPaletteRows 8 0xbc105d081e481112078603c121a0857024) [reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x39047085386627392679a5128a65147561a895469812032145730,
    color 0x4371869197a523749783a8033a9582489a1248a96501626021430,
    color 0x7460478938529361362152a7654085967a1a57868a13042125340,
    color 0x681a4733158a34977295898936595706841245675601262021430,
    color 0x43093a85824257196586479287a6750184974561a019023163520,
    color 0x897332598348a21a6846052756954a96738a19576504121014320,
    color 0xa89406a57236146a9872563567950493718495a18713032125460,
    color 0x6203751a67a538375a1587a6859807932642984a9841021421350,
    color 0xa8609837a356749a540759793a842981076247985611235021430,
    color 0x78a743546039821a83890a6472540398a6791a745626121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 1282] treecertify1104_1282 (by decide +kernel)

private def treecertify1104_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x39ba54096a3b18652891a56426589048367764bab212021814350, (packedPaletteRows 23 0x1e800f20078209a403d009e404910878812c241e084ec8076103b0201600aa8075203a501d240e908746052211d0912824)) [(0x4a310398b65a65b47974b5647285a0832672b7a38a11024621350, (packedPaletteRows 23 0x5e2026840f4082a011cc006500712078845c242e108d04868214c090d8404c0805802a9025280e92094844221210890824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x278134088a973709295a3646927443a853928a6011525451370, exclude, exclude, color 0x63a038949265495a451b564285ab0387b4a32ab112026816350, exclude, exclude, exclude, color 0x0784231a438a9097a526759b788ba720a978b65134513023410, exclude, exclude, color 0x093a592274918736421aa86a593a50795734a64716261015320, exclude, color 0x7156048263aa9549ba5749ba52038476a9b68b2312021416350, exclude, color 0x4757809a9b525816835642ba4908364793874ba312021417350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184720562ab839ab7b36a673975384657a87b9625602151012430, (packedPaletteRows 19 0xe080700514209a0455008e48011404842241112049501246401b08118052a40b5015a501520528c0)) [(0x37849b47829a07534a149265653a897a81a628975602131012430, (packedPaletteRows 26 0x2f20078807a103d022e6011280490104502e2417110b8845c40a2120d048b6405b08158114c02b5405a902d404a90844815a301d0916842))] [exclude, exclude, exclude, exclude, exclude, color 0x7ab10396a8b0258445853b864a25765328b9a96140123423710, exclude, exclude, exclude, exclude, color 0x497a7395102854654a897b1a872a9718274a556301325021430, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0714a89323a547085784a29369a5946a2497565185312012430, exclude, exclude, exclude, exclude, color 0x37b47018a958a4924a573291b5a47b84a239b65105213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24867193505a8439ab9a65ab4947b8b892675671052710218a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21395378896b407a3b860845a67585467745a9b66a10232425130, (packedPaletteRows 19 0x1600869017420aa040d00a6481712038844421120912c8036045aa0014816910b4844a30251216842)) [(0x0891a372b43993685456a5072869a760b62a85495614135012430, (packedPaletteRows 24 0xbc404520228405408b9400c80aa2207108b86054241e089501468095b0209804eb0045405a902d404e94074843a408d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x0983a82759a24906a1b71a82673543853485b65176261013420, exclude, exclude, exclude, exclude, exclude, color 0x34789ba745325091ab8084b962385876285b760110324124530, exclude, exclude, exclude, color 0x374405a62a9975a9608431629a546797381468a210123673520, exclude, exclude, exclude, color 0x0947923a8a81066871a273568784967219a4856415352012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b36438227a58a49459b9a03721a51940aba4b955615213013420, (packedPaletteRows 20 0xbe005d201e810d300694034901a404f108388144301e0911044764042c01d5010920848842421d120e884)) [(0x018376b823544607b497a9368239575986096b585614251013420, (packedPaletteRows 19 0x5604068405280390154441a2115090b8123c052a0250c8086105302296014a80a4905a44092106884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x0197538a759640aa486825693a27a8594629a56214316012430, exclude, exclude, exclude, exclude, exclude, color 0x8b31a4695a20476b83908a298560b89a4689b56215253013420, color 0x0379382259a6784191a0662ab5b940a3a846956415251013420, exclude, exclude, exclude, exclude, color 0x95377655a7b608484a30816a369242856764510210321827430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21894038476a831b3a95a5b9b14976384793b4685607212024310, (packedPaletteRows 21 0x5820bc04160086901740899203c808222110c0882434091a028f0128640530821810ea80b50152482d220a890)) [(0x1483a82b9ba8a943b4560594791a5258a639251b5603616012340, (packedPaletteRows 24 0x7c045d0812811114008883c4222204508478245410ae048501476403b0821810ec0275803aa01d404e920248812421d204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7295430923a871961a8564672a06479a13764a8135021645320, exclude, exclude, exclude, exclude, color 0x24358598197947245063b697abb56437b64597a102123063510, exclude, exclude, exclude, color 0x205674b36b95458a93705694388739a1756389a101242827140, color 0x281a5972559634367a9847694a1687387691260043012412350, color 0x2a3975047928563ab62048696ba165873647558103214714320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x534a06399753874a29870a184657819a51275839b610242125340, (packedPaletteRows 21 0x134803a1034c022481520268a034481a220d102780a2320258416c02b5805aa02d4046920a4885a409d1216884)) [(0x0548ba93658a704392381ab9465381ba72379185b610242125340, (packedPaletteRows 18 0x3021342069403c901e2815108a88134301a120d084981223201d804eb0055405a809d240a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4820725359708646b58a936869568794364579a110213413520, color 0x0678273b259ab6484755907b1a8063431a85665314215013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97216a45b9a430b8658108243b68a56472ab89568010132462530, (packedPaletteRows 27 0x3f002740138409c104e0427010f4807a101d021e8057280190154482a2207108b848241212084ac20a6013ac01d480ea0234a03a48112108902)) [(0x2136534b9a7570ab4a788094b8913a85b79b154a0610232421530, (packedPaletteRows 18 0xb04178082c0134c01a500d24069013c4096181109048123c04a18116c02b5804a809d2808908))] [exclude, exclude, color 0x4a5638ab2810b5a3867047613456472a7548697210312462530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a30049b87435296857569728ba548b77b981a48913021451320, (packedPaletteRows 20 0x6c105d201a840f40239401c80aa1089048782134092a028b012a610330219804ca4065012248112116902)) [(0x29537406a7b189b463b957b968a0482767a285348613025425310, (packedPaletteRows 18 0xb01134809a011ca0064803140489024422a108304878215b08298040b0075205280ad2814902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x65107a84460863a72972581984579a736a92849120313235610, color 0x721839a385059844a75a794637527a948576960160321421530, exclude, color 0x76934a1279108434517b24699347a656b7924ab012525056310, exclude, exclude, exclude, exclude, exclude, color 0x9a3a26242864a35475614689409367768135487011025951320, exclude, color 0x25a340968b8461a39ab56ba9084267ba2853496113025425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3894517b76a970247a083962a95a04b97ba398455615213023410, (packedPaletteRows 18 0x2f00514808a1045022e8049300188434122a0885024a80a5c04918416c08b58022481d210e902)) [(0x043651873948a0b48a793aa21959a842027a84955615213023410, (packedPaletteRows 18 0x2f0417420698034a01a4805202b8903c24220913024780a5b020d8056b00b5014244212116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08413983a7740a8176a18927b82b6940792a35641329a023410, exclude, color 0x2186578a299a43496a5736a58046a949a327656015312032410, exclude, color 0x86037a1a7455219794313467956470245976a46013262823510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48352673916750a42a7b104bb7639a85649958b60610231421530, (packedPaletteRows 17 0x98088a40450822811340259804c809a24070c0a8423c111e0845024a80a4b20298412a80)) [(0x3755287ba164b03897651069a43b9295647698740610231421530, (packedPaletteRows 20 0x3c403d201e811728059202c8092281112088884442121817090b84254120a0494c8086104302295016a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0276537b413139078a3672b6498985a70a96b5245614512024310, (packedPaletteRows 17 0x17880ba4015082a804d240a90144480e20570c098424c0926028f012a6103b00915016a02)) [(0x26815b7347a473068a399081a45038a7679163855615242021340, (packedPaletteRows 18 0xb04058026a1035022e6009140b8905c442e2053090980a3c04ad9014c2096012aa02d4812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x26938a479065a37590576ab77a92b448a763956113125024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17a698b3b2402398a7934a28ba6b36a89943a6b55604121014320, (packedPaletteRows 16 0x1c100e009e900f4087a0144c00a211110208225c092e028ac8056102b0215500aa40)) [(0x862492b317573a92ba5718a596b04658797b38655603461041320, (packedPaletteRows 21 0x11c008d0046102f0411808aa0414c01e4809202289014421e0901044b8120c04859004c2026045b00a5500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4278a9389213519b8519b8526047587315486a5023471076320, exclude, exclude, color 0x238557ba0364794b874a94384759a88194b5aba101232021530, exclude, exclude, exclude, color 0x698b74a7b9410a24638b8a29024857234a9719a103621713460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x789633914680245745ab0598276b0396725b76835614125023410, (packedPaletteRows 18 0x1f80158108a100ca02a2207108a8485c212e0897024a80a5404a59014c08960152a0294814a02)) [(0x0a9633918648470545b5672a8b97b326892b85635614125023410, (packedPaletteRows 16 0xc0806012a90154202a04550086501114038845c241e049301296403b0209804ea40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x06427b457318a46b23908a78622a10873a57256813545023140, color 0x938aa6539154664b08a1265726489584a9b267b010123523410, exclude, color 0x68ba35a9a9182461438921ab0846572398b56b0512023463510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x167952ab32486a3a560475a245748697b79a84365603121014320 (packedPaletteRows 17 0x178801c100e00ae900d40899804ca01e40510c0882404051d9016c20b6044b008d500aa02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x214b48683ab937aa79489b76017ab87a8631b56306214014320, exclude, exclude, color 0x46b25a257996468a207baa9561316a95347568a104217017420, exclude, color 0x0a34492837985187609a9857834a951795a3865527121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29b56071384846b5a6590847b5489396045465a97a112320216b0, (packedPaletteRows 12 0x2c104d202a8411240a8900c240e0891042a8121b201d840ec08)) [(0x275590739a403657a6984861146388a5470b84956711232021930, (packedPaletteRows 13 0x58203a403d021e8053300a8905c40a21097042b8095b20158408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x473316b5b7502258950786a458087416ab86386122143043250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0976b322938a8b42b985067a16918507931a576b5644213013420, (packedPaletteRows 11 0x5e40268057300a8a05c422a180f04818221c049d9016c20)) [(0x1a5b30943260792a966728746a5987b3089375645624151014320, (packedPaletteRows 16 0x1c100e00aa900f4088a011cc012501120238a04440a2084d01456405b082d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8a7314b3489a7454689a9374271863528a91705100525623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x87a52076902648a3894567172599645703954871b411323031820 (packedPaletteRows 8 0x8c0235202a2415024980a5b08298114c02) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x928b73326985a96a53b86b2ab795861364578600110235a1920, color 0x7842953501a785a488034947a3b5943737456ab120218319520, color 0x3851068a0674ba7499a34489496a806234a872b712123073610, color 0x3551077404689869246a769346a597697452a8a213132027510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x071a1b59798b04624889a3378912a879043b95a75643515023410, (packedPaletteRows 13 0x178806a1054a01a2417090b84214111a048501488090b20098416c02)) [(0x3b898a57601463491727081a237702a56649758a5624538012430, (packedPaletteRows 11 0x1f002a9017420ba043500a6501324088901404a18414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b24479738b10865a942053662987564978365479a10213513420 (packedPaletteRows 9 0x118207a4055081a8105280a8900c1206088b024) [reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b500597328183468967968a4656497ab3756294ab13012412380 (packedPaletteRows 8 0x2c083d2022841740259403c24060883042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6a93127b925250a64507b37a59b387165543b6798010424643120 (packedPaletteRows 11 0x5e201b020d808aa403d022a804330099200c40ae1085048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xba421073583954672b948626ba70876525a7862b7913031621540 (packedPaletteRows 14 0x2f4017840bc022e00aa840b40249800c440620510c098484412260293012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x62372a4453856092a947036798a57746a58763458010121513420,
    color 0x71379288a9463a57a4872506495a8519818a63975606412012340,
    color 0x288749064319567873a8a265654307a98567a3210a11042521340,
    color 0x916823572a4341098a7975a938717856a45276815604632012430,
    color 0x2358026369747192546a389567880456774a9865a911023453120,
    color 0x8743319189675a2a569504a94787453986235497560a212024310,
    color 0x8375a785424053964308464a268697a8532a91675010121627340,
    color 0x7389337a408572a15940a9652899a837614975a85624121014320,
    color 0x54a0842858792691247893267350a948519345a665361a1013420,
    color 0x36a05524a0984787632a98738614896a094a72566517312012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 1284] treecertify1104_1284 (by decide +kernel)

private def treecertify1104_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a37b10436158563b4a78574b4708497236923646715021821350, (packedPaletteRows 19 0x16022a90154049a013c80a2181104888213320258400b0095404a9029241290494604221250914824)) [(0x0a38479b37921a705b21368a258987543a0483a95614251014320, (packedPaletteRows 19 0x5e082e8411280789034441e204d090981234052d9016c04958052900924168c0844252122d0890824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b36aa4197532857a37524650587364a863b798012481061320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b23403a1b9559188a1956448b04863798b43a9215021624350, exclude, color 0x79b5a3593a801426b98a407a4907654824b7a82161312047530, exclude, exclude, exclude, color 0xa49306497a5127367319574b4a5239a6638242b015021615370, exclude, exclude, color 0x7b8302a2a9558319a857484a03798246a27b99b415021417350, exclude, color 0x318a503279b28595b7b98a49497b3a85839ab06712021514320, exclude, color 0x0489712b5236086a95b9aa49856a74b09748a56312581041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x170823796854593b7b39890b4562b4907ab376820462151612350, (packedPaletteRows 22 0x70403802aa015480962807104a881142112091504298094320298414b00254052902d4054940a4905230250912842)) [(0x13b8a64b2973079a4b3a9976456763ab5a29753b5602141012340, (packedPaletteRows 24 0x8d000e0807004d30029404490224041140689034408a120508478125404a19010c2086011280a1281092084814230150910842)), (0x7a99a803143838075b28659645660b74a2341a970b11242721380, (packedPaletteRows 17 0xf8207c0455202e840d40499402c440e088b01296404b08198054a80a520328099240c848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2433701a96b04784a69ba785ab34895a8946365169212023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57627486a259134089a23091ba908546789317546b11253037820, (packedPaletteRows 17 0x99005c043d20268415280890124482a1815090a8425c1219900cc0285803aa0114814848)) [(0x285577091628b312a4a83a479b4076458643a58ba811023437520, (packedPaletteRows 22 0xb010d40259405c901a405714078815c30061213048b82234109a024ac80960102c019500ea02a4883230191212842)), (0x4356096a52692b18379b1347a89075468ba183458912023415620, (packedPaletteRows 21 0x98083a105d0096500d20278904c44022093102a8245c04a98040b0075203a809d280c902b4603a241d090e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x457606287892319382349a8706745835986477a112053456120, exclude, color 0x36b8240752a12498a87408697a64578a461755b015323736120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x235788abab426408b4121035975038467594a3585616261013420, (packedPaletteRows 21 0x58083a405d081e600f280790144482a1815090a8424c122e0492c8096104ac0255012920a48852412d1206884)) [(0x9352ba877a496408b419103587503846759473585616261013420, (packedPaletteRows 20 0x9e001680270107480ba1014c00a5015140a89054442a209510278485c09299010b00a5401248291206884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x087238963a44a59b5942907a781a20789587a56412315012430, exclude, exclude, reject 0, reject 0, reject 0, color 0x3647240ab8a48b789121a73256785649a736856013251013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078b29a8a4267946763b9a2817943a803a98756413216013420, exclude, exclude, color 0x3a8765056794b7314587291985a091487664509213032126430, color 0x044a72867b29704ab7919382358a96408934756316261013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37861048479392752a39b268156a5361989675345602154014320, (packedPaletteRows 22 0x2f02094807a103d01264801110a8825c242a1093048882154052e0256c8086105b00ad6016a80150152482d2044890)) [(0x1359840a6782a7697a93827456406958a29a3856b432151012370, (packedPaletteRows 22 0x704038023a403d0812600d280489024411220550c0a82404051d9016c20b6015ac02d5016a02b49002442d2056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2789437473b653a5805b961bb4587689b543756109212024310, color 0x39b5016827427465a87a893b457a81947438b49102123053720, exclude, exclude, exclude, color 0x677450889a2439792b42876ab504658a56389ba112019516470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4926a190a71bb875783a256853078465983645270614012524310, (packedPaletteRows 22 0x1302134809a1045009a5017140388254302a120708438225c10898416c04b6014ac01d5006a0294905a442d2086902)) [(0x2a7489037a16397563580b585158630a4843516ab614212024370, (packedPaletteRows 19 0x4e400b04058026a1024a026241311098824c409e121104296403b08258092c02a5405a44251212884)), (0x1634907138b5b78a7a4980379248a90b5a52864b5625123023410, (packedPaletteRows 21 0x38801c1035201a840d404aa0124c0125017240a9015c501e0495012b64053080d8056b00950122411d2048884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0851a389a35930ab2675b70649650674862ab7897b11232621a30, (packedPaletteRows 17 0x98088a4045080640571109860241216088b014460122c0114808a0244a04248112208902)) [(0x4251a829748087453675690a97a507648a384695b011323631420, (packedPaletteRows 16 0x2a405500824803202889054409a1216c20b60152c02d4816a0224a05a482d2216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7349a26684863495b79295ba3765474527b1810011012572630, exclude, exclude, color 0x4255b0979384a873592b4a3706754819482b7ba311012782530, exclude, exclude, color 0x03858467167046a477239a9b49a85053a419897212513053420, color 0x8950a2453298756b963484ba086547a438b61b9112023631520, exclude, color 0x03683b48a9a450b97481675b59586042571685a716232021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a60138b692574a98b6577b6a9508b4636159840712021451320, (packedPaletteRows 18 0xb08098089a101d00ae5007202a88214300e0855024a80a5308258094c0235801a500d2406904)) [(0x49a703895462315715bab782ba720b836693b4a50611024524310, (packedPaletteRows 18 0x2690134209a0235008e600f202b8883440961085042a80a5b081d8090b0035205a80a12410902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x03789642434259839577a6945073866587314a8112021657320, color 0x0236a29978936356857b781480379676913548b411025451320, exclude, color 0x438ab9074837a95ba85a2b2098b537572348b06111024524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x235b3948649047897618b7a75709358464a875635611252023410, (packedPaletteRows 18 0x2f40058202c011d201a5017240b9010450262213102a8245b082d8094c02a5015a44012094902)) [(0x03a18749465840b57aa9376252785a640934a6755611263023410, (packedPaletteRows 18 0x2f0407480ba104d009e6011140b890441222084502456105b012d8050b0085015a442d2096902))] [exclude, exclude, exclude, color 0x59b0645a72380b878142378709561b143785660216234134520, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3278b067a9048a4b76598b9529b780984256756411313032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29876b398a0471ab43807a350ab879743986a56411262023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x419687a82742750a9a84a091b5803589467367985612321031420, (packedPaletteRows 15 0x27002f010d300694034900e404f120b82454052a0256c80a6105b012d5016a40)) [(0x37b920759861785ba894b68a8a620167a5965b924512313032780, (packedPaletteRows 18 0xf040f4206a014cc0165001140a890044406180b09028420c122e0288c80b6102301095008a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x465124279a90865a8498a51793318a693a94656018235031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a47097358345a98975a0816578760a996a8756113232021430, exclude, color 0x4327b5a9784028947029795b609453b137b9856112538031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2984a85a1581539b73a60ba4b463b9a86693b7855601212024310, (packedPaletteRows 13 0x58202c013d081a8049300490144440e108f02476403aa01d4812a02)) [(0x243653b9713189ab7ab9047ab17a94356897a45b5606212024310, (packedPaletteRows 18 0xb04178082c01550122804d2806920348086280712038814c241e049101236101b00955010a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24317552089ab8a7997ba4b1a594385368472b9102347032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3279a86159371b06b93a0b64540537986ab649355621412042310, (packedPaletteRows 18 0xa90174202a0144c01e480f140b89044409e090f04248125404a1900ec2076012aa0214810a02)) [(0x0b7896b2136145ab38a9594567695a8b4a32749b9a21012472310, (packedPaletteRows 16 0xbe000680030091300894044808e240d10258483c110e048f01458093b08198086a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x374273948b0a846a8691a6b71679488941a265620137a021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a64087b39b5762468735581104768593685941a912023143620, (packedPaletteRows 15 0x1e009e901342009805c902e281109018425c122e089704236405301298056a80)) [(0x67bb93052362489146837a98a10468759a7948610a12023143620, (packedPaletteRows 17 0xb8805a403d082a805730059405c902a404710258602c242d9016c0456014aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52b996175820574467803a4634b85686735946a013127423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3951b67948713ab9046ab16486a3b79794653b5607212024310, (packedPaletteRows 15 0x16082f0105802aa0144900e24091048860441222084101478095b0821808aa80)) [(0x163a4b989253819ba3725b4560ab83549285347a56014120a2310, (packedPaletteRows 16 0x7c0835201a840d4046a015cc02a480f11028813c2402028ec8076103b01218048a80)), (0x2714837973586ab39609561a765ba8974a4698375604212024310, (packedPaletteRows 15 0x16080b0055402398024a02a405712038820c1202029501216402b012d5016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b856479ba440623736a0597a7816405798378948915123015620, (packedPaletteRows 14 0xb80058802c044d202e84174043a014ca00e204904818121c04a19006c20)) [(0x36452b7127490685b786091886278106b94ab4764a19323031b20, (packedPaletteRows 12 0x3c105500966013240a8814c3026084f014a809132011840ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093817aba714b564a9a80371a256840b7394b6725625153023410, (packedPaletteRows 12 0xbc404d200a809128089012450062407102b84814092a0295012)) [(0x7348b934359a07628710689a50578a93428965375611252024310, (packedPaletteRows 17 0x179007c0435082e6009280a8a05c482e2217104b8810c242a084d024b6405b082d8088c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4b6062284975352978197a94357869403746597103231518620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a959866334708468705b41a980b456a7b76415a7b15232021630 (packedPaletteRows 18 0xf08058202c015520128413300b9011c5026241311098824c408e0917042880a4b0825808ec02) [exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x2b51364a04789a79560937859a2076b494a2bb5314123023a10, color 0x0653a78717684a549940362984a067738452649211a23023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1288a653102a7479613709ba9904375a643a69825645152023410 (packedPaletteRows 11 0xe020a8413404894054441a181704886404308218096c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x492a876b96ab5b23531925a3654890ab3764508102841541620, exclude, exclude, color 0x84907552479a385608bba6495680ba359b4817b112323031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa9b80ba24b5862936327452812b508691a3364577915014314620 (packedPaletteRows 12 0xac4056102b02158086a1004c02e40511403881441222084b024) [reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x3a507974b651738967b28694b998364b834b760125012412350, exclude, color 0x17402983876a53a7b954a492a0b893676a79856236121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2137605456a714a289a40837ba69b306aa3768b15642521013420 (packedPaletteRows 10 0x2f010342078a0344426209308478243c11220493014) [reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x643581470a695a76485032989a618731586297b123425023640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a83b19381517609679084795047368b54a875365654212024310 (packedPaletteRows 13 0x179002c011d202a809730049015c501a2417110b8810c12260293012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x24941756b0926536797089b51a850472b536748a8a12313034610 (packedPaletteRows 13 0x5810bc041600aa808d280990154411e120d084b82454112a048b012) [exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa30540829748267a78693451961674a5918573465a12023163720,
    color 0xa7437a5596a36908289491846544917a5825731a1401262025360,
    color 0xa4709585673284694287631a5876041a939264a80a13052123450,
    color 0x8769135741831705a236a69a848673a9525a38645604212024310,
    color 0x294570653496781a64a4388a90879625132a78569615023123740,
    color 0x84a9624235679a176a35879827a95468041a37565603121013420,
    share 0x47099085782543a5b128b6347b693417553267917a16042126980 (packedPaletteRows 0 0x0),
    color 0x7843981371963aa29756a49a534a89760274a6896501212024310,
    color 0x3806813465197a297497a88a6a0937486726a5836541212023410,
    color 0x96083394880796a16754a74727a94538013846596525121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 1288] treecertify1104_1288 (by decide +kernel)

private def treecertify1104_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x367a420898b20ab751246a7b85685ab4360b59a85613251014320, (packedPaletteRows 21 0x7a003c4035201a804911028844c30261213084881244051d9012c08760222c025281290894824a12250892824)) [(0x034a7258987263905128a4b9a474a5968307843a5616251014320, (packedPaletteRows 23 0x5e020e9017408a94034900a210f102984834121a0856c8096045b011d6016a8035205a50152116904346052212d0894824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8177902423984695a6564b58720486576b3589a313021517320, exclude, exclude, exclude, exclude, exclude, color 0x7962354b94530ab61248758b27a7384585b6464013261015320, exclude, exclude, color 0x73a2b85b3649a712475a58b650768439857ab64014261015320, color 0x1748403b93aa5b928a07597b54329870565675b232141013240, exclude, exclude, color 0x435a968a30385912b04974ab80b45a36a94b656216251014320, exclude, color 0x0a23347483985b079278ab952a795380a785956116254014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b19063b79364829a54a728a75118047637a84560652013513420, (packedPaletteRows 22 0x2f8005808ba405d022e80974027940249026404d140a88834420e0252c8016015ac01d4050940a48442302d0916842)) [(0x28a560479823b39a771495a9562375489179485a6503121014320, (packedPaletteRows 19 0x16402f0811408b92004502e1817048b8225c10a99016c08b6015ac019500ca40650122422d2046842)), (0x2b170a34973849285546928a97b18046738495170652013513420, (packedPaletteRows 22 0x2f8005808ba405d012e8055300792054501a2215104a881342426108701276400b022d6016a80b5015a409d1814848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x2a8790353758562845ba68a47bb4274136ba864102143013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34ba7683897b028b559502b459676439816895432a121420137b0, (packedPaletteRows 18 0xf80018403c0425201a6015280a9200c809a220f10408224b201d600ea4065010244212104842)) [(0x4278996ba367504281380965473085467b1958747a23161019230, (packedPaletteRows 20 0x4c805e008a9005402a9404c4226208b0c0a84854212e0857012b6402b022d6006a8064815a302d1216848)), (0x926643875793a520171048b359808546741b86728a21351024630, (packedPaletteRows 25 0x13a009c204e042f01138022a0425009a5015240a8a05c422a1815048a8225410999016c02b5805aa02d4816940b4885a302d120a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3967248471aa019b2b80389a6308a679a796465113264024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x061a94847598275a5a30278934a809257369869312142013540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9673820943a20486b47a68a2975153497a084a395615216013420, (packedPaletteRows 18 0x2704034046a0154421e1215048b8123c049d9016c08b6025ac02d5014910b4845a410d120a884)) [(0x03a87b92248aa47648130762735954830a67564a5616251013420, (packedPaletteRows 26 0x2f20134043a015cc0224811202a8a05c442e2117104b8814c212a091304498124c052d9014c08b6024ac02d501291094842a412d120a884)), (0x0933924bb74a4796a81a056273575a69043864795615261013420, (packedPaletteRows 20 0xbc405d2026811140229801ca00e4051102b8605c242e108f024780a44048d9016c08b6025ac029220e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4597025a92b3856a166704a824b04765831a8b75ba33121614320, (packedPaletteRows 17 0x9a004c012d201681014047940145022181309098423404ad9010c0896012a422d204e890)) [(0x214703a589349a46456382b856208956aa6987545712013613920, (packedPaletteRows 22 0xb40178081a040d009e500f240b88404410e20510c0b82424092d9008c08b60102c0255016a02b48852422d2056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12754389847892b3a65b2857754369496375b65009121014320, exclude, color 0xa43538652842746b7690a916a3859317495827b1021320158a0, exclude, exclude, color 0x9a4035732276468859b72158b806971a9675306412013513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3579078a158325396ba4b2465b64078a1823b1470a12082147350, (packedPaletteRows 18 0x2740078203c025d011e6013202788454242e1097044a8094b0125805291064824a4095120c884)) [(0x35709a2b6a8587931b257b465b0419a7894238ba7813042142350, (packedPaletteRows 20 0x6c401e012e8093402098034a0224815108686014241a109301276403b00996014a806501324401208c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3812b6754989157a5480265407a864b5945a77a122363038120, color 0x897535714382436a27b8a456a65831368917560014062125340, exclude, color 0x23a949886936b3558b44561045b8397381495a5011262024360, color 0x1245ba785736aa9604945636952b4773b4295970231210153a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258710653b97438a9689750497a58146758929a31403212b430, color 0x54932a7b5084762806a46517a0638b78b1365a6311242085340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3156980a43552739a69846b761408564774916822a12032471530, (packedPaletteRows 18 0xf01174087a0144c0262211108b8242c10aa049301476042b00816016a40b5015a502d2216902)) [(0x76a501463584273985a892b31a808564796718542b12032471530, (packedPaletteRows 20 0x7c103e022700474806a044d00a64043110b8840441121815090482454052a0246c08a60102c0252208908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2766490a2393816584ba9379540865475197210813012572630, exclude, exclude, exclude, color 0x89bb650635a7b571962a37980685477219b6820312032871530, exclude, color 0x794810a859a6263298aa21950a5846358649156412353031420, color 0x396a42940451a685073158a9750648a71453689213213067420, exclude, exclude, color 0x3a67461a3b9203479280915b9a5647549a87bb0012132475630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a3944088572837b7a0b6579ab795a034396ba575622151014320, (packedPaletteRows 14 0x704178041c0145202e8093280292024420e205108428245c092d8108a02)) [(0x0673449a8571a83692b0a58677835b0a623b675a5611252024310, (packedPaletteRows 18 0x2a81072801920244412210910448810c121e048f014b6014ac02d4808a0294a04a42212092902)), (0x1836430bb9327a987aa79578b08ba753949a853b5622151014320, (packedPaletteRows 18 0x704038024a0134c01a5005240690124408a0901044080a2404958116c0445803a90254040940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x92443a7856b90680531867703948ba8675b43ba121672032410, exclude, exclude, exclude, exclude, color 0x612830928bb567857b7928053879a69a56174a9316021751320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5470930a98628484a863126576a28457973a4965b611023523410, (packedPaletteRows 17 0xb8209a403c809e2055090282134091e0256c08b6021b00ad6016a02b4885a42012096902)) [(0x093b43608466545a78951265725b7984647598b3a911023723410, (packedPaletteRows 15 0x5e800300914809a0415012e6011280784814111a0844c08b6025a442d210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0132587374a8994ba09728a59a5728879a34556415213023410, color 0x734823747904ba96b9858620986547985647356116213023410, color 0x348957676aa79b4a31298520a456796932a4556015213023410, color 0xb68345a85952a40931346796b3a458523846ba9011262023510, exclude, color 0x27391066985a88a379758604895726356278956414213023410, exclude, exclude, color 0x9b18605b87564467a392459b0297485659874a7311023423810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7b370828419256a54457b1364780a564b165482b612362031870, (packedPaletteRows 21 0x15a009c2056082b02158087a400d02228093240390104500222130c098244c1126085102486404b0225808ea80)) [(0x2539b07164540a67a96589b7a4384b52970394b77a12131035260, (packedPaletteRows 16 0x2d00161023008b4088a022d00a660171088842441122048cc8076041b01195010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x27a6075b8243856a63467956417b128a8349518012013537260, exclude, exclude, exclude, exclude, exclude, color 0x3b495a8a128098b408226547058b14a6a645b9a612353036120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ab94b8492303b7a1658a67a642378654814a69b6703121014320, (packedPaletteRows 15 0x2e042a809140299802c442e210b09088212c0495900ac0856012aa015480aa02)) [(0x324b8a5597a027931671b48a946468b5997b481a6503521014320, (packedPaletteRows 14 0xf40078022a4015022e5013202a8a03c4422090f014a6045b00a55010a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5a499613981b626024bb81a98b4a594a6b82767303812024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x692305a85741392a2a748946508493671b9a6482a713052164350, (packedPaletteRows 18 0x1b040d810bc01452026811740289401c809e2201104b8810c3006084f012264043012d5016a40)) [(0x798a30732a9164385a2487465603a1789857b291b914062162340, (packedPaletteRows 10 0x1f04134080980549022404b02426405b01158046a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3189752176485a6751b45650a63b788b43a766a023241081320, exclude, exclude, exclude, exclude, exclude, color 0x2419985b2a3ab0887a0b94653579a8b573a4278013142542310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17563378b24029b5a74629847b8497635943b5875606121014320, (packedPaletteRows 20 0x1c100e00ae8093402894034808e2805108884804112a049701498095320158114c04a6011aa00d4814a02)) [(0x18b6a783429b239aa946289b507a458b99345a7b5603121014320, (packedPaletteRows 15 0xe080700514808a0134c01a480d20228845c300e1081044b6403b0111500aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b6287479803946a1ba46536a2b8971863b797a203141012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b9a764452308716810a2875674086a599a157365023521614320 (packedPaletteRows 21 0x17c003c0225202e8117404ba0154c00248132029881242426084f024780a4404a59010c0846025300ad5016a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x95a58683476620647a37983795a148218473574101232025160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4385037b5a490687821956a64937a6481902764a6711232025830 (packedPaletteRows 17 0x178804c1026040e901728099205442261803090b842541226084f024780a2b202d8116c04) [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x0397734a52731268a65457a914a09657625a9a8911032524130, color 0x56b407a49373825273187684ab0ab926855468b123041561230, color 0x69523632b4857067b08194769b08596497546a4114232071530, color 0x4b5057a264906277369817911654ba903a645ba211323035420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18240585716a18267a646847b947a365839a7425b033012524310 (packedPaletteRows 15 0xe021a81134048a0104c002208b0c098425412260893024980a5b202d8092c02) [exclude, exclude, color 0x37a9832a9702b178906b6760354987418675356544151013420, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, color 0x0723865364956839717952248067959b48756a9411023523410, exclude, exclude, exclude, exclude, color 0x89940773368b67b1a632570ab8627921469a8a5143021821430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b5147792960487ba8265793a836574032845b79612132035410, (packedPaletteRows 13 0x78026a0455012e2203108a8825c242a1095044a8125c05158106c04)) [(0x2685167954a60789b048354980438697573a4529a712132035610, (packedPaletteRows 13 0x58109a403500ae220310848605c240e091701478095b022d8090c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1a7b358a71b260976b8145436970587283a6450643212b24310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2983a756951623168954b728a0347895a4a159866043021b14320 (packedPaletteRows 14 0xb10178087a404d021e5007202b88404411e180f09058242b201d8114c02) [exclude, color 0x38a247361089a6509a8b29877054a6984756356147213013420, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x284891a535268697a125629a043a698537546a7104031631420, color 0x0aa387947985124180a9137a3a5067527984365461652023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x460720873241256a5a95368ba97b657938a36547a814021319420 (packedPaletteRows 13 0x138104c023d201a811740428845c412e1091048b8225c092e0293012) [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b4a7255973250681684066829798b357a187b950703121614320 (packedPaletteRows 13 0x78025a405d022a804930049402480aa20450c0a8214c09260295012) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a48372b93610b989a83057b505b4a68964958a75615213013420 (packedPaletteRows 11 0x16200b040d402494024900e205709078240c1106084d012) [exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, color 0x5082944b73902a18b6745637b895641693b859a623121514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x79820495a35462ba6817263574068ba7513a6789a912031731420 (packedPaletteRows 9 0x178209a04250102600b280684824210e0889024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7403308428567219a689512596858a93416564379a12047175320,
    color 0x25a407892758032a6179544a8974a8950189745a5633121014320,
    color 0x8240068345a673982aa91764553a791849547a287813062124360,
    color 0x7a9552087243186a1695289a503486957695347aa043021614320,
    color 0x63960488794795635a123857a408961572547a89a212032154630,
    color 0x4aa8057732406816918a64827870a635439154a65023521614320,
    color 0x564a0577628534899285a39167489316a37286916014032127450,
    color 0x548907a2413798619785a6852307a965448137560523021614320,
    color 0xa20367985387921a8026257469768403561987545645191014320,
    color 0x907a486971382561548aa84673980465747139a60523021614320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 1312] treecertify1104_1312 (by decide +kernel)

private def treecertify1104_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0b4172853932439a477ab60a8579b49a507a89755612152012430, (packedPaletteRows 15 0x5f002e9017404ba010c809a220d090382434050d9010b00b5405290212816848)) [(0x317b205494823904a78a776a29538a8256069a855641351012430, (packedPaletteRows 18 0x2f40034206a015cc02e501724069014c3026088f014b6805b201d8110a80a4a05a422d1816848)), (0x21587037a489290b476abb8a39825a65b897b49a5641251013420, (packedPaletteRows 12 0x4a400d080e81132408901344802220110436802b200d6016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96140083a23475869795b783482787952456457162031214630, exclude, exclude, color 0x523014687ab6a8537b656a43ba9450677981b80142032421530, exclude, exclude, color 0x976230b56458087438a3a9b3a279b96a2746541152141026530, exclude, color 0x2603673048a504a8b9b55b6546b7615085ba3a9131242821340, exclude, exclude, color 0x329676387b8aab346557418a97ab4680871a9b5012132012630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83a0a82547375284656b9748699506475b4760b121031231580, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4876205433867196b731bba2a95282b758692b855601351012430, (packedPaletteRows 16 0x4d002620130415808aa044d009a404111098815412299014c20760442a02d2412908)) [(0x07a84382bab3742056715278b256a94a6b01b64856136a3013420, (packedPaletteRows 19 0x3d021e808f40219014c4112180509098425c1226049301486804b2025840ac08958022a0152410908)), (0x079973824a23642096485298ba16886a49714a765613a13013420, (packedPaletteRows 14 0x2f010f4807a103d02264057108b8245b40159016c20560442c015500a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43197027b758484a28b6b52a958b84ab57a5956103913013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02147439384a98065a865a967168a7407968a56123723023410, color 0x21b630a5873976a6875644a6b902853797b4878341021421360, exclude, color 0x4173053b285669926ab83a98253a9b866b97a56801251013420, color 0x2054871034b83679646a7a87b54a658b3865496101252321470, color 0x43735878491695621b036a956889437b9687456201251013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a537047a78b2658a4982b959361093645a819575613218013420, (packedPaletteRows 17 0x15c004a1055022a80472806920045002220f09078423410ae0288d00b64022c02d2416904)) [(0x043a76523287579a41984896b989460385a3a4765621521013420, (packedPaletteRows 18 0x2b4003420ba0434c02a500d12068844c211e0896d00b6405b082d8096b0085405a482d2096884)), (0x26587349578320a7b4982b05ab8104ba85991ba55613213013420, (packedPaletteRows 14 0x1aa00d4806a1035021a808d40289013c241e1093042a61022c02d2094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08798352462a3720b4ba287a3ba578404176556113656013420, exclude, exclude, exclude, exclude, color 0x43157967a9b3b878a4205b9180234a97a82b465123616023410, color 0x438a597386a92804912a6537960a68175946557132172026830, color 0x08543876342a67099745a957a39174801694556212315012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91364304848778a692675b95859b30675485a914ab12032521730, (packedPaletteRows 14 0x1f08138202a100d021a500d20248483c10ae028ec2005805290292414908)) [(0x8633bb02a2a69a875a689713159340756484596b5912052182630, (packedPaletteRows 19 0x46022ea00940239202480ae2417110b8845c411220530c078480c1226089502446801b0801600e940)), (0x3246b4630b9aa83957a81974895a1075648168b45012052182630, (packedPaletteRows 16 0x3c101e020aa005480498034a01221170c0b84854112a0853014a61023021d480c920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7384a0292473868976649a59340657489a67554112032182730, exclude, exclude, exclude, exclude, exclude, color 0x032834b667b174038915a28b5a768970765a856421531012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017a8652329539484677945381796407853437abb912512082610, (packedPaletteRows 16 0xad0034c02a5015240490134501a2053024b6805308298114c04b5805a482d2116904)) [(0x74328527bb87130ab1389a9a58405963847369a76461261015320, (packedPaletteRows 21 0xf8207c04060112a009480aa10250096600528058882c40ae121708498245409020296c20a6044b01092404908)), (0x12775b048954ab2389509b82b7649a38075639a85634121014320, (packedPaletteRows 15 0x5e400704054808a0435009e500f24069015c482e208d102a82443082d8114c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56789203bb975471890654625793486057567a8324121016320, color 0xa2509837419351461a564948268406576379470321021659320, exclude, exclude, exclude, exclude, exclude, color 0x7265803689a43a6384a94546045837a1374589a112072172360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3960947328371a62ba4b95646b2a78564377ab53b701021415320, (packedPaletteRows 16 0x2c404d202681114049a01244212204b09088224409220290c8066101302155012a40)) [(0x23a63a2586977948241870655749a9543a716835b504121016320, (packedPaletteRows 18 0x2310058083a401d082a6009120a8885440a2121108478214c09260294c8086103b020d5012a40)), (0x0872435bb893159044319a7269287745a809b7485621351012430, (packedPaletteRows 14 0x2f100d408290154440e21170c0a8483c211a090f02476403b08298110a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x542978a697336a1637065a89473645877a8398a204121014320, exclude, color 0x745436b98230976374806ab15808b4172987b56121356012430, color 0x58a7a4635215843827657946374769a37189309102042326150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39863a8372b986946b56462b4742538778b9407101021421360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa83986733b4a0649772b850146510a4583b21753b514262021360, (packedPaletteRows 13 0x13a00ac203e082290114088a014ca026404f02496404b08258090a80)) [(0x528b4053a798739a1893719446590483b1737a486a12052124350, (packedPaletteRows 15 0x5e801710154802a1004c02e500f240b90154242a108f048b6405b0819500ca40)), (0x6a29558083971746229537a54650849637137829b014062148350, (packedPaletteRows 16 0xae0055202a8415408aa021d008e404f11018604424060846c80b6105b010d5014a40))] [exclude, exclude, exclude, exclude, exclude, color 0x9a368490354124378b62a89569083a5981a560a112042521340, exclude, exclude, color 0x524894301387728698a7764b950695286735906312014524310, exclude, exclude, exclude, exclude, color 0x689045721757536857349844ab382094b6482b0123021631570, exclude, exclude, color 0x03564674a818750289a86b732145763052b4a7612312a034580, color 0x180756467b339558732594563649872093872a9024161214350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6435013769873457897894650957863183961a0212042152340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092a837464314568ab685919a6727405986785a25613123023410, (packedPaletteRows 14 0x2b40018409a804d0826804f20288482410ae0496c8026045b01215016a40)) [(0x0671483aa89b2580442b9639b57734659a0953465612152023410, (packedPaletteRows 19 0x562022a0154806a103502065013202888844421e2091102a86054241e108f024780a3b20298116a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x023964983ab15a36ba5748b5a4470856a1b5969112032428130, color 0x83442059639b978578a317b6206b84579784656115263023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31657398572943a847928546709648359435764021261015320, exclude, color 0x729850a1a4646346695a63893084975a9743a83012132572410, exclude, color 0x0683b295417903b1946a4965453a86903469856821251014320, exclude, color 0x044378b179829705b2a9395a38854a90859a456312152023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23573a64b8421638a1247697a850473586968a575601251014320, (packedPaletteRows 20 0xbc4016022e90074209a041d009e5015110988454412e1817090b8424c12020292c8096105b022d8090a80)) [(0x3768b24a95a2143ba194b8a29860953684a539676401261015320, (packedPaletteRows 18 0x1f8007a003c103d401e900f4207a043d0116404512058814c30121215048b812040521840aa80)), (0x2388a7abb6271354513564a7628034586979748a6b41021517320, (packedPaletteRows 14 0x300874803a014c80822093102b8605c242e10930429640430825810ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x315649822843ab729aab989a35735a80b684956401251013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074a3926983440b67a825ab16758b145a90159a75623913013420, (packedPaletteRows 12 0x7a405d021e80971082848441106084d024880a4320118416c04)) [(0x0a79b5936842105726a367293874357a8b08b74a5641251013420, (packedPaletteRows 15 0x57002f20154088a015cc01a5011202b8a05c440a210d0c038483421120490c80)), (0x023a3847649b16797b2792857a949603b5aba3545621561013420, (packedPaletteRows 11 0x15022a500711038845c40a20909024780a43402d8406c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0843827b37a10627a3ab275b48934a5046ba356621561014320, exclude, exclude, color 0x7463a895837204428799315609746853b986765112562023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x425305a269792454b7868b9709783561749688b113024613520, exclude, color 0x12406694a782a5699b5278a50a5439868795a56334121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92458b56a73670845ba67bb38490a3154981a4957812132032a60, (packedPaletteRows 12 0x9e0006010aa005480898044482220550c068485c120e0841014)) [(0x037a1564614852a9427284b38a68640935a5a6977921931031520, (packedPaletteRows 14 0x30817808ba041d00ae210d0908842241212085102456805b081d810ec04)), (0x4b8796303553a746a7b2a78b129092561381a386a025014612370, (packedPaletteRows 16 0x4e002640130413500ba405d012e805330059204c4826221310258243b08058112c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03692597b47438748a8654318b8207595b84669121036512730, exclude, exclude, exclude, exclude, exclude, color 0x09657502835629647884773468834a26a189449112039231a70, exclude, exclude, exclude, color 0x057951819865a467768438a78630a9253259a69221031a31270, color 0x7a430b9b71985483170a8952872854a0b782a56421351012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a5b7b876a186032b184ab9a76504835967638575621251014320, (packedPaletteRows 17 0x78209c0406012a8413408aa025500ae481720278902444262109090080a4b20258408c04)) [(0x3752a46284196039a13469b8625043958678b3575671251014320, (packedPaletteRows 15 0x5e020300955007a403d081e8111202a8a054442a211510488815c12020294c20)), (0x084a2978b235b091237b4a69a8797153860478ba5631254014320, (packedPaletteRows 11 0x45081a810f28028843c241a090704298124c05119014c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0328657569927827a992aa17368903171478556443165013420, exclude, color 0x065a419462740a3895875728a94296709a76556131325021430, exclude, color 0x27986173986095670983185a4053692aa428756143217023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b672084a42309ab74b9a7981573687b46094b615612312012430, (packedPaletteRows 10 0x2b1007820aa405d021a5013202a8485421220891024)) [(0x08a378692496194053714627b5738458790942a65621381012430, (packedPaletteRows 11 0x56802f01174088a013cc02a5015240b8843c40ae090d014)), (0xb49820a4372609578a3587651573665a478867915612312012430, (packedPaletteRows 12 0xbd005e402f1017840ac105e021290094204a011ca002088d024))] [exclude, exclude, color 0xa23780a4734b896594570986583745908695b56112312012430, exclude, exclude, exclude, exclude, color 0x2847013a5730696894a59391b7976a5b7596456143212023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x049883522793147a57914b0839b657b4082ab4795621351012430, (packedPaletteRows 13 0x115006a025500aa405114088843441222057090684234111a048d014)) [(0x3847246ba5731960478130a669590b52867b92875621351012430, (packedPaletteRows 11 0x562022901528049013c480a22150c098425c10a60493014)), (0x247a0b3838b290b4a896aa6962514a968b0b89715613213013420, (packedPaletteRows 8 0x7d0016081290094204a013ca01e480d048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x950b3237814629a81485a4a80598637438597b7721021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x198342a728740759368b0aa94b270b368a53895a5654121014320, (packedPaletteRows 9 0x158082a404d010e804d12048825c241e048f014)) [(0x18347258289a07b9596a0bb924640a368b9649b35635121014320, (packedPaletteRows 15 0x5e021ea0114086a013cc00e500d20278903c441e210f10478811430121089014)), (0x1834025a28b9a769576b866947240637859978435635121014320, (packedPaletteRows 13 0x158402a40450226804728008a004442a1809084a82454112a0849014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08a68b3b928597922757235b376048591574656443161013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a708737b134288539564294a5308b56a74a859ba21021517320, (packedPaletteRows 9 0xda006c103602268081300a9405490122047084)) [(0x580874a5362b135b93641716297627049a8a97849713023428510, (packedPaletteRows 12 0xd002e081700974208a0435012a404f12068221410ae048d014)), (0xa4b70b7a361342965195642694590a35647763588421021517320, (packedPaletteRows 10 0x2b0815820ac044e01128041300b9405c902e4053014))] [exclude, exclude, exclude, exclude, color 0x72908617a1285441736a8564b95063875839708134052426310, exclude, color 0x0a891260646275358b9742a86845739b573899b231041541320, color 0x59074269883719738a464b8936407589b845670231021514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16a57427438072a389b098b2a894980537a978a65634121014320, (packedPaletteRows 11 0x56800704178082a4035081a810d40499013c441e2117048)) [(0x39a77282491960328a36874a7950436589ab83a75651251014320, (packedPaletteRows 12 0xc024d00a25015240b9013c4812210f104b88134242e0841014)), (0x84032435271268a6a13564a4895b6a083577b8549b71021517320, (packedPaletteRows 11 0x6802304074804a1025010a2117104b8425c112e0497014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b9534437780894b7a8287954287b9a0a928456113213023410, exclude, exclude, exclude, exclude, exclude, color 0x7140339268a7a39756492684063a894768b938a241021716320, exclude, exclude, exclude, color 0x015a72692b63385970b49685849b50a66b35456231841041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0588492737925169044315a83a687794658a47686521361012430,
    color 0x8299302483a87401754a3692751a97564a0a74585611352012430,
    color 0x021739a72359865845786a0748a37894520a65646412341012530,
    color 0x4a139209a962775648a4357873581874a56164596502312012430,
    color 0x6250781435384a69738979a1465a9306817478637012052124350,
    color 0x0387a841664545839627597a539a77506482649aa911232021430,
    color 0x138460398a5379a28972a65247680a46539a69536524151014320,
    color 0x0968731a6435840a9847592a78642598760542796513213023410,
    color 0x6a884753396a402a793247082a7830596487a4655112151026430,
    color 0x41730597792883426a648564628a5865a372a6399a01021517340,
    color 0x6423807a2384a95878193549456076913a873921951a062162340,
    color 0x08394852274819635621a9a59683a746098463975671251014320,
    color 0x02778435391a419a56aa078a56292486075586976513623023410,
    color 0x81203785357864979435646a94740596387937a8a421021615320,
    color 0x048482a3a9761570473196783a25997542a809685621351012430,
    color 0x18793054954686a4a28a286239704a73519761a95623158013420,
    color 0x0683a439971570882a697a4a52937485a9079a535621251014320,
    color 0x06387a3a94197057213946a549684567390479585621251014320,
    color 0x933007495627185394a5865485924248a3697862a271021617350,
    color 0x8667029425a3139a84a13564a4275086457948577931021516320,
    color 0x8a079276462a31845739a2894565930871aa81396015042512340,
    color 0x04275384a65818503277a949a263a76498086a976591261014320,
    color 0x75306139369a2458475a87482a12680479359a760912015423610,
    color 0x7a0906259712378561395684629638945a7374a6a841021514320,
    color 0x499a348767231580473a9269a865972564a854a75601351012430,
    color 0x24580a63657973a81379189a5469037458148759a912062124360,
    color 0x376a7982a369804355405424a6945208769547a69612131012730,
    color 0x18a74a762359894946230682a576943a587734865601251013420,
    color 0x2308407356957a487a5397798165a46389169581a412042123570,
    color 0x459784749218603621a07a29a65a0756934863975631251014320,
    color 0x78024724a9104a89516635a93568a69354049a875631281013420,
    color 0x283a9463a570a84a435908852730742958a457615612616012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2066] treecertify1104_2066 (by decide +kernel)

private def treecertify1104_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x91ba364328a5b04767248b53289b546a9853a5985610261013420, (packedPaletteRows 16 0x9d003e082290034208940549002280d108688124211e049701256405b081d810ea80)) [(0x07b89423ba3242589b7963086519b947b051865b5641623013420, (packedPaletteRows 19 0x46802b100f4807a043d00aa5003202489054302a121508428241c04a9a014c20560452c0292404908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x263a59046b72473a49ba72638976ab9617b5a56041532012430, exclude, exclude, exclude, exclude, exclude, color 0x214b858939250476a7939b873ba5a78b86a2756410312012430, exclude, color 0x8ab79045935b04763468a17935412789b7a9856615316012430, exclude, exclude, exclude, exclude, exclude, color 0x814a9b47a207869b74a782386569ab487682b56310361012430, exclude, color 0x0a9b386482537804a4b71ab6372556b8485b956217361012430, exclude, exclude, exclude, color 0x3a9726259a0486b41719769735a35476753a656410251013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21b780a9447329a65845b678362b83946a94687b5610215013420, (packedPaletteRows 15 0x1608068083402992004501a1217084b8225404a9a006c8056101a80a9240a902)) [(0x21549084273a597a68467398695a76489b78634a5610213013420, (packedPaletteRows 21 0x58802c105e00868083402b90104502e20530c078484c10aa0497012b6801b2015840ac0285804aa0254056920)), (0x2a874053643b99b4589576a8362b1876417439855610215013420, (packedPaletteRows 23 0x57000b40058802c1055202a8415408aa0255009e4801140b882342426089702468095b2025840ec02a5405280ad2416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05871a94374963084b739616837ab6231684aa6194282021790, color 0x7a458917138460a72638a456304687827a35490015212654310, color 0x2458703438657b5498071ab669b785947386556113262023410, exclude, exclude, exclude, color 0x08974876342596762593751a3605896259138a5141042321640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23593841aa9504718496b8b78657b348549785635610272023410, (packedPaletteRows 15 0x16082f01058023a401d0226480114068483c212e0914c20a6045300a96016a02)) [(0x3459b07318a46a4ba15183728a5a6b57228756ba5610263023410, (packedPaletteRows 22 0x138013a003c012508128089402998044a026480520208a044211a0912d0096104b0225804eb0085013a48252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x394680514437a97976186728b56958875234956210253023410, color 0x4b583063b56a7569427893891498a36bb269320121052173650, color 0x3256a043878976a94785b91725b9a51794b8356420123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43269b457a9b03a959b6aa61871361a76b5287495610732021430, (packedPaletteRows 18 0x1340098804c1046022ea007480690104502e221110888241410a6048501226102b02215010a40)) [(0x43769ba47a9105a389246895a315616749a258465610232021430, (packedPaletteRows 16 0xba801d202e600d28008a05c48222217108b8823c301e1216c8076103b022d500aa40)), (0x2376ab84734b0483698ba875ab1671598a74a7b65610232021430, (packedPaletteRows 12 0x2c104d080e8101140b8885c4106109101296404b0225500aa40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x41275046897a78343895a959a875586a6a49856210621021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x412809a7349a786938a3197a6287469a2864756310621021430, exclude, exclude, color 0x34088372b946a19896bab4a49a63a806b754670121032612830, color 0x4239a8763b107b948b7496878932b7892486756110326021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x382987ba14970723a2539a4864b47839bb9a35825610515024310, (packedPaletteRows 15 0x5e008690114206a045c8082280f12078883c4086180d04828125c04a98048a80)) [(0xa1883049369b94a85b23a5b84567b513829a63b16510242021340, (packedPaletteRows 17 0x15880bc103d0122404114078823c2126090f04478122c0499900ec2076013aa01d480ea02)), (0x34798b9514670263a253764ba277583b689b36525610814024310, (packedPaletteRows 15 0xd202a8109402b9804ca0264801140b8900c300a0494c20760142a0094814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x491a876323897405b9546578763496875378956120215013420, exclude, exclude, exclude, color 0x0721b8303572764939a6b46558a137a513782ba614052421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x687a3a3159406782391b94653948ab25a983459010262421360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27ba99341a8b0485645875b726a3a84766847a295610125023410, (packedPaletteRows 16 0x9a803d201e840d4021940348082281310898821c212e090d012b6011aa0254806a02)) [(0x234a505817839b465468b6b823a7b4a25637ba855610126023410, (packedPaletteRows 18 0x2b40138402c011d0106501324008a03c4126181304878224c109e0488c80960423009d5012a02)), (0x274a89341a6707658458a5b326a38742665a38475610125023410, (packedPaletteRows 21 0x178082c014d401e840f40899800ca002281311098844c41262047084b8243404a59012c0896014aa0254812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x94738a6453b801572b76218a05b648748236556113267023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18b786954253026b97a278974b8364758a43b8755630161014320, (packedPaletteRows 17 0x38201c015500925015202288834421a2049090982454108e049501226405302295008a02)) [(0x173980578624b3937a8a4524ba854b37649853ab6520121014320, (packedPaletteRows 17 0x38201c013d201e810f40299805c902e181109088422c1116048cc80a6105b0225804ca80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12867b472450b3a3984768b5266b87943865b56390121014320, exclude, exclude, color 0x32187ab483194645b79a968b0465ab76ba42365102863023410, exclude, exclude, exclude, exclude, exclude, color 0x2a7865494234b7a7180381572a7a858345a1756301626013420, exclude, color 0x23753b6a9688424567356a410824764821a699a101523013850, exclude, color 0x938a73796098a16859a2475678a43918a437665420121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46990b36325bb3479a57425618b967284ab842575610135012430, (packedPaletteRows 13 0x158206a1035011a8041140a8903c21220851012a68053201d8410c08)) [(0x461a83279b73095a4b7a62563a5b77b9a14194675620316012430, (packedPaletteRows 15 0x270023201150089804ca00228111208888444222209110228484320218402c08)), (0x479a0734b827836a9615826535897942a57165475620131012430, (packedPaletteRows 15 0x2620130417480b94044900228170c0b8485c2122089104268125b40258414c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18404ab6347a983b9768278b277b62418796b56320139012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0871436838592a7a2499b2792566a0491b1967535645173013420, (packedPaletteRows 17 0x15820bc011d202284114088a024500ae4045140488134212e084d02436805b202d8416c08)) [(0x0178234562ab905a15b783b93673ba469486971b5645261013420, (packedPaletteRows 14 0x2b0417808298044a026280512028844c301e121704876403b08258110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x2b313029874a82a58497b79a517a5b4815b7356041523013420, exclude, exclude, exclude, exclude, exclude, color 0x168742827a44758a79a68953a8569439465a756023151013420, exclude, color 0x137984372ba27569529a529849a8078a1759b56043a81013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1973a928b0b7a8b637a6b38987436947a698b56240121013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a5b1730344329574286a72986a0156895a984619012034621530, (packedPaletteRows 12 0xaa403d082a8097300b9202c8086210f02476802b082d8116c02)) [(0xa659469734b482518a35a7731b9280639892a51b0b21045316240, (packedPaletteRows 15 0x56101f010d4086a015c90122111102b8601c241e09170442812440495840ec02)), (0x91470869356b2542a945a7852baa87691467a319b012064328150, (packedPaletteRows 13 0x138081a80550102600f24008821c300e120708468242404a9840ec02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x431602848a7b9479baa792573696b7848496356130281013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79a53474720658a2819183a7358a978524937b9014132024510, color 0x248736ba3068a545b58397828a7b46572a4b365110125023410, color 0x6855836373787249149a7159497568296415894010232021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1278b462970952a9586a787835646938734598765630121013420, (packedPaletteRows 19 0xe080700575002a0434a0022817120a8885c422e209710248422411120487012b6405308298114c02)) [(0x497a02385481b56b5496ba7268918ab4629164a55630315012430, (packedPaletteRows 16 0xbc104d202e84134048920148082280d11078843c1222084501276403b0829810ec02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x431807a89a246b98a48264a77b9386596a13b65130971021340, color 0x36880573aa97a9487a625b169a6842427638556140213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x295329a5478196a53746387a426487594653703101023714520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94a7b08512982643758a76a585629759486364570a13021361420, (packedPaletteRows 17 0x13a00bc804e082ea0094207a025cc02a5015240a9015c502e2417110b8845c412e2043090)) [(0x4328958673b507439b15a6b8a96288a7659174655620131012430, (packedPaletteRows 14 0x131009820ac044d401e9007408998014a002281311098813c242a0911024))] [reject 0, exclude, color 0x09246ba38539358b3a14a5242b967206a9a2b56181468012340, exclude, exclude, color 0x6354028aba929b14a8b4893952b846a9463577a110623053120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147b372885b902597648bba32589764b5a8934675630121013420, (packedPaletteRows 12 0x1c100e009a8415402a90104500e209109088425410a60497012)) [(0x1967846b32a4053984873257ba7a87b41794526b5630192012430, (packedPaletteRows 14 0x740038029a404d0122600d28008a0444422211110238485c122a0895024)), (0xa49b3486b2940539871ba8b36272a7548182a5695630151012430, (packedPaletteRows 10 0x274015880ac203e0812840940208a01c482e1817084))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2980347643978a4b79357a2b786b4189a4b6156110263013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14673489239a052a79bb2689576a7658478635495620151013420, (packedPaletteRows 11 0xe008ea009480aa0204500e220710838825c2426048f012)) [(0x1a970438239b65a7486b28395a274958a48b359a5620151013420, (packedPaletteRows 14 0x700554807a0214a01a480920208a05c441a180f084682434111a084f024)), (0x16980492234775ba946a7839a82873569b7365895620151013420, (packedPaletteRows 11 0xe009a900d4088a025d0082281710228483c12120495012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03973546871412a576929186897406a52897356142853023410, exclude, exclude, exclude, exclude, color 0x187943b797460245a36b316993b48665b471956220515013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x652a036935b5674798a457974818716921297483a410213023650, (packedPaletteRows 12 0xbc2036081b004b4205a045c900228170c088425c122e0897042)) [(0x65a98430352b614b5a61a743b9a08765478625949012031428630, (packedPaletteRows 15 0x56801f004b4087a0144c02a500f202b89044442221070c028243c10ae0483012)), (0x4908135735652a426a4897a9763740685572481ab012031627430, (packedPaletteRows 9 0x158089a104d01268043120188844241a084b012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176503245897a23b38548982945346a89a83496556a0121014320, (packedPaletteRows 14 0x2708038201c0115201e840f4087a023d009a501324008a05c482e0495012)) [(0x176798852303479481332aa9b6829a456b2895175640651012430, (packedPaletteRows 17 0x15808bc013d201e840f4087a0234a01a404114098904c442e2051090884254122e0857012)), (0xb8a8674a350529791742a83765879364814a38675620161013420, (packedPaletteRows 11 0x5e802f10178409c101e022f004948049405490022805090))] [reject 0, exclude, exclude, color 0x46270b72a559469875a7389127594631946b556130213013420, exclude, exclude, exclude, color 0x347609794986a485578286b595864282354b665110213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x059842a46362972a0416597aa7395a87618753966543121013420,
    color 0x3a17402894852786a9a475a926735834695963586510261013420,
    color 0x2a873402a39484965179398a6517859788a645725601352012430,
    color 0x2a436017a48173859798359a56469837a97346a88a10212024310,
    color 0x231560398a74a89467465975875a3467949871566510232021430,
    color 0x073364892a87579061926aa25788635a791485376524151014320,
    color 0x359420a18435867a764769218959a574286473a56510213023410,
    color 0x07354769461aa283938a490789257248507a87466511526021430,
    color 0x8612743a43593047a9a86a5875296a68519462575602931012430,
    color 0x28173a464978089369657a8546539517857319a66510242021340,
    color 0x1238795a7845304865a749a6937467a9894826a76502131012430,
    color 0x237493965187068a445a898a6727a4396982a5736510125023410,
    color 0x173484a23985a97259668aa267594568a875a9635600213013420,
    color 0x4767032a3289a984598462571a586897a151a9766550312012430,
    color 0x071a32898962457479aa0325a686475a193584615618263013420,
    color 0x601a54873585904479136792a3773a6122873964a910254623150,
    color 0x0194a532757689a48a7569a1635840615973684a6523217013420,
    color 0x57042a988652417037983654a267934678a364579810215a16320,
    color 0x394508527a23a78649473278618a5459882a69155610317012430,
    color 0x23a901974a767458386539a85466851a738a16955710242021340,
    color 0x487a03743268a529496627179a884596191568735620153013420,
    color 0x268461903507a849534a377985154a69748a67593a10212726410,
    color 0x137a85346906872a213947574a94798a589a46316520561014320,
    color 0x2990056a6214367285879415a7849758946463578413021371620,
    color 0x23807a89627a453199813a6154659037639a62870614052452310,
    color 0x3857609a7546268595448192731021876896374aa413024123650,
    color 0x63a9379624a81457a42986128594507868574a635601253013420,
    color 0x9573408a36278543479867a627906153868423195912054126370,
    color 0x382998a543674529124726827a945670814673895603151013420,
    color 0x6923783a45079a815a9802a815675694892814565641372012430,
    color 0x4a03823468a1697987576a175a88a724669174525620319012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2068] treecertify1104_2068 (by decide +kernel)

private def treecertify1104_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb76a85309859b25763560427194a8418a09987466012316214530, (packedPaletteRows 19 0x3f002b4017900bc085e021e840f4087a0254902a404b1045881143022120908428241ac00d2108890)) [(0x095a3382764a27658b6949058714a146708278a65612315014230, (packedPaletteRows 17 0x15a009a405d082281134049a011c480e2109012868053202d8116b0035405a442d2112890)), (0x507942340b863879a3564ab2ab182185407798a66012316214530, (packedPaletteRows 14 0x17400b880ba405502265005102b8605c2112024ed0066403b020d2110890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x314b5a09227a387b7834985985ba758a82a4756012314014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0651429a3872a45069b47a63b753974a0a349b755621126013420, (packedPaletteRows 19 0x462022900d4203a023500a2500320288604424221090d0056401b00a1600ea8085014244212056890)) [(0x04293b8768734682a7b5390229a183907a51b9485614515013420, (packedPaletteRows 17 0x17900ac0125402a8053240a9015c502e2217108b88234301a088d04238093aa00d4056890)), (0x08492385b2734b87aa7249057b91a48076517a985613215014320, (packedPaletteRows 16 0x8a1045021a8047300994034808e2807102b8605c111a084901246015ac0292052890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03168945438197865a5372968709565762b1876142243023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b680748a9171793a34b52453980754686824157a931062562130, (packedPaletteRows 18 0x2f8013480ba045d012e805128019203c481e210110498422412198114c0205805a902d4048940)) [(0x431a8b6908ab193259b86a758340654782a564815032051416230, (packedPaletteRows 19 0x5e401f01074207a041500aa4805202b8a05c441e2117104b8813b401d804eb0095203a8099210e902)), (0x3182006388ab976b3569a569ba2b576a4742a1864512031721830, (packedPaletteRows 15 0x1e0226480110498604421260893042b80a3c04a58108c0245015a50292108902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0279538a43678965950436a19845077416258a8121432072930, exclude, exclude, exclude, exclude, exclude, color 0x38a078b348693a9b47a2956b69b87054a712b45012431621830, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0188b5439b942a646a39baa6b189a03b87a438926512515023410, (packedPaletteRows 17 0x18107c013d00a2500524079012c4816204504878213c048da00ec0875801a809d220e908)) [(0x093673849a544a087a7956256171867505412783b6122130234a0, (packedPaletteRows 17 0x134809a104d0226809340269202c80aa1209044b68053022d8050b00b5014244212116902)), (0x01854473b39aa966a5890b25617b7950a9342ab77612213023410, (packedPaletteRows 16 0xba022c9016404914048904444122087090a8244405220250d00560443009d6014902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x74a9552188b06462a80b9a4968b09638629b116213341035240, exclude, exclude, exclude, color 0x642380795847588932941456a657989b3721507131062162340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01348984627a9677903a6215476905375849665512813023410, exclude, exclude, exclude, exclude, exclude, color 0x63050978a4b751b371914765b58496894236598212083653210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074273844318b86595691906a69b39b65088594b6512231021430, (packedPaletteRows 17 0x17840ac041d401e900f4207a043d011e8057240290154422e1809084a8241b201d500ea40)) [(0x39684a35178650943b46280965a9205846742ba67912131028430, (packedPaletteRows 14 0xf01134209a024d00aa6011202a89054442a208b0c058213b2029810ea80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0a42739483199607957185b56b838b5076b8965412231021430, exclude, exclude, color 0x427598466383029516a50a3b58057468b874668712131027430, exclude, exclude, exclude, exclude, exclude, color 0x93874761768053a9526056329805846754b9885412131027430, exclude, exclude, color 0x0737645564980151918372698385746098254a4312261027530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0238a48917536950a367a456ba27ba83095476825612714024310, (packedPaletteRows 13 0x11a001a404d009a4807120186034121a089301236015aa02d4814a02)) [(0x67389a94186740b8394b3405ba70574682b86397571221302a610, (packedPaletteRows 15 0xd201e8417408a9801480aa2215104a8810c30120909042b6014aa015480aa02)), (0x913b65406a973742186728957890584674579683a012013235410, (packedPaletteRows 13 0x17a004c012cc02e5017240b90114240a0254c80b60152a011480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x01369894a81a83097a39654465764a2745a6154315282021380, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8234576976a48274a5093a890584761a9746869321123015720, exclude, exclude, exclude, exclude, exclude, color 0x05894ba971313608a89745664a845a2a9537856312217024310, exclude, exclude, exclude, color 0x387066b2524801a5749578b907845695614b857121323436120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81665734539a349a1246a7475980754689287156b901232027130, (packedPaletteRows 14 0x23401188069402c240e0901044a80a4c0499900cc08a60152a02d4816a02)) [(0x5893a915a871427062a3b9134a90674586759b127461342028530, (packedPaletteRows 20 0x5c4045400a84114088a011ca01a404914098904c412a1815090a8422410820296c80b60442a0294814a02)), (0x3a47a984b76316952897256513a0564784975a815b01362014730, (packedPaletteRows 15 0x55202a8415404b9400c90262113104b8605c242e108104428092302098050a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28147467839035b46599539b87a951685689b56104232021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x236487926a512389ab517ab9057468631798a9a50172301b620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab34b79837252a968a520698ab306547815762b98961132015730, (packedPaletteRows 15 0x26802b1015810ac015d202e84174044980249006404f1200822230211804ea80)) [(0x498675401538859269b21739a71056478a6798247a31032124530, (packedPaletteRows 21 0x9a00bc0826020a8413404694034902a404b120b8882c40ae1211048a8215c052a0256c8086045b00ad5016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x374218b6a959835170846b963750674687915a7152234024130, exclude, color 0x2415385a5a64a7668373a61708735a973846576104212023410, exclude, color 0x14624a6a827b5438b074565b811678735812689502313036240, color 0x6a8ba40859435193a5782456069a8449283a120121062164350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0257834ba83692804b85376969b25497560169755641123013420, (packedPaletteRows 14 0x2b100548079404c9022221110888824440aa1815090a8421c04a9a014c08)) [(0x085173a2382a92804a4b2786b97654957a06397a5641193013420, (packedPaletteRows 14 0x2f01114208a0445011a804f30078902441261807090b8243410a9a00ac80)), (0x0a5b3246682a8349b96a2753193857805a649b6a5614182012430, (packedPaletteRows 13 0x15c000c2006042a810f40439801c481e208f084782244108a0256c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072328a7b43aa6796b19084785281450765b83945613526014320, (packedPaletteRows 16 0xbc403d0812810f402b9404c482e1817090b842541222089504218095340099016c02)) [(0x082148ba94367026522958a74963965bab56938456311b8014320, (packedPaletteRows 17 0x1810ac045e00a2841540849800c809e2809104786054121e088f042b6805320098114c02)), (0x0a23283a9476763b6919084785281450765987a45613529014320, (packedPaletteRows 14 0x2b8015480aa1025022a8087202b8904c30220883012b68013202d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0465152767a728439a780584b96986a012358416b912343035270, (packedPaletteRows 13 0x158401a8025012a480312018844c212a0913044a8214c05298114c02)) [(0x027515466a46a2836a9807b4971ab8905835297a7912343035240, (packedPaletteRows 14 0x2f01035002a404500a2404312018885c42062083102486034241a1097048)), (0x076a9527844726a358180224ab95917066319ab7b912343031540, (packedPaletteRows 11 0x45201e840f4086901245026241311088602c2116088cc08))] [exclude, exclude, color 0x078196a57649b853802a4973958407254a68946213142032510, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79805678ab412390365ab4275674084516837b4121243035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa13638587a29841ba692564769305746885271a47601032425130, (packedPaletteRows 12 0xac0826022e840b28069015c4826121301498091b202d8116c02)) [(0x8a71047938603529232496b596136759043598715621854014320, (packedPaletteRows 17 0x15c008c0455402a9015420aa0455012a804f28069205c421e121704868215b201d8116c02)), (0xa948b37259154032a7309669b2a065478537ba914b61253016720, (packedPaletteRows 15 0x3e202b02134209a023ca0064811202b8a05c482e221710418244320118108c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x21494269b8a7953a880a4ab8523ba7789a63156031626014320, exclude, color 0x038954375412a86592ab984a166057752a693a6172043123540, exclude, color 0x03158934b98b48aa70528b159a580b7a5234965142213023410, color 0x0723a53b928571b584907a79b696540b6479565141362024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x846a9370a598249a35a616823964708546774259b012031218530, (packedPaletteRows 10 0x2301094203a0434a01a4053120988254242a1085048)) [(0x4365a349798220873b96180487b590726b9978165621534014230, (packedPaletteRows 12 0xac8055400e8115300692054502a2415110a88454412a204f090)), (0x3954403875ab279b88461b26a6593085467b67456912031215430, (packedPaletteRows 10 0xf10158087a404d0826808f280a88414300a0905042))] [reject 0, reject 0, exclude, color 0x472390b8352b7a29b971947a84355a48895ba56012351014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3765905424a707826b47a98316546a5908a913455621123013420, (packedPaletteRows 8 0x8c015d081e808f40299803480a62413108)) [(0x09a8724369b215487b86370529687b309415ba985634215013420, (packedPaletteRows 14 0x2b400d4809a103cc01a501524078903c421e204d09068420c12060887012)), (0x29640763392848b27ab5b0851a9879b0375814695631125013420, (packedPaletteRows 8 0xbc084d081a500f202b888243012088f012))] [reject 0, reject 0, color 0x843229b87b8974059646073ba60354894763856151257013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a879483b676b014656a89b65a79029873ab9b112213023760, exclude, exclude, exclude, color 0x9460671586734179a3a898450854761438967a7221023538120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0728b253a175a46723908b68a67b0583a45b756414213013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x069715834aa65085a978b32496383ab40b3587913912261021560, (packedPaletteRows 9 0x15840bc015d00925017202484854122a084f014)) [(0x5408a037368615496113b7627492985767984625b714023523810, (packedPaletteRows 12 0xac802e022aa005404a9805450262415110a88454412a20510c0)), (0x940850743612734ab627857581685a7966b25984b613012325910, (packedPaletteRows 7 0x4e801284094084a0235008e1211084))] [reject 0, reject 0, exclude, color 0x2b8016373673455486804458abab757469583a9013212526710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2547b4337614b39a9051576840a63b63ba57490017212625310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16b634895a930ab74554824b392086457a8b52492a02131918630, (packedPaletteRows 11 0x2e0407004d4806a103500ae601128078904c11020295012)) [(0x71a62068b94187398a59423ba89076458ba679218032031216730, (packedPaletteRows 14 0x1f10098405c080d082a5009240b9012c440a21171025848241212084b012)), (0x496017856a324b1b24a65b57ba80764582b458a17a31032126430, (packedPaletteRows 14 0x2310114809a102d022680934028940348086210110438601c122a0285012))] [reject 0, reject 0, exclude, exclude, exclude, color 0x678543469a719853a038538a7556072987564ba112264024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4858035699a76b9214ba7956056487761284990132031425830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x3814a5047a29398a47529785267350a98738356a6514261013420,
    color 0x21a8740236895917337895a4a459245a873846a15601626014320,
    color 0x2964387425a78073935908549a6a803677431a596511265014320,
    color 0x4632951765a80a5377198046378a95067a6478159812234024130,
    color 0x73a1894275965043886a60a3869075468624a8754921132012730,
    color 0x8365901974a8768485a0392a16594a60573524986512213023410,
    color 0xa34937545678082912a670a3492838904a2287546511656024130,
    color 0x86417295a93630845456257856839a46993248a67a01132012450,
    color 0x04a58497a71621389375790862a83a504938a6726512519024310,
    color 0x5926374938152a1074a306748690754688964a52a611372028530,
    color 0x54197936849a6015753a05768a40781a62365791a812243023940,
    color 0x4169a287637873a83a304575a310564872845961a951262014830,
    color 0x742a63972583095a6a383027967435604788a5468411142012530,
    color 0x043728a6827a9069575a4976892a6538014953a66531124014320,
    color 0x34657428930a4958959032a78135704686259a872811162067530,
    color 0x619482937a7a50286a2095a785105746852a96814531372019630,
    color 0x2550079846273142a98689a37a64967598446357a813021317520,
    color 0x2a93407a895608723563748aa6295576017486a56531124014320,
    color 0x84577039429a094289763a856a7a8475913685a76521123013420,
    color 0x45a172393786608a960a84297518a057698674515613254014320,
    color 0x654009a63538714287724651489a637599a785238714012326a10,
    color 0x68a9a053967413895712473716a07546845a78968021032412530,
    color 0x940523167a8938a925a44971873a66504782485aa012031751230,
    color 0x360a781587562984194a4329a966704585489637a012013237510,
    color 0x23a489753a42659279a4397256a4605871798a455601163013420,
    color 0x9317628348a29a3a2729478a752360578745a9865601154014320,
    color 0xa5405948377856492a23158a63938061962937a80614062123450,
    color 0x9379403268481395281725a419507546825867a98061032517630,
    color 0x322056754998736a6809a847a92894a0664837a55613125014320,
    color 0x7280549586283a7a6709246749549630714793685631158014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2084] treecertify1104_2084 (by decide +kernel)

private def treecertify1104_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3847b07ba438a0462675601915a3b50684791584b912532621830, (packedPaletteRows 13 0x11c002a104d0092500f24079014c40aa18150446809230229600e908)) [(0x73a04a3496879a64167525894892756084782674b021031512630, (packedPaletteRows 17 0x74801a101d02224055120a88854422a209510258225b40298412c0895805a482d2206908)), (0x6930a37b87a6ab5915762895b9827560847829ab4021031512630, (packedPaletteRows 13 0x178081a104d011e5007140388454122a0888d00360422c0112208908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x7a354308248b76a65718a462b50578462ba4589121031652730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8439b9a8b3a452567501914b397058469178467012732521830, exclude, exclude, exclude, exclude, exclude, color 0x63087951bb63715769b16398a57608458975aa0221031582730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a30812ba82b25373a54564b78a65403897b83749016021651320, (packedPaletteRows 18 0x1f400f8204c040d402a9015404aa010c409a108504868122c04a5a012c0846024ac0112404908)) [(0x64837b53992a5b47a19706795a22a605937176258243121016340, (packedPaletteRows 19 0x5e401b01175004a1025020e500b240b8905c442e2117104b8814340218410c0886022ac0152400904)), (0xa2307129397a748b385456b487565408397815a44b16021651320, (packedPaletteRows 17 0x15c000d0056082b01158042a401502265011202b8844c301a108d02488094b40092100904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x325089b7a8a7289679356a18279306a771354ba126015615320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283a73429b730476741b1958b89656b4893469a75601261013420, (packedPaletteRows 18 0x2b40058802c10160222a0114208a0154a02a480710838814c302e090f02456402b080d810aa80)) [(0x0172346989a49607745b6875b29a53b6490a45895651217013420, (packedPaletteRows 14 0x2f01114801a040d010a6005280a90144300e1097048380a3404a99006a80)), (0x34794a37289a7894b582095362185157ba88a5475601213013420, (packedPaletteRows 15 0x5e0812840d4084a0214a0264055140b89054441a210d048b6403b081d8114a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x2917416369385813a794807b6457b4895864b85073212024310, exclude, exclude, color 0x08b6932776b7408954689a3186179b86498b756241312012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095385378346740b2476a785b1616a4783048ba66921215015320, (packedPaletteRows 16 0xac084d402690134209a044d0126804724039012c40aa120f04848095b08198094a80)) [(0x0859849ab3641b09742827686b8361ba5905a639a912312026580, (packedPaletteRows 15 0x5e2012a00f420590124501e24091104882244086181709038122b20118406a80)), (0x0465838b63742a08a417175a85495a426807b6a8b921321015630, (packedPaletteRows 15 0x560826808940239802ca016404712098824c21260893024980a3308298086a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa283465742a80527863996794865b6398a417648b503121014320, (packedPaletteRows 11 0x56801f010540839402c2102088b024580a4c04a58116c04)) [(0x572349374758b5626195a62b687064b3875186478a03121014320, (packedPaletteRows 15 0x2e0226601724098a01442262093102b8602424020895014a8094b082d8110a80)), (0x7349a2938ba26759b31716a2648058a736445b675601251014320, (packedPaletteRows 17 0xfc009d0046201f0107480ba101d00a2500d2404901144822121504808225c09119010c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38a72a44952087ab54993729854579a88753a56101213013420, exclude, exclude, exclude, color 0x75139298704869872a3b217534ba571989a3756401258013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x15734237426895076908658629b704836b9ab647b953121014320, (packedPaletteRows 16 0x5a042d01168053240a90114502a20530c0484844121e0495012a6403b02298094a80)) [(0x06238b95a58429a67117498942b94a0385643a685631521014320, (packedPaletteRows 17 0x158800c085d401a840d408b9801c902e2211108b8825c408a181509078121320298096a80)), (0xa3496870239ab7644605a867198180469577a4595021213813420, (packedPaletteRows 16 0x9d0056022b00875003a0114a02e481714088815c302e091704496405b022d8096a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0xa215409385b36b48a4b8395b4106584764915b9162012825630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0168352b659764b378a84774ba35740a8232a47b4921061315260, (packedPaletteRows 13 0x17820ac080d0826481120298a01c40a6181304898225c0916028cc08)) [(0x05663527ab2946938ab869741ba17908b2a4ab958921715015260, (packedPaletteRows 14 0x302075005a4025008e600920238a01c440e2107104388124048d8408c08)), (0x076a25874b839a641318635394b9730842532ba7b921091417260, (packedPaletteRows 11 0x3d2016811124028a0242426108b04856805308198114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x075a7483946984228a78963a93a047656845356112192023410, exclude, exclude, exclude, exclude, exclude, color 0x567803a67436b34151874a34b5743a85b842309221061517260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0438762789a74664923905b2a8518594076976385651213013420, (packedPaletteRows 17 0x17808ba040d01128045280892054501e220f108a8601c242e091504436405b08298116c04)) [(0x043697278a79b484b2a98512a3538149a50b54a75651217013420, (packedPaletteRows 14 0x2b0213500294034901a405312098844c408e1087014b8091b202d8414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01327b749960884a27963a28958657906943556451213013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa23982468692a654875795a45396784a8364905101021413620, color 0x65957473b864893a16589342720935682b31903107421621740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01233874629a46b5756a8957b7328a037869a7635641215013420, (packedPaletteRows 10 0x302178081a044c80a620490c0884854112a0291012)) [(0x04b4783a9358a9526572394b8716410a685295b65621813013240, (packedPaletteRows 14 0x2f40018104a4025081e601724029013c501e220f10478814c212a0907012)), (0x018498724263365925a3790ab7468a47086659a45631215014320, (packedPaletteRows 11 0x5e0226a00340889404480a6241310898825c122a088f012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x079328697458493a5944a02641751567893a556231612012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05389584237bba0984a2a7b56371647a8304b7a97921315015820, (packedPaletteRows 15 0x560426a0034045a014cc00a5007202989034422620850c0284834122e0889012)) [(0x0b973562837b73966498a8021b4261a903b436795921515012680, (packedPaletteRows 14 0x2b0211480ba102500a2500920238881c421220510c0a8483c121e0889012))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x0359739175aa643862521894a95608479486a64182032721530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08685475394969416170839846587039765a4a9221321015620, exclude, color 0x08824b56b929592567903a86154380b636ba856431219013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b4a87372b59a23166a54275463960a75b8a7b95635121014320, (packedPaletteRows 14 0x2f40018102a04250112805324089014c502a24151089860342426090d012)) [(0x8b2a605872a40376a214989b645394a586048b3a5631251014320, (packedPaletteRows 13 0xf8808c045d401e9013408ba0234c01e500d11068813c240e1093048))] [reject 0, reject 0, reject 0, color 0x2864302875b3568971954486b275968ba974856031721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x028745a3b61508a37898ba6431a568743b075b633912412026510, (packedPaletteRows 14 0x2b04054206a0424c022404912098882440ae181309058422c0926028f012)) [(0x9735246748b6056193805aa748208396754154a95623121014320, (packedPaletteRows 12 0x9d004e021e84154087a011ca02e4817140b86054122e0891012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x078654a6b250854a818b4b382a7ba4604596aa9321321017520, color 0x82a60749b489a638575b646557368ba4b47a809112012527310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5378076680a941493a64793827859260769a829421321018530, exclude, exclude, color 0x06769a84a06739428a794158153749603742959821512012680, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x046382276a970bb4161973a2795389456707a9365651251013420, (packedPaletteRows 15 0x5e082b0109480ba101d0112805130088a0444822221110888814c302a0917024)) [(0xb9a8632a5b04761582309872a85436098a58395a5641261013420, (packedPaletteRows 14 0x2f04178107c045e0106840f408a98014a02a480d10868811c24121089024))] [reject 0, reject 0, reject 0, color 0x41278a38948bab542a05772b9597458b98b7356031213013420, exclude, exclude, exclude, exclude, exclude, color 0x31b7a29430476a4688207687350a5871728ba56451352012430, exclude, exclude, exclude, exclude, color 0x976a521545708476b05966a34930a1769497ab4123132032750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x37487206368329a7a5894a5912985917538956475601214014320,
    color 0x583043028a69575497161847a57497a26536439a7221021613980,
    color 0x017853a629a36947a459780593278285079297865641316012430,
    color 0x8423a04a2937a694657837179629013a746764595621515013420,
    color 0xa6859309a6487547a6937515724021476987368a8421013213650,
    color 0x6955943073a43a794a282168a7891806a14974650812032126430,
    color 0x0a2685833a5297a884671907739657460a847a925621351012430,
    color 0x063254a882439467a9827a067181879a04349a785631216013420,
    color 0x0438485227967948956aa56219519764a80a85765631213013420,
    color 0x0489375a897274064a3a651238565143a80a65375621217013420,
    color 0x063a485237a57925969a78128a5791048a5846935641213013420,
    color 0x8276043a3967a874519892584a5967086593aa266513142012340,
    color 0x034982579a62a77893410527a96a5763018615475613264014320,
    color 0x41537a497a0768a9829803627353068547a834575621261013420,
    color 0x063485879a4976754a9a35a219519804a673a5465621213013420,
    color 0x48576390a5748a539a472186396a706a294876457012031216430,
    color 0x0a95385482437896a4171905637257a9458482675621361012430,
    color 0x38a447322958069a759a8a0728510a56789947655661213013420,
    color 0x74a925879a3204678a30986273543906a57863455611261013420,
    color 0x749a2896528409a914105862735035a4769468735631271013420,
    color 0x396472283a980685790a35721a510a59468a59865641213013420,
    color 0x782765438469458a3a191205a32769a27489a8275601361012430,
    color 0x85a7201453484591942708323a8367590846a3877912612063510,
    color 0x15a378342798460564829a926a73a754896847635601251013420,
    color 0xa70a38197931857654436a2695154208967987a56512023423810,
    color 0x294358714678038a36a095968a404a39678357466712125025310,
    color 0x8439a69a380476471918076378570934856a674356212a1013420,
    color 0x190376254a6948a76280a99285778a96045357865641213013420,
    color 0xa53087743608a261794968874269864a730194575623121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2114] treecertify1104_2114 (by decide +kernel)

private def treecertify1104_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4279305b6a943276b1a98a6942a76453b18573945620151014320, (packedPaletteRows 15 0x5e080a841528008881c301e108f024780a5b401d840ec0886014280952110902)) [(0x1a7b40358846279b7932946527849658b3869b575620151014320, (packedPaletteRows 24 0xae005e80070403802aa8045202a8415408aa0255008a4807202088834120e084f024b6105b02218046b0045015248292114902)), (0x4179305a8ab4317882396bb941a7943ba28573945610252024310, (packedPaletteRows 15 0x5e0206841328008883c212e090f024680a3404a9a00ec2076044300a9404a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43862b7989a17a369b16078ba364b1ba48629b845610237024130, (packedPaletteRows 14 0x138009a00ac041d2022500d20208883c301e085302456402b0815810aa80)) [(0x01b79346a3942ba762879781b8793820695458925614631021430, (packedPaletteRows 15 0x5620030207500aa4054a00a480f202b88454242210850483640530829810aa80)), (0x2347b08a97b8843aa8946091ba16717b46a4a9b75619232021430, (packedPaletteRows 15 0x1f000b04074803a043cc00228011046848441222084d01256402b0815810aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xba905074ab884626864895834a9256b03529b10213131635280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298b3768a4350748397560ab4561a9768871ab355615242021340, (packedPaletteRows 20 0xbd0056200b04058029a40250226805724008a01c481e22150c068480c210e048301468092320218414a02)) [(0x01a873b6a87375a1b2899406456245967653248a561321a024310, (packedPaletteRows 14 0x2f04138106a0144c01e280712078243c10ae0493012a6104b00ad500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x368790654b29076ab742658894028754a4b8940121313532760, color 0x2148753a394796839a805a767a3658486a73956910212024310, exclude, exclude, exclude, color 0x218337894a10748693a709545689037a7653156a15242021340, exclude, color 0x2a834b9478a65b735057665239ab68792683456110124024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2186735443b2ba789a428aa17b60a85b97538a1b5604213013420, (packedPaletteRows 16 0x9c101602268403404698034a02e480d20298903c04a59010c2086044b009d500aa02)) [(0x8699303b3542749b2174b6a72654b596714578695620151013420, (packedPaletteRows 19 0x47002340118808c1046022a810f140a8843c300e1207084a8245c04a99012c2096045300a95006a02)), (0x319782756ab406928b4aa592385ba685741593a65604821013420, (packedPaletteRows 17 0x7a003c4015401a900342079403c901e405710448815c05259012c2026042b00a95010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a14068a83996474539a6b689a5274686b9a3878710123023410, (packedPaletteRows 16 0x3c0816020b00494207a040ca002221710858822c212e090b01436405b00955008a02)) [(0x382140436798265a457985ba7689a7463a5379465610125023410, (packedPaletteRows 22 0x2380078803c0435202284174088a02450086501520208885c422a204504828214c092a0256c8026041300a15016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07a4984359a61072579a367938567092376a856114262023410, color 0x2836746a853409730797a186093648a94857656115252023410, exclude, exclude, exclude, exclude, color 0x132a84789549669078a4a6989a63847486a3956230121014320, exclude, color 0x097b3896948054585b773162a2736024365b956118625023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2794579b88326160a9468275a98375315769856430121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3729473629486597b8620586a45b318a5948b5275610137014230, (packedPaletteRows 15 0x1e202f04158087a105502126005280088824408a108d04868210c09259014c20)) [(0x1978402534b70a82235b68a579a31b17a60a86b45625314014230, (packedPaletteRows 13 0x95009a404d08268093402394034241e0905024b80a23201d8414c08))] [exclude, exclude, exclude, color 0x13a0bb749256a487593a58569b79461b6539756240123013420, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x83a5035148794491a917a2b795a489b579ba365120283023410, exclude, color 0x3249537879b789468724083195466597a865956012153013240, color 0x03a8985461a53a9935624082967235a9a642565178714024310, exclude, color 0xa36885964810a75544069217365903689248a79132124023510, color 0x4233749859286a982706318b37965718678b456012154014230, color 0x42903677b5882a5b987569284b14a37963b5456310126014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1574760a3423966a35038584937ba27149521486a820175614230, (packedPaletteRows 15 0xe02270051408ba024c80ae208f102b84234092e0293012b6805b0825810ec02)) [(0x9136540834ab3628b90567768a9461578b29a7548b10232724130, (packedPaletteRows 15 0x4e041f010b5001a100d0096600d20258902c422e20550c078245c04a98406c08)), (0x1a665397342ab5b52604878b7a39546724ab52767820131014530, (packedPaletteRows 15 0xe08070047480aa1045022a808d2404901044426108504898124c050da00cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7058618b42456462940986473925b753b9786a9120351731240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4265216977818b980b43784b6a8b47a53476279013932032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372b092753a96498ba657b1935b843a5941a5b735640127013420, (packedPaletteRows 14 0x1e8411404a92004442220850c0684844212a090d01468094308098114c02)) [(0x39748478530b7a253bb05414a98a80b9769173585621215014320, (packedPaletteRows 14 0x2f02134806a012480a2241510468813410aa049501468093b081d8116c02)), (0x1827032368638939b7b594a852794578647956b85640121014320, (packedPaletteRows 16 0x1c105e042b0103802aa04349002221510828605c241a0907024b80a532029840ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a39117ba393985b075415b704a37878953ba56845212024310, exclude, exclude, color 0x721363449a6b6a968459a8710b8731849a1b7a9102024728360, exclude, exclude, exclude, exclude, exclude, color 0x138728597046975a08338572063a874793a8556245121013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4578827593626498278a0637b59611ab49836475a910213015420, (packedPaletteRows 12 0x4c105e021690174085a024ca002221110888814c242e0907042)) [(0x4393254aa7b86b79817b0894b9864798263173565620151013240, (packedPaletteRows 16 0x4d0056201304178083a401d020a600d240990114500a2401110686054242a108f014)), (0x38120736487a9845715ab592a92862a5948692a75640137012430, (packedPaletteRows 10 0xf10178103c04450812500320208885c242e028d012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16870346a4392ab7498ab5987569586b338a47965620121013420, (packedPaletteRows 15 0x56200704178101c013508268091240390114500222050c0a8485421120497012)) [(0x173803972439642a49bab586ab8964b8a874a6b35620121013420, (packedPaletteRows 11 0xe082f02038027a403d081e8091402692004441a0913014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x05383794915860797a4716aa5929a650647a565124321021430, color 0x298968338b51b79ab6960b2456a6587536289540135120123b0, color 0x02a13b99834b357897a4705a784a3935ab79856142125024310, exclude, color 0xb8040b953a778419735a8256a4795b472a3599a112023523410, exclude, exclude, exclude, color 0x645b18935a34698b357043a9295763843a62979120124025610, exclude, exclude, exclude, exclude, exclude, color 0x0768939641547954384654565908676253789a7213012812340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28b8342975639ab21a076849b58647b85a15483b5630121014320, (packedPaletteRows 12 0xbd0016022b004f480aa013ca002220710478604c109a0495012)) [(0x162b35a797b678958b0482a9826b9483648596a75620151014320, (packedPaletteRows 14 0xf20158081c011d40128047300292024808e280111038814c241e0917014))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x259a34706a77694b60583491ab654767951a4a1130212425630, exclude, exclude, exclude, exclude, color 0x2781560384b537ab8094545661a748a6b438147130262a21350, exclude, color 0x64b3490a176527b08539b38426385737ba6827a120141823640, exclude, exclude, exclude, exclude, exclude, exclude, color 0x437039265b87b829ba8478b7695981124976b56210364014230, color 0x12a08797498842594a7329564863a96347a9856320161013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284553b93773a4a46708461b568b3859769781b59710212025340, (packedPaletteRows 10 0xb04058028a10348082221708418243410aa0497014)) [(0xb967760a3549565289058413b488417b3286b317a910212327650, (packedPaletteRows 12 0xbc805e041ea00b4209a044d0126804924078841c30221089042)), (0x2bab16403447a653a80875897b36897437a69384941021232b610, (packedPaletteRows 11 0x16080b004b420ba025d00aa500314058900c4212090b024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x496521573790687630ba879208674939148b656123421041320, exclude, color 0x02438793897a55913a754729488407a945a28651a1325024130, color 0x7940a3536834554abb9142b479b79a1328975a6012021721340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4837a371a9629769245a64176984a77a2953650015012624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a740917b3651a396a8549b176994b67a489a5375630212024310, (packedPaletteRows 13 0x5820bc04160086901540879803490022211090b82434108e0491014)) [(0x19370aa32862877862429629871836957b5163985640a14014320, (packedPaletteRows 13 0x15880bc013d082e8047240b90104442e2049090a84234122e0849012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x075284a396947a6a375296a595072836475a965114213023410, exclude, color 0x21749975385b139a7058ab18477859489a53756a30212024310, color 0x53715685308472a9797844658a69404289365a9103262421370, exclude, color 0x23a174896946757035b79685829547678532956140123023410, color 0x1864a97257339a70584a2468759a86489356756230121014320, exclude, exclude, color 0x2a645b7679a8ab77406374ab563418b93461593110232024170, exclude, exclude, color 0x148a96792734894560a75857298379398751256230616012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4398702747a23a94a185568936a94387a18a96736520121013420,
    color 0xa3841039874a974572658519697a35647241578a5610232021430,
    color 0x06448791a379a13431945657289830a5726835749a12026526310,
    color 0x03a588154386a64697970a291a5a6952872493856514213023410,
    color 0x0387936447158a0396a751a9a2957279650a42566514231021430,
    color 0x123967955843873a49a8a0273a76916787284a196504612012430,
    color 0x26a8769338149547793a015a456a4758953718a44510262021360,
    color 0x1276538998a48a253a9546a2649756389493876a5600121014320,
    color 0x92751048a3898a564576943a967037568456739a6812124023510,
    color 0x197843855829a63a69064a724a8456389a9367586520121014320,
    color 0x437a0248689372a42189a56793a588572a3923685610146013240,
    color 0x128509a77234258a63a48697456456a9763714855630128014320,
    color 0x437a810934935778a609a56524828365452947a8a610127524310,
    color 0x12982373a586a997680456a68753794585a436796540121014320,
    color 0x593226076a788a4548590384913a77853a645367a710214613520,
    color 0x182a0247769359389756a485891a7948743685196530215014320,
    color 0x133802477a84465265a9a78596889a67394513765620125013420,
    color 0x29830784786267395aa1949a42845639734795185610261014320,
    color 0x285961703773a636a40584a4591463587873a5969a10212425310,
    color 0x178437486993853a9505a7a246765937479354685620121014320,
    color 0x682704983a7543a1a2379654895265a1968463577510214069320,
    color 0x26890295a7434738357658a65466a851993817527a10142012340,
    color 0x15897493234a4608628a57a86273a894697346585601215013420,
    color 0x68a902734697269a5434a8932878a53677a346895710121013620,
    color 0x873603a8355416a24548676a17875946a29674359410212027310,
    color 0x1784a9489693172935056a6147aa58374728a4695630212024310,
    color 0x28036832a96a289745a976813a97945131a739485640126013420,
    color 0x37026a2389147a6859a1879a3528a347679184535640921013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2116] treecertify1104_2116 (by decide +kernel)

private def treecertify1104_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x014458371b373a05276569a87a9506847a2564719a16232821530, (packedPaletteRows 20 0xd0046400302174801a0424a012481112088844440ae180d090b6805b082d8056b00b5015a482d2216902)) [(0x819ba30a8935507a276506486b9706845a2461974b13232721a30, (packedPaletteRows 14 0x2380118208c010d022e6013280b9205c80a6120b04296102300952408910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7855902863a46abb3a52875a7618761263b7a06341012412350, exclude, color 0x97854026259689416377bab406574885471394b312023185620, exclude, color 0x618b7021236947a96a4894a906584793784a189312023471620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9576a031ba3775ab359729465b046932a14832978b12041241350, (packedPaletteRows 16 0x6d002d202e8081300694034901a404f044b8125c051d8090c0285805280a1240c904)) [(0x9ba682047a9b893437191a465038627a95b7a8127562041216340, (packedPaletteRows 16 0x9c015d400e8417408ba022d0096404512088602c10960248d0016101b01016016902)), (0xb46a009316a3187583965491a3a28795624865377812024524310, (packedPaletteRows 14 0x2f8017a00bc805e082f00978024a4054902a404110468603b0825600a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0823973a5986495583142a78650748256748194171062162530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3258704b18a3a9764983706b6bab4687059976b85612321021430, (packedPaletteRows 11 0x5e010690054042a014490061215044a8215c09159012c20)) [(0x036976828324730a549a2876b1445a37180a75941912516056320, (packedPaletteRows 15 0x1d082e81094043a014cc0225015202b8844430120895012b6402308298096a80)), (0x09412436357ba80687692971b28681592b0785b65613537021430, (packedPaletteRows 16 0x9a044d0092601524048a024482e2109104a86054111e084501246402308118094a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x498853706347b4567252a8ba19056847547260b113032621430, exclude, exclude, exclude, exclude, color 0x016b77a4356350794a681a9b6523b970239b779512421021640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0658a9354190a34956732a19854713a043b5ab9212816086520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a387173b91a76089a680b64489396a78684ba395641212024310, (packedPaletteRows 15 0x1608030205802ba4055021e180708478211c09020286c8036102b0095500aa02)) [(0xa158b963478274a5287b037a632b43968349a8b55601215013420, (packedPaletteRows 16 0xae00160806808340299803c9026241311098845c211e088f042b80a2b08258044a80)), (0x2a48a164b9137b369b38089a49b38496b63b9a845601212024310, (packedPaletteRows 18 0xb0405802aa1055022a8091280792034809e280f0c078223c109a024ac8056102b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x763013484a7a41b5a7956b174283b726835748b102026526310, exclude, color 0x421988539b486b553640791753a489b669b4865102321021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24769576ba84335879081456679015b83a17689031242126340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8136437997a5b768a291744650a843956264a8395901282024370, (packedPaletteRows 17 0x34801a020d008e600d280b9205c500e24170c008225c10ad9006c20b6022b00955016a02)) [(0x78aa836bb97446752b4a639580514697813b758a5601213013420, (packedPaletteRows 20 0x2c101d402290114209a0454a02a480512098845c302e1217084082224109a0252c80461053010d8044a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x24961738a39a74694683172a071942a68a49756103828021430, color 0x56430781a27753698b5a5456b3846923861b786021042142350, exclude, exclude, exclude, color 0x9654735318706b5267484a98581a64b72467547103232028630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38728034b6a14697a25083165659780ba745a6829a12173023410, (packedPaletteRows 15 0x5e200f00574808a1045022e50090c0584824111a048d01496022300a55012a02)) [(0x92445a378b717805693089165075b49a65389467b612123023410, (packedPaletteRows 17 0x11880aa8015010a8055300492054502a2215108a8811c2422108b012a6404300a95014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x01324a6679a4708a4789398756497039784a656821213013420, exclude, exclude, exclude, color 0x62499377351064889308616558704962b8657a5412153023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3642872843b89a796b3705976159370488ba69564121a013420, (packedPaletteRows 10 0x2b80154201a0214a02e4809140b8605c110e024ac04)) [(0x215837497896076a498aa085632b4a03879965475631215013420, (packedPaletteRows 19 0x16200b0415810bc023d2006808340238885c412e109704498215c092e029501276805b20158414c04)), (0x093b428928a76a79a94b37058b6157a4089713ba5641213013420, (packedPaletteRows 12 0xac104d02268045280692024501a1807090682234108d900ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa17534264507897b4a609a26595b07a6483a4765b621313015720, (packedPaletteRows 13 0x138048c010d01068051202389024301a121302488094308218092c02)) [(0x09558a1614670b23b9b456467782459603674258a721313034210, (packedPaletteRows 18 0x2780178108a804d202681134028980445022241711088843c211e048f014b8095340158410c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x04a8954a17a0696b321b9376549a7b20b625a65132351021430, color 0x72b5a56a6971b35a819b7819682ab56374258b8012323036a10, exclude, exclude, exclude, exclude, exclude, color 0x0a7139861b5293545688479260387b785246956341215024310, exclude, exclude, exclude, exclude, color 0x047376a5729b4648516ab96820b753923b56449131024523710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0418922495ab47697b3708b6a15a6304978345915632527013420, (packedPaletteRows 12 0xba04449026210f102a8600c112a0843024b6400b08298090c02)) [(0x36aab4849b58932b8772a1456163857a998271ab0501042126340, (packedPaletteRows 17 0x78207c081e00aea00d4806a0154a016481320258a05c422e208f09058210c091d9016c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5837308a5a0932675098691a05684762987514a117232621530, exclude, exclude, exclude, exclude, exclude, color 0x83b51158668749274a745676a5308b276a835a4031212025310, color 0x032b6a3b6480959897178a68a542b027458a356141523023410, exclude, exclude, exclude, exclude, exclude, color 0x0362aa5988a049126b892358953780178935a56442151013420, exclude, color 0xa3b82254854ab4638767b36974385a418356b06102021513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064785a613985a47a47b2816b897640592a927653912091521780, (packedPaletteRows 8 0xd0056081a840d40849402480a22811120)) [(0x07673561b3a8ab74943a184748b2640138a5a8638912525021670, (packedPaletteRows 13 0x178800c085d201e840f4082a021cc01a501312038845c242e1093024)), (0x91780432a34985b7428737a52656078b4a1b196856512b3013420, (packedPaletteRows 16 0xac404e08270213804aa400d082a500f20208a004441a20910c0684234091a0287012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7380649651a92aba98b2189b755b60482a6450a123031521630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05825a7862b357439ba644686390748136475ab112025416320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7348722789b8646295390586a19307895143a75641215013420, (packedPaletteRows 9 0x15480aa103c902e2809120b8605c1126084d024)) [(0x279864b337460a85495a805ab69108476a5147635631915013420, (packedPaletteRows 12 0x2d0016400b10058202c0856009e811540299404c809a2411012))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa39b63949a77a032657018457a5647b24819647104232621930, color 0x974708313b8a3572b17065898b5067325b48965141252024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8937b2784b0a49699305b8a4015a8b714958ba5651213013420, (packedPaletteRows 9 0x58803a803d201e500d12038813c30120493014)) [(0x17482069b52a85b998037869a378540a9a9b34755642121013420, (packedPaletteRows 13 0x178801c013d201e8107404aa015ca0124807104b8481c21220855012)), (0x1a68302b2374b75989074898a743850a949b37855652121014320, (packedPaletteRows 13 0x3802aa404d0212804d300694034901a404714038905c302e088f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4a39784814b07ba79b8099207a59b4932a58756152128024310, color 0x198782a2a8475b6a75b4563b64508a647b5a856032121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2808643537a3154b5a139672b5a604b9895b6824b016021428530, (packedPaletteRows 11 0x160127004f4089a01549026404d12078845430260843012)) [(0x0b188547934b1a746ba73567a263078a4538467b3912025a25810, (packedPaletteRows 11 0x6802b02174082a022d00a6501112048604c24261095012)), (0x083725416479a394b6483ba391670943ab3967815912628081720, (packedPaletteRows 10 0x302178022a8045082a8117202b8813c302e0849012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x053853094178a748a2645a9174832a83a624949612015275310, exclude, color 0x058752326197594a183ab44670b385736498139612421086720, exclude, color 0x03686242534a495173984995a07864436a19859712521081620, exclude, exclude, exclude, color 0x07852294ba684b6973aa59b6a08971639a87b59112824071620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53682b9b75706a138aa4184650953184bb24a8358a01272145370, (packedPaletteRows 11 0x36800e9017402694034809e280512098604c242e0841014)) [(0x089315b51a7804427a3978a5b68b3795027348a55641212023410, (packedPaletteRows 15 0x5e202284114086a024cc026500f240990134412e18070906842341112048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x039827926670485692781a1741968370384b956142535031420, exclude, color 0x8479a37b5b06aa2675186565ab1780248651706103232125430, color 0x7365483692b95589b67456198740359b17532a4021412017360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x04179369173a24856825a47687a56074892564a15a13032821930,
    color 0x0743749518a48609231a68a979a86357052683746511252024310,
    color 0xa754031a838576894527496979420a568563294a0812013623510,
    color 0x0387a7949418590aa64881a527642a57890956476513231021430,
    color 0x368505377a48a94397281296456475638269317589010421253a0,
    color 0xa2491035856a5387397646a95078936a563974a87812124024310,
    color 0x29319478864a3569a819a146550813a7467a43857501262024390,
    color 0x743920763468579a6808a1a982a54789689a45636511253023410,
    color 0x15734829298687a3946a744659036547886473957502121016320,
    color 0x3265074651748796645890a87a1a8952471a82574912323031560,
    color 0x053779862a4805162aa82739594a3675081734656542191013420,
    color 0x025a1236845846a978947246573a019488694a316731052192350,
    color 0x5838749657a36879212a944651473a9863294a786001052124350,
    color 0x68590238349742652a75a798927705a6894364758511013413620,
    color 0x04714325278354a68a59a6859a7904817189a6736532126013420,
    color 0x04582356a6244a891a899703781a450767963a586532129013420,
    color 0x28a053279a38816254379469a4150796879658a10614023413520,
    color 0x94780a393663478567a7153952078459651246894612021521830,
    color 0xa4837a7589304a28735981465165937a0923718a6001242125340,
    color 0x755730292368068964a1487a94a86347a508a675a912121053620,
    color 0x1437928a7896450a29a58375a5673468a65384795601219013420,
    color 0xa48739247392460521687695a6a754893153a6795602151013420,
    color 0x9a750751643a849564398757a2046975a46293a5a812123023610,
    color 0xa7697840352a97542a9236495036145983a846158016072123a70,
    color 0x96353a6274879aa72859414561347859a74a92382a01062154360,
    color 0x432987a5298a04786a0a3731660a4371994785165612525013420,
    color 0x792386a4239406859460a736507498a634a357195612521013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2120] treecertify1104_2120 (by decide +kernel)

private def treecertify1104_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x724065b846b3894169378395b592715068798752a012043132640, (packedPaletteRows 12 0x7e005e0216600b12088485c120e0843024180a5308118114a40)) [(0x697042a876983b4a3546485159271150687b8a93a012023137640, (packedPaletteRows 15 0x368026a0074209a025d009e500514088602424160903024b8095b082d8116a40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x53876a54198a46797481428a367279a62983760012031231540, color 0x325840656b78059ab8460877940472599156449121323731580, color 0x38407a951616479783b572975a6b05a8b623aa0412013532640, exclude, exclude, color 0x496b2497a808ab41728a36969b7353076882780312141739240, color 0x4198957561369867a752aa7382380a962a68960012435235140, exclude, exclude, exclude, exclude, color 0x49077a5b6a359415379ab296ba1506879b67360212043132540, exclude, color 0x38ab27670683b74ba978a8a3b26a0781465a250112434241630, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31549630945786412785a693b92068547547a29b8012013273410, (packedPaletteRows 14 0x2b0207802ba043c901a2415110688154241e091501458095308214814a02)) [(0x04597872a1414306b93623b73676ba97078264ba5612818032410, (packedPaletteRows 13 0x17820aa40250812809330099404c80a224150c0680a2b08158054a40)), (0x0b5a69187292850a376519b66a95067488391a674a21323731520, (packedPaletteRows 13 0x17c000d0006042e9017420ba045d0122805312098822300914808a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x582647498b10393174068a940685476458193b9321253056120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa248531097373a4857b6b66b39105764846a78591021012652730, (packedPaletteRows 15 0x46802b04158082a401500a6500920238904c302e121701448094308118112a40)) [(0x8466a7b0b2935b9a5386a39b3180756482918a7b1021012582630, (packedPaletteRows 16 0x4e0025401290094084a013cc01a500724069011c501e240f108a80a3300914808a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x83aa5479567283467252a43185076948689a459101632021730, color 0x42370743968ba34158658675816547a84b176b6021032152430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5437480295708966953a4b37146547862451918021312672530, exclude, color 0x3b7816ba3684037274b9618507564827854b665501232421730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6180790476253819b3407824756846059359184ba921263537120, (packedPaletteRows 12 0x6c010d082660131085860242422048701286045300a9480ea02)) [(0x013b7768942390156858072475680945aa59148b4a21243537120, (packedPaletteRows 16 0xbd000d082a805730099405c902a404f10478814c240e084d024b6041b00a5480ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8349a64276a370b680447938057648b61894779121232081a30, color 0x053a906792b543aba4524657478056651b7a397121273436120, exclude, exclude, exclude, exclude, exclude, color 0x9827420b41309858b537a1475694587598a2bab012143537210, color 0x30584677ba89125289701456678054a6529780b112363934210, exclude, color 0x06988456637b47a24655b37238015747b12a8a5112034238160, color 0x7b98054a32769b9a5b38935a0875462a7b81960131012528730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6374824092bb9559a67293a51780657488b971651031012582630, (packedPaletteRows 16 0x4d0056020e84074088a0124a0124809202a88414409e1215048b8223b082d8054a02)) [(0x51293ab4ba66a9385689244a83106584726981457401312082630, (packedPaletteRows 16 0x5d002e02128113300b94054482a2215104a8815c302e120101476103b021d804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x923649774aa45ba73258953b16574667a921414001312562730, exclude, exclude, color 0xa4b562962159381017449a585946a836548798b102323034610, color 0x87a6043814b7516524634857068547694718b90231032572130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b31674a3967893a256194078a7525280764196aa621534024130, (packedPaletteRows 13 0x17c009c085d402e90174208a045d012e804324068843c10a60286c08)) [(0x026a8517946674a5b374480b5482175b0623b6851921313032640, (packedPaletteRows 11 0x5e080a9011300994044482220930c098483c05298414c08))] [exclude, exclude, color 0x2794a62486013a795193534a79086537b58a25a031462192840, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x59307a53488064a2a597805ab137408976859b9141232721430, exclude, exclude, color 0x085762bb461745a537a8724a16a680b29178669421313032540, exclude, color 0x016758a548712b3a6280a84275a720563b16569421343038140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6ab1031a985376276585ba4839550684772568b1b901232721630, (packedPaletteRows 17 0x15c004c044d202a8409408aa025500a6500111048841c3026120904846805b082d8108c02)) [(0x5381a3494a697827650617649837506488215649b901232721530, (packedPaletteRows 18 0x2b2007480a98024a0224055140a89054442a2115104a8814c30121213044b68043082d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78a4b8b760326754016b318750684712547b809351232621530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61284325393ba7ab9174293a4b6067548b7a49855051062762130, (packedPaletteRows 14 0x27080d8021a0144a026480914008824c12260895024b8094308218104c02)) [(0x0a27b69b828674478519058312a34806765731b85641325031420, (packedPaletteRows 15 0x57002aa013480aa1055012a804f280b8905c442e211710428601c091a024ac02)), (0xa13784675926342795451b386950567485b21786b901032821730, (packedPaletteRows 15 0x57002b08158204c0856022b00434089920444826181304498212404998116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32a548560925495b186a6498607185b1672a97b102343136240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49076341a8938a7526751596893a47506485489ab021032621730, (packedPaletteRows 9 0x9810aa404d0826808b202688434408e1803012)) [(0x04a993b783b3b54a267517647481965074854869b821032621530, (packedPaletteRows 10 0x34013500a98044a02a4053120988244300e0903012)), (0x9178604a8355793b2678ba163b57a085647a19854521032621930, (packedPaletteRows 11 0x4e080f010340879403c80ae220d108688144242e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03793a878b9b31675286aba27665084786279ab512031912530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71b53089458027a32675981ba69897b4559b14826431432021730, (packedPaletteRows 9 0x17a007c0115082e600928098480411160851024)) [(0x7ba530698a762843267504191a959704849168729831532021730, (packedPaletteRows 11 0x56802ea0114802a105d01128055240490134301a090d044)), (0x3516704a26848927a7b8b41a69b0856478ba46359521023731820, (packedPaletteRows 13 0x78203c082d20168403202b8883c421e20490c0b84824122a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x975b2308973a95bb4a825a4a988176182364b06413012412350, exclude, exclude, color 0x5a6b930287468254683b974904875638b951790121023163520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x071765b396b26a18a4b80a34a8784a0b953187b24921362025160, (packedPaletteRows 10 0x2f020f4807a022d00a6500b20268844c3022048b012)) [(0x567620a43b89738ab64a35a81940756488b4a1571431012572630, (packedPaletteRows 15 0x164027080b8082a8035201a8053240b89014440a20530c048484c11260857024)), (0x591830ab7ba2379665ab19b638a0765488a197b64921032621730, (packedPaletteRows 9 0xba005c082e021700534089a0245008a0855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb250714673264986b994a517958086547695ab71a531032421630, (packedPaletteRows 13 0x17a00bc2046082f02178082a100d020a804f12008821c300e0913014)) [(0x7a1850485327498b5a2617b5186076548942b7856031032921430, (packedPaletteRows 14 0x1f040f8089c0125202a8115404aa0124a006405710898811c300e0913012)), (0x45a330b95769a38a75689a9718408654725a71b41021012672530, (packedPaletteRows 9 0x9a009c045d202e500712038881c421a1205012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x948800427561725472a65a56389369a58a3751646a21034138720,
    color 0x43678802a4539595a7a7161276a0597385a964136921024134520,
    color 0x762938474955480a358a2096a9137076948654278a11312026430,
    color 0x4728538a6343094a98472a17a9168675917965285601532021430,
    color 0x07482926a6798452378a2a095a6457098639a4715611353031420,
    color 0x432693407a8a67848576a558193067548278a5969011032521430,
    color 0x7925038a6374562845369a28769045768a9687148a11023143520,
    color 0x923180497854a6a265561447a85056847851472a6a31032721930,
    color 0x8943a0676840953727343a1975196475890258465611282021430,
    color 0x073419a838a5398625a2759714856074828976a14a61032521630,
    color 0x97561490463785486a5a76a286903247837a45128021035132460,
    color 0x846902586724899a3635972794507564863187a4a411023531620,
    color 0x80a763197a849503267514a63598a087645214799a51232621730,
    color 0x8a1790843787903a25674615539a66547a2465896401232521830,
    color 0x039438416a8a967427561a095a3765048421a9855681232021430,
    color 0x0885136963739a45654279741a89a06485a96821a721032421630,
    color 0x548771a0668154a98426953a629058367937562a4012034237810,
    color 0x3a1509937a94382867621a8795607654854168277641032821430,
    color 0x34057a92a6498a3757162645832566705485784a4012031812730,
    color 0x9407863471823914385959a66786705484586273a012013256410,
    color 0x430918a47863a56267527a95138560748862a941a021032751630,
    color 0x8667305a79495246a708235429843806a23486a7a912151013650,
    color 0x8368704a9a59362756a2173519806574819248a55a41032721430,
    color 0x437024a9368915368725a45413a056748827a5461a91012682730,
    color 0x9318763a424a3586257246491a8560748a5479616701032821530,
    color 0x18604a784297358a97a2163619807564847258a99451032621730]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2180] treecertify1104_2180 (by decide +kernel)

private def treecertify1104_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0b39472517a482a927646985a673940865aa96375612531031420, (packedPaletteRows 15 0x5f000308175001a405d08228117404ba013cc022210f104486024108d8110a40)) [(0x024b3876a18692544792107569b385490679847b5612351031420, (packedPaletteRows 19 0x5e802a9005408b98054a02640511408890444422210d0c0a84234108e0493012a6105302298092a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x013478aa4690797266985a26487593a03954a56212531031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1937465bba327a38892a0445b89a8563738467595602151014320, (packedPaletteRows 18 0x704038026a804d2026808f280292014501a240d11068845c302e1085048a80a5b02294810a02)) [(0x3276471393b0b7258596baa26594b86791a59b365601421041320, (packedPaletteRows 16 0x3c101520228415408694044481e220f10878815412120492c2076043b00a14808a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76a6234897385644958079371a51697428975a4101232051630, exclude, exclude, color 0x813474b709a18a28b7895a47b5a3742748a5b56301252024310, color 0x78044275689236a614aa8297588a75365634736103021517420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25778025683b4931839b9a4653048961b1a3b982a915042142350, (packedPaletteRows 13 0x178405a1004c01a500f24079015c302e090301276103b011d804ca02)) [(0x30b1889775427046a97b509abba3289464586a376012135235410, (packedPaletteRows 15 0x26008280894021940445022240b110784214120a085701466105b00a1480ca02)), (0x7144562bb58a609193a8508b2098a4b2638925472012313635410, (packedPaletteRows 16 0x7e003e801f080f8207c02050112601524068903440aa1811048a8212c05118414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x403854aa977a49839a560562681047971683a10212513236450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b1a34759a2187938320658a27943b05a3794ba15624591014320, (packedPaletteRows 10 0x2f8015a00ba10350212210f08468243c091e0290a40)) [(0x09163a4b32a1873976208576249b57036b7349615624591014320, (packedPaletteRows 15 0x5e00aaa011408694054502a2211108a8825440ae0857012a6045301298050a40)), (0x6235a0699818467a457a1894337485069a578294b912132032610, (packedPaletteRows 10 0x1b005540259802c90022216c08b6021b00914816a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3685405b46794874776a9b90325ab62597631b9112031236540, exclude, exclude, exclude, exclude, exclude, color 0x0a36725b172743a8b49357a95940817a498b598112832045130, exclude, exclude, exclude, exclude, color 0x044329798578b04ab85157839b7540b75849356312192032410, exclude, exclude, color 0x07a8240735168465b9435a76b8a954832694a69112032532810, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62537875a989ab516a0678495438056971936475ba24121014320, (packedPaletteRows 15 0x36020a900540839801ca00e481112088884440aa1096c20b6045b012d8052a02)) [(0x1274336aa3508979a885b584790578ab6684795a5624121014320, (packedPaletteRows 17 0x3820bc040e008a90054089a0234808e241710838821c40ae090d042980a4b082d8046a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x65995a7327471a50628495436058971736495ba324121016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83b626938a539695708729b191a567b345367a7105218018620, exclude, exclude, color 0xa3852a19244b54503b84615284a9673759b247b101623083510, exclude, color 0x7643829a5b7618906b5278904a8637187643589324121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0638975334a196a7b28674a5b18487095362a8395641252024310, (packedPaletteRows 15 0x6102f04158089a8035201a810d402998044a006481312098845c091e0256c08)) [(0x0986253845a369485417a67369a1740658bb2a788912032712530, (packedPaletteRows 14 0x2690134209a024d0092501710238600c112e0843014b6805308218114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0352740a1776b24b4258a5368a8763a56ab8449112034831720, exclude, color 0x3274685a977a63889a11b39490671b486429bb8012132042730, exclude, color 0x036772a27685b84a669a3586b54083724b57859121031832760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x047b853798319aa2946039618735a408928a96735641252023410, (packedPaletteRows 14 0x2b040940289805ca02e405111078423c091a0296d0076103b022d8094c02)) [(0x037b85499b62b7a12760495267463509b18946575632151014320, (packedPaletteRows 18 0x2b04115003a401d080e8051300b901445022241111088844441261815024a6803b02298090c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0387948a966359b658b2356845a08b292b59656141231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x14040728a7256b86359a72686a517875168a46a332014514320, color 0x249039a4a3a8b8931b7546760b83a938b469a67101262824310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043727a5865489196389b495797a0635438296a556121a2042310, (packedPaletteRows 14 0x308178084a105d0212804f28069201c80ae210d048880a5b08298090c02)) [(0x27360a85b307ba198798a5b61b7456830486a35b5641252024310, (packedPaletteRows 18 0xb0415808bc0216009e90034207a043d00a2500724018904c440e1817024980a2404a58416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0729a8924857a236bb6a7582691540a75b79a56141383031420, color 0x2a3113b7709ba697a96b567179653a485693756041252024310, exclude, exclude, exclude, color 0x0b1a473b97517282065a72485ba037836451b56324851014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b8259378646175a478941356b5740983184a973912352012860, (packedPaletteRows 12 0xbd0006102b04055006a105cc01e501720228812430120915024)) [(0x2107b943a7b839743698567b8a2683095a7981b44051021651320, (packedPaletteRows 11 0x16402ea015480a9405c482e2217104886034211a0893012)), (0x0458152493a37205248ab8a37b476a348508b6a36912671071520, (packedPaletteRows 9 0x158089a404ca00e480b20218884c30261097014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x049a428386587398179765646750b13825761a6132042152340, exclude, exclude, color 0x03986726837b9834519742a825904368ba86459412571012670, exclude, exclude, exclude, exclude, exclude, color 0x63820a6b690753879585754681b95a404b51894132912012360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa810031945724b737b385697b413ab947b8735a46921025425310, (packedPaletteRows 10 0x2b4015820ac044520228101104b88114120a0857012)) [(0x761003789b72a413453956891473a45b7a6935b4b421026526310, (packedPaletteRows 15 0x3e0823010f8026a402508228115402994054808220930c0984214120a0855012)), (0x310a72b9973ab732b69456294a640b93767381548051021651320, (packedPaletteRows 7 0x15021e240f108a8602421120895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x12930987540723889b2b584935ab78483a75b56a42151014320, exclude, exclude, exclude, color 0x87740a8369937a291066517895a037238695a56141252024310, exclude, color 0x093868b569b43b7454a2489530689b751932856121727021340, exclude, exclude, exclude, exclude, color 0x8030a7abb487937b9566978aab638716873549b251021651320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab3756a3941879662188091a4753809629384575641252024310, (packedPaletteRows 14 0x2f400f500aa4055082a8095402b9805ca006481720278903c420e1809014)) [(0xb65a10a62373492a435778a479573486a87139560621021451320, (packedPaletteRows 13 0x17a00bc805e102f04138048c01352026809140289014c21260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1864a0534b7089232798b5697379b568a79a865b5632151014320, (packedPaletteRows 15 0x56402f01038024a4045021e8055300694054502a241510848425c1202088f012)) [(0x0b74a5989ab276b31260492783854706a817a35b5632151014320, (packedPaletteRows 13 0x159004a045d01228053280292054502a240d110a8844c3026108d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x057873598a39407a88b23a95429a5b70ab28565141231021430, color 0x08a8640465136a96579957827318a534a915859212034234160, exclude, exclude, exclude, exclude, color 0x798a32535a2048147506a497057186946a4578911236206a130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0658482927396b710729a84965b03893b861756314521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b98378ab0a652a97b58245674b90785a16849b76521421041320, (packedPaletteRows 12 0xc205d0206804730099404c900e280712038820c4092048b012)) [(0x3b48a7975063827965802456750836947173695b6521421041320, (packedPaletteRows 17 0x78209a405d082e81174041a0154c0265009202a8a054482a2215108a8820c40960291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09341985980a873452746583579460561783b65721621041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6259a72a378078a16506874954380569718364a55934121014320,
    color 0x0962747a586a356489527032a594839706aa49766511231031420,
    color 0x96a7021332824587a634564879a35498715867348701021451320,
    color 0x9286a7a08345134936484945605936718a3692817012052152340,
    color 0x127732848a5a86799a35654923096758a4958a365604121014320,
    color 0x7439806435a5a1879803a2156249a807686a29476511253023410,
    color 0x0124378929765a8974567a428985064a76538174a431021651320,
    color 0xa234376554705618728980965a3401897a59742a6811932024730,
    color 0x03476893a59a0792a18a751492985437043627595611256024310,
    color 0x09a9123883450986755a4867a734956a0a7136896521241041320,
    color 0x348a798a390835721a60a574104356a87295687a5611252024310,
    color 0x95500268a3721346639749872a93685974a463577a18021418520,
    color 0x63807419493a2137958a561a78480a93739675840721026426310,
    color 0x57600267a9331947483a2845683a945179a213847916052412360,
    color 0x347669802a94183654a59a627802745695274a910718031512430,
    color 0x0945128737360a376995687a28a367940a4193865621421041320,
    color 0x07a823732349052987866a9584569873093548675611251041320,
    color 0x745648a236780365679305a95742a8049533897a9312141012860,
    color 0x23a83a759674098a5149068294750328717862357564121016340,
    color 0x24854097a8668a2973a508567397a501697613545612194014320,
    color 0x5785082aa347963864693496a904761582a891454612032152730,
    color 0x378423a6a59796192794654827890453641635875602151014320,
    color 0xa6738939867402413a068957a9043a86718764355a24121019320,
    color 0x83205a3677839a19a698654720794853aa1783645642151014320,
    color 0xa540a82390832a37567562795894357a0938471a5614921014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2192] treecertify1104_2192 (by decide +kernel)

private def treecertify1104_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x073a462b196910258ab9848749338147690469735612575034120, (packedPaletteRows 17 0x15a00bc083d402a5015240a90134481a220d108b84844120e0497014b8091b08298114c04)) [(0x0a374269416817658a390897b8318749036b93645612525034120, (packedPaletteRows 15 0x57000aa009480aa0455012a804f28089203c808a211304888210c092e0256c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41385ba9877942879b0813947b72b3a9a926756012a31031240, exclude, exclude, exclude, color 0x516a3256a974a5898612437937845a9079463b9012421031520, exclude, exclude, exclude, color 0x043462799b0651ba97487b96382467907963b56121535034210, exclude, exclude, exclude, color 0x03347891688105a6924b7463a81476b0476b356212575034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31775b34a684a684a9087992b1569487a29465735601213023410, (packedPaletteRows 14 0x22841730079401480ae2811120b8885c40a6090d024680a53081d8112a02)) [(0x83594417a65b69679503a7127657a9426294a3755601213023410, (packedPaletteRows 18 0x238011a008c1046042301118023a405c900a405714048905c122e0897042b6105b022d8054a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x89203a6a87483356926794565367816a7925879101042152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3958724a71bb404985a08562a04b7a63118a3b595612325031420, (packedPaletteRows 13 0x158109a803d201a81134048940449006404f090b8245b0129804ea02)) [(0x02485b144869a7539aa60b1657958ab423a725486b21313032410, (packedPaletteRows 15 0x46800300975002a405cc0224813140b8905c409e109304898213c091e028ec02)), (0x3a58714972664049859085b1904679b3228936575621315032410, (packedPaletteRows 14 0x2b80155007a4055082a8115404aa0144a022480520268245b082d8054a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x41365679a874a39482097a7682496a879243656021813032410, color 0x7246b1448597a539656165a0589647367a549ba021313032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89413769b35064a2156a37ba54573986b2954b735601272023410, (packedPaletteRows 19 0x47002340118208c044600a6841340819805ca01a1209084082224091a0248c20b6045301298054a02)) [(0x2184795b673064a9b879b3a653497b86a85493765601212023410, (packedPaletteRows 19 0x16082f01058021a80352006810740449404480a6281512098845c1202088701488095b080d810aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4213ab9685a85976a7983926095847365ab9856102321031420, color 0x4172bba783075a2469b85a12824b976a3578256301616023410, exclude, exclude, exclude, exclude, color 0x29197a4a650387107b459760439b5a473a65956153262024310, exclude, exclude, color 0x98722454a90a6b579355ab87875139ab46357ab101214074920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a5742b663908787980bb724540897356394b8675632121014320, (packedPaletteRows 15 0x57002f0103802aa8035202a8415408aa0255008e4049084b8242405158054a02)) [(0x51687ab4796250359864b48160947286a43795b26021313234510, (packedPaletteRows 17 0x178085c02554002809130089404480aa2813110a88454409e1205048080a5302198054a02))] [exclude, exclude, color 0x3986427184a10760589287596957815719684b0412323534620, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3840618a945907627951957a5a78909875a2460421313234810, exclude, exclude, exclude, exclude, color 0x7685594451092042716387a30685792a4876380312162734510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093717684a6840248a3958b2195a8547690643a75651213023410, (packedPaletteRows 16 0xbc0456012690174089a013c902e2107090882444108a049501468093b402d8416c04)) [(0x0a6b953878357b8314281434b286720945347a361921091462580, (packedPaletteRows 18 0x2b8013500aa4055082a8115404b9402c90262813108988114241a088b04268122b4019840cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x015a60836960a4389b85a94a1b79846054b3989221215b45610, exclude, color 0x0a7852378a457531482943a82690538a658a339121671062570, color 0x247903475a678490a59a8175836a4057ba64856151262023410, exclude, exclude, exclude, color 0x013753a89688476693b7281528406a95b694a56451213023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347a198a6740b4870839921a5205846a7693b4a55651213023410, (packedPaletteRows 14 0x2f04174206a0144a01e481712068813c121e084502468093b022d808ec02)) [(0x093a81647b60748a397812a652854a76047693a55651213023410, (packedPaletteRows 19 0x4d4026900f4209a044d012e480920288a04442222047090b8245c11120845024b61053022d808ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01267847746b45a2906a38158a506b376a28556451312032410, exclude, color 0x092a1473b90854a9817a922837a490738b5a256341515023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b825797868a343a61709342a99648507363b78a912621041520, (packedPaletteRows 10 0x2f400b4203a044d011e501724018880c24220913024)) [(0x03a8856b6a7b577391173b94ba22650834a564a84921421026570, (packedPaletteRows 14 0x2b40018108a801d201e840740888a0444822210d09098245c112e0843012)), (0x035845a979a97864831708832b4a6723094b67a92912621061580, (packedPaletteRows 14 0x2b008950049802ca016480b20218882440861213048b82154092a0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0536579a8498063b27846149367651404765b29812312017530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07941835a678b6278439a562b75408a67b3489765651213023410, (packedPaletteRows 14 0x302178021a80552026501324018845c408e1209084882424110a0497012)) [(0x28a3643b348047791810ab97615b0a84648975635651252023410, (packedPaletteRows 14 0x2b40058202c013d0822810d300a92054809a241310838424c122e088f024)), (0x2a63105897a04747b9896bb81a57b685035894675641212023410, (packedPaletteRows 11 0x16082f01058029a4055080e804710288484c212e0907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x062715b484ba805493786398b463a7920b3a69423921515026410, (packedPaletteRows 9 0x178021a8035200a480f110188444212a090f012)) [(0x0598b51748a6492478a7051a7864370a273a26843921315025810, (packedPaletteRows 15 0x5e402b02175005a015cc026500d24099015c502e2417110b8845c412e204d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26317b884b04649859037a97409b7678694ab56351212023410, color 0x3a47081ba30858617a69b6897354a0623b47856451252023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a3724596b89601a48b5b9275854637b071658395632121014320, (packedPaletteRows 11 0x5e022a90154088a023d008e6009090b8244411220489012)) [(0x29b9153a4b704768a805378b5705938ab83754695641212023410, (packedPaletteRows 15 0x5e802b02058021a804d2026811724089013448062115090484234091e0295012)), (0x236315984a9047a67805971a5b053789a89754635641212023410, (packedPaletteRows 13 0x178042c011d200e81174048a0134a02e208908498245c112e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b23586a947a52879a367a1848705a92238796b5641513023410, (packedPaletteRows 12 0xbd00560803021730089404c901a210f09048424c120a0849024)) [(0x036217b84750a528893527168485972b093ab5425641b13023410, (packedPaletteRows 10 0x2b04074809a0134a01a480d202a8903c10920491012)), (0x1275046a3b69398b87a9a462790b68a74489a7355632121014320, (packedPaletteRows 12 0x1c10560207004940279405c9002280111068485c122e0847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0247676b81b3918560ab8526a1b540693a59465142323034120, color 0x01a288a664775393802972159640a74379a8656241913032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x083157562709528a9387684879356062847b556341612023410, color 0x18426785a709508b4b527640b86537375b48656632121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a4290788247a556120265978424839607aa56386511935034120,
    color 0x01365857349a40946a793682715a95620278a6955641213023410,
    color 0x07246389a97354654729644565730689198632758a11082152340,
    color 0x063858519a4469148aa6a276579405a28279a4855631293023410,
    color 0x23a94043a7867858097578165435a6078876a5435611262023410,
    color 0x285a7694638519489017431a73a67945858793647401262023510,
    color 0x3485179a6a887094650937a216570549a28a38955621213023410,
    color 0x91780349697625a8a0787a3198465a0733286a795641212023410,
    color 0x0a751497436258264286736a869805a7196385478a21034139520,
    color 0x0634858a778645173a06928a5297450a8a7423955611293023410,
    color 0x3915873a968049a4716805721652054786aa25735641293023410,
    color 0x07a8341989794a2a58630512a7556a098793258a5641213023410,
    color 0x2865849194a04719a6a3057a5705368494a795685631272023410,
    color 0x7a659384a594a046091382975204a8795387259a5611283023410,
    color 0x35429a45657064a80875871691072489a7968142a621313032450,
    color 0x3895744987a084650a6362a95205a6498a9423655611213023410,
    color 0x2647604835603775839a575432a8379456095a64a912121014620,
    color 0x98251736a5447074683a5862195a478268349a675601213023410,
    color 0x27587590346473946a8367a8906145839698421aa012012315470,
    color 0x6479139438648a957875a21672850794687325695601213023410,
    color 0xa48520694530658a7938932783894675067348955612121013420,
    color 0x1485973a6496a95873582861a928a456067324895601213023410,
    color 0x170839385a646297905779618835a904625476935641282023410,
    color 0x7a1034368695a278857a93a67085a746327839a65641212023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2240] treecertify1104_2240 (by decide +kernel)

private def treecertify1104_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x017a3499ba3207695783a1b29657a2b69404b7a95641621021430, (packedPaletteRows 15 0x46040ea007140389044440e2111090b82414109e029101286402b081d8110c04)) [(0x815a79b3461607b3860b4897a3540b851a2247865621356024130, (packedPaletteRows 12 0x8c043d40068405402a9801ca02a404f12078883c4126090ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x084a4b37b995183277904b5a38485b922987b56121357024130, color 0x05a976341840928ba173a9b772a45860647a856831251021430, exclude, color 0x25a648477a64965039558734960731843a69887101212923650, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x987a2454135407769810685837603596847b67956a21231031420 (packedPaletteRows 13 0x138109c044500aa6015240a90114480a2107042b8095b082d8116c04) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6398245a70a51475823691847b5184a7a6534b4021816036520, exclude, color 0x0b4a571847589932a9a75ab23814705b89ba556221389031420, exclude, color 0x75ba4541367659210682967b340965a7b394596021231731420, exclude, exclude, exclude, exclude, color 0x34029541b6a45ab671068673b99063479a47575521231b31420, color 0x83020b4164975a6981068b9839856047748b595521231631420, color 0x9a624541348076a10688569a03986547a896578521231031420, color 0x8449653760465827085293750354697157986a6121238031420, color 0x64a5413a7458952106825a79539a60477346597021231631420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0842659351678304a3741937b73859786202a7b85641251021430, (packedPaletteRows 12 0xac105e021aa011420ba0424809a240d11068844c21260893024)) [(0x07928a465b338b044387193aa79b5258ab0b5a985641251021430, (packedPaletteRows 12 0xac0435201e8051300694044421a180309068421c120a0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7635b9965843b57148380432b369b87654627a9021121026530, exclude, exclude, exclude, color 0x07a2693514937639b183a97a56ba9520256a956441251021430, exclude, color 0x0337a695179036278183a8795a2986a0a628956441251021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49183a6851772a0329686079b98078ba951a2b685631532021430, (packedPaletteRows 11 0x26801310098404c10260126804d09078243c109a0295012)) [(0x016723093a8a63475468b871798358a497647a598921021561320, (packedPaletteRows 15 0x56102f02018049a402500a6500920228a02c482e2217090a8241c092e0289012)), (0x08273b8b419a549349671807768927480ab64b795631231021430, (packedPaletteRows 12 0xbc4056102284134048a0154900a4055140a86054121a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015875a43672516ab4970864a878643501aa83923921362028170, (packedPaletteRows 10 0x1ea00348049402c809e2413110486024242e0493014)) [(0x01b74656371a69848b2835945a77540819a5b4273921062a25160, (packedPaletteRows 12 0xd005610268117280b9202448122213108788254302a084f024)), (0x013876223a5957045447516479a864a9270b943aa921891081250, (packedPaletteRows 7 0x5d008e601720268245c10a20497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x273558ba29b75166704596b2409376588b639a6934121014320, exclude, exclude, exclude, exclude, exclude, color 0x749083637120b6535987484a97548970a478256121362024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x391827469a7504496b7058b516204b9567184b965621323031420, (packedPaletteRows 14 0x2b0807820bc044d02228043280a92054502a180f090a824541122084f012)) [(0x01742a9b6475ba8345a9076578298b740a135a9b5621323031420, (packedPaletteRows 12 0xac084508068113404b9403c8092280d10898423412120853024)), (0x41382b594a790879a46081b5892037ab68989a4b5621321031420, (packedPaletteRows 10 0x2b08178084c021c809e240d110a86034242a090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb527458973a129a3740651968b8a792337859a5012814034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa478238265b987b107674b2963897045b953856351421041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x48235979316209a879a61a87a853676a589678455601321021430,
    color 0x582340748196a052765410877a40376589494876a921321631520,
    color 0x2134526746890a82384791678938a759463a93685601521031420,
    color 0x497135872a4856019630765684708369a74a47386a21252034150,
    color 0x312655974a3718a9764a8528935908a1257847a95601324024130,
    color 0x536305748a9694a2927314837a94380295147456a721056168230,
    color 0x043836a847670a6918a5797a89392a51870297585611234024130,
    color 0x832a643599740a738a2087a9758041786594672a5611562021430,
    color 0x02798856a6270494a678a1a31291a497830395a65641326031420,
    color 0xa370678375482539586994a149a51159086a76450621032127830,
    color 0x076573934189348a2a541809a96572a70958975a5641231021430,
    color 0x08477a914959384a29788506a65a24580696527a5631231021430,
    color 0x077843934a183a06a86579a9867926a8170256945611234024130,
    color 0x07692a5424376a8a94a809923753549706176495561123a031420,
    color 0x3a759183620a89942a8207a71350976a4516547a5641632021430,
    color 0x148243667893970528977591a3582754862925485601631021430,
    color 0x25573a843960697a8475a802698703685199813569121320127a0,
    color 0x377846984516a439a2987a9315819a06745246595601232021430,
    color 0x856459143289630a3aa0852964808a39264347567a12125064310,
    color 0x187234543a8a7187562497a59836a7052189268a5601634024130,
    color 0x2473a159a986073756098265a7180796a45489575612312032410,
    color 0x623a7135a80569a78409589518228794a51798465641326021430,
    color 0x8378a97a4026983a266801a913710746a892694a5641372021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2306] treecertify1104_2306 (by decide +kernel)

private def treecertify1104_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x37b5b561264967a567a405182a974a472b9829b74910323031650, (packedPaletteRows 16 0x3c100d2022805730099205c440a211110298600c2122084d024a80a5b20218410c08)) [(0x4388ab7672a015389a642b85b9a671739567926a5630412012340, (packedPaletteRows 13 0x98802c0826020e8403404694054502624170487809132021840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b53296a9373468a835948b6458a7196b879207110072612350, exclude, exclude, color 0x2957638447605854906577a36835196496438a4118232021970, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49ba247ba3275682a90367691ba165478357ba915610253013420, (packedPaletteRows 18 0x1310098204c014d20228413404889014420e20570c0b8485c211e090302486405b0821810ac02)) [(0x8a7324b92570567ab9653ab1678134769439a6175640215013420, (packedPaletteRows 18 0x2380118808c1046042f0111802aa805502068085300394014480a21130c0b8245b08058112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1a5742923407689138a2465848b569379681456630251014320, exclude, color 0x84759462378195390a5a42870a4976318675476235121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34a59b7672460818547ba3a581909a7b8b7243598912123053410, (packedPaletteRows 15 0x1f0012900940499805c80a624050c0684834210a0917042080a330819810cc02)) [(0x7120ab5355837496386b37b38968962b125746984910027621530, (packedPaletteRows 16 0x7c100d40068103402a98054502a2415110a8845440a2109704858222308098114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x83774ba5469459103ab1ab576a45b992643a756210163023410, exclude, exclude, exclude, exclude, color 0x9b8647a956418457a85378a9ba4369435a97605110035632410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a06685b2981a42373b9583a256a88569ab374564b10021316920, (packedPaletteRows 9 0x13a007c103d080a811728078905c3016120f024)) [(0x47089268b54a2186b567135727ba368371a374565610025314820, (packedPaletteRows 14 0x2b08098104c044d4026601524098a04c48262213108388154302a0857024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3ba13852a969178967a8b9175823a9b58254608210036562a30, exclude, exclude, exclude, color 0x40213aa52b638278967b8412658a45363654757710051461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9203397a4391548787bab24545678b93a5a7b2396b10012512340, (packedPaletteRows 8 0x8c1015202a5017110a8600c1106084f014)) [(0x6283a76b89714985796457264569b473832859a40510012412360, (packedPaletteRows 15 0x5e202aa0054803a0154c02e5015120a88854420e20570c0b8480c1106084b014)), (0x920538aa2591647373b558964656389a7b49328a8a10012642310, (packedPaletteRows 12 0x7c105e00aa900f420b9010c502e20430c0b821340916028b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2391866a4347895a358a9456a97586876a93176010242521340, exclude, exclude, exclude, color 0x4657285279b375687532a48ab841ab18b3a4706310012412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a34abb76201768623b8a8a13b18345798b47a65640216013420, (packedPaletteRows 9 0x58089c013d0226805320298815c21260847012)) [(0xb5649b327a5728a91606488a6254863573149865a530121014320, (packedPaletteRows 16 0xbd005e202f08178108c045e0096a00548079203c50262413110988424211e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3577b546458136a2865a6849b3768481a63270a120032427150, color 0x5694a4289a61746167573a522734588794a5302310021593460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba06968357813447ba15b65281a6472982a947538310023726410, (packedPaletteRows 14 0x2f40178404c105e022f004b408aa021500a6601314048904c4416210f048)) [(0x28056b437596a493654b15b7593a26b7316483297a10021321650, (packedPaletteRows 9 0x98102c0445402284114088a025421260489014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x342513a8697076439a87a89447a7a523129136876510528021340,
    color 0x781a62853a4205381976a79247a3967a84837a156504621014320,
    color 0x74103385691a945845986a32a712847638a294676510025723410,
    color 0x173969387248563a56047952649a43786498753a6520121014320,
    color 0x456538692340374687a9295a714a5695814a7298a810132012630,
    color 0x172a35897344a849a60672a8625846973538947a6520151013420,
    color 0x23a5976860473976544185a34586145a9579416a8910232021630,
    color 0x27a93815336519a79804a71865a58a739934a7856540212024310,
    color 0x5801628395727394a6738456926714a8691364577a10025418320,
    color 0x81075289a5646573357a2968a48914a87129348a7063012412350,
    color 0x52064972a3473819a7439825456371a8669a38578110012562340,
    color 0x350a7394876568a145698a91264285764a2654938710023423510,
    color 0x560445837975643a8781a6a973229536772a61836810021321540,
    color 0x4750882371935a9867a5697a8946148a731964720623012412350,
    color 0x4805728265a927a85791a4698a6936715a8365473910024146520,
    color 0x73059536a4828763892154a76454951783284791a710062124360,
    color 0x1a68492293407a659245a7a567875a16981753465630213013420,
    color 0x28a636569374791554538a85792741a6992a87610a10023123650,
    color 0x733915485a7631a2686a94981a5486930249a6855607212024310,
    color 0x75049634626853492a681783a74a95184528749a3a10052127960,
    color 0xa938784569184247250527631a7173a69784a6535620615013420,
    color 0xa389742690485767439825357617589a629854675610312012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2308] treecertify1104_2308 (by decide +kernel)

private def treecertify1104_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01247988431372b5b9746809a599583a0212b5875631457021340, (packedPaletteRows 10 0x2f04154081a0134441a1215048b81234050a0254c20)) [(0x217a39485415ab097b6a908b456680b739aba6810931252821350, (packedPaletteRows 14 0xb040d8043a800d012e805528058a01c481a1089048680a4c0491900cc20)), (0x21983a5b45708a499738706a465537016a8a87316561242021340, (packedPaletteRows 15 0x5e200b04174804a041cc0225013120b8605c242e108b024580a23202d8412c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0958a4143a857b983470872a324750a9a7b9256231158024310, exclude, exclude, exclude, exclude, exclude, color 0x58402932979b84a462758ab770a841598475ab9113032512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0147a8565b886192a32904b6a3827a056473ab285631514024310, (packedPaletteRows 11 0x4d081a5013120a88824408e109104898125b2029840ec02)) [(0x02749a6391a17875638a07a8663485029b8954325621517024310, (packedPaletteRows 19 0x5e008e9005408ba014cc00e501720298a04c482e204d084a8245c109a0297012b6405b080d808ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x079648431617875832907896859024a42593656321517024310, exclude, exclude, exclude, color 0x247ba1780a949a8b8036518037b45a37ba98556153212023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58a60487120769387596a4465a42781901354287b721313034260, (packedPaletteRows 11 0x2e04170091408988854212a0895024980953082d8092c02)) [(0xb8796201608a457358a0544b7260a794834a59625921313432610, (packedPaletteRows 14 0x2f0817820ac085e012f00434808a0445009a600d1201860542415840ec02)), (0x3894b061604a85674a987452726a47980ab789627021313b32610, (packedPaletteRows 16 0x3c101e0086900b40809202480ae2817120b8881441061813090a8092b0815808ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a18354937a45378746a570b6b226481053b59a48921929021a70, (packedPaletteRows 9 0x7500aa020c808e240710248602c24120917042)) [(0x0468795b32a253b794ba1739a368670593a596ab3912821081520, (packedPaletteRows 15 0x5e200308018104a802520128109404798034a01e240311078810c242e1091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07984b4356642a467870168b25ba9084b598a39512921081570, exclude, color 0x018a79938468784b5473b2a3b590a23131b9a79521027321580, exclude, exclude, exclude, exclude, color 0x279045167b9b3648b80794656319807ba637157351242021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x436b074731aa73689865b08424b89603115873265621525021340, (packedPaletteRows 13 0x98404c104d08064055140b8883c241e1095048a8225410ae0297012)) [(0x0a67748b415123ba895325079b54580a9389ba745631812024310, (packedPaletteRows 13 0x178807a8055021a600d280692034809e240f104b8485c21260905012)), (0x0a37948641912b7389532507b9a4580a9782ab945631812024310, (packedPaletteRows 9 0x155006a405d021e804d280390134301a120d084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a834554a246728892703b7a9538107a7384a161921516063420, (packedPaletteRows 9 0x15a00ba044d010e600f10298425c12120893014)) [(0x0868a691347264899b470857a75346089b45a7323921132027610, (packedPaletteRows 12 0xbc01554022811140219403480aa2415110a8822c122e0857012)), (0x0847b59249b36207937821a7515a4397053b17896921458081320, (packedPaletteRows 8 0x1a021c90124057140b8905c442e2095048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3587a0a714962a2675846509486371863a97220951042148350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38740a69a10984b67469b246528b976105b9217aa712383032140, (packedPaletteRows 11 0x1e080f00494082a022d009e600324059012c409a120b012)) [(0x4918b647b20786a5b2670987a034a897b39827b45621136034210, (packedPaletteRows 9 0x158209a804d08268107402194014110e084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32a8467b671591678924bab491803a9ba37488a012347032160, color 0x430978652615a7aba647b9a560b32993564b280112034234510, color 0x3920058974675b904724656958401b5621b89ab112363832170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x852947069433a687a3947146505398176168739a7021052152340,
    color 0x781305768252416936a984497953018475a784360612026435120,
    color 0x5a369759843487278316954567068139a3217a588a01242021340,
    color 0x4a853479a6329a0487350261678701a5369329675611542021340,
    color 0x08584a374397051a67a29869a9378a62039275845621154024310,
    color 0x263a9484a87503398570a5a5905239a7848937265611124024310,
    color 0x23977846370891a3181a0764508a65379958a3645641262024310,
    color 0x5604a4881262731a49a3789367530964875375469a12021576420,
    color 0x299734574380a39658a6a07146560a8358351a766511242021340,
    color 0x39a47a31538687099a78029a580546a3727895345641152024310,
    color 0x088746394751320aa762a8a9775a83960394a5875621514024310,
    color 0x957a04843369786389582a465803a915712753a9a721042152340,
    color 0x25a8654137308a9a738746465103786493687a416901252421350,
    color 0x56276408376758a4a48548359a13017269a249370912015312680,
    color 0x749369518363a804a26889a5456a39571251a7965601242021340,
    color 0x176a2a4863935807938764456584319a77293841a401252051360,
    color 0xa68707163253096a3498a4594254398a074839264912126087310,
    color 0x6398543741a48932a7a59845686903a4719872342701262061350,
    color 0x98a57107237945893a538a4560a29815424a15896012073432170,
    color 0x928a3134630875a75909586892870963475394265641125024310,
    color 0x1a358598663704a27698a146576143a8024397868701252421350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2312] treecertify1104_2312 (by decide +kernel)

private def treecertify1104_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x81749b22439098a57a5836a295b61a78495b84175650213013420, (packedPaletteRows 10 0x2301034086a02344126204104468121c048d900ec08)) [(0x1584396a31770589b7610696473257046986b5178924231024530, (packedPaletteRows 15 0x56202f04075005a402d082a5017120a86054242a108502436404308218114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7584752937164a5491883629049a67256145996320231018730, color 0x24375b37925469816a889b27b168504767a8b56140253013420, exclude, color 0x42753918b86458a6316a389762a840759412756750321021430, color 0x45638b234897026896a57b8a91a1b6982445676120315954230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x165ba4684b3376738227972b50873596449375865620151014320 (packedPaletteRows 19 0xe080700555006a0454c0225009202a8a05448262115104a8811424020894c80a6105302298092c02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa752588394692386a4a9246805846a194735679110323014520, color 0x28a476832772a91650669a385940a817438655634a121013420, exclude, color 0x9a42963247035456a863747504986157298a4a8110732512930, color 0x9a356437475243176689a305784693a2563988611025202a410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x132675b890a327b9a34a27b85984a367ba3874b55640121014320, (packedPaletteRows 11 0xe0807004f50069803480a620910c08848041126028ec08)) [(0x9218095783516bb851a117b8a40635798643ba855632462042310, (packedPaletteRows 14 0x2708178209c044e008a900540208a05c481e1209024a80a53081d8114c04))] [color 0x5b919836a634564a58123467075a89237438948120271071560, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x329147785b6975683ab69702b59a46647b32956410123023410, exclude, exclude, exclude, color 0xba837a6b03967723848645940138a72783b41a8110262421360, color 0xab732626038176591497b56257b94a81ab467b7140431092630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176835782a595a23b986492a487079a4835a49685630121014320, (packedPaletteRows 12 0x1c103d201e8405408398034a0264817120982404112e0495012)) [(0x879b632a257063982a6b53b78a113086a94365474910215a15620, (packedPaletteRows 11 0x468023040f5007a105d021e809328009204c80aa1217048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x74285964a3372863ab195268a9837450364575a012641081320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x198526ba3b407382398a7662a49b38a75483695a5640121014320, (packedPaletteRows 12 0xac400e080700455009a4054a01e120d04808225c092e0289012)) [(0x186b3277854023a9b7394a29a589837a5a3754695640121014320, (packedPaletteRows 11 0xe080700514208a0134c01a5015202b8903c24020897024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x186594932b7863968a5427b90a8b7678b963456240121014320, exclude, color 0x1477688579854a294326b529096785948536756230161013420, exclude, exclude, exclude, color 0xa5936a85730187662a57464541a985245783a98130212024360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a741365963079483849844569387156a6591837b610252021340, (packedPaletteRows 10 0xb0405802aa802d202a84154027940041126028d012)) [(0x186a32b785402573b97a4a28997346a85a3695b75640121014320, (packedPaletteRows 15 0xe080700574209a0245008e600f28069201c4826209308408225c09260289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8939347461703a2b75846506495837237b8646b110262a24310, color 0x2453b76974016537b615189ba614b7594569b97130232024630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a98264873b723893965b427a0385a67949763b85650121014320, (packedPaletteRows 10 0x2f0103802aa805d0212804f240b8843424020889012)) [(0x12438a597360279a37b468725749356baa94b6355650121014320, (packedPaletteRows 14 0x700515002a403502126013280a901445022241110488814c2402088f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x763068329a10925a39728796a78350893457156414821014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x176438587b9825a396492b64708b943769743b655620121014320, (packedPaletteRows 12 0x1c100e008ea01542069405c90264055120b8604424020895024)) [(0x26a584b36160759a53477ba5803864975b794a365810212724310, (packedPaletteRows 15 0x16080b004d4206a0405012e80513003940549006281112088810c122e0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1539a287245287a968468976504678359a7935686530121014320,
    color 0x1439a68382795aa753855274604a56897768493a6520121014320,
    color 0x6754a4523873069598a7068963751904867726a94a12132012530,
    color 0x025889a4a372761786a97962893408a5661743985634121014320,
    color 0x63257569a047385149a293786486159a72794a588a10132042530,
    color 0x13a52746802389938a6a2756aa8453769897a3645640121014320,
    color 0x9452867269305817487a35a78267153a968365476a10214043920,
    color 0x39a50687186567349857154a7527938468213a976024021421350,
    color 0x233a84158790589aa6937645691a637486984a314710252021350,
    color 0x829a257a94601537384874892369458a757a46916510621014320,
    color 0x26a537436017848746574a516748a593669a85349810212025310,
    color 0x1568579240279a93a8462a745a49653788743a695630121014320,
    color 0x7593a688a3238a7124a9566912406817934463574710215056320,
    color 0x251443773483150969789687a96965741a8165475602832012430,
    color 0x65733894916a78455276984560491738a28317968610242021350,
    color 0x290456846896357a548535a91a87019647a461899012032132650,
    color 0x279486363978a23517a87a42909854367483a9715610521014320,
    color 0x725389a460746394a367356782a345968465812aa810121025470,
    color 0x239a1175809a766a45a3718658574a29632658475640123023410,
    color 0x8534773a40a362a1694569725945a6738173a5865620121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2320] treecertify1104_2320 (by decide +kernel)

private def treecertify1104_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3b8969719630564845a7057a3822ba34968825765641125023410, (packedPaletteRows 14 0x308078102c025d402e90094207a045d0086501511068845424020895012)) [(0x0835467257497601ba1458365b879426b80a18366821231034750, (packedPaletteRows 12 0xba102c9026280910848814c3026091304278125404ad9006c04)), (0x9785697365403681ba804aa54392a60849b41a751421231025630, (packedPaletteRows 14 0x1f80138809c081d201e840f4087a022cc01a205504828124404ad9010c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a29473158b8b764290337b9a783a409bb39782a5641182023410, (packedPaletteRows 11 0x57002f00554806a100ca012205104868123c05159016c08)) [(0x0a21739b54a208958953678b538b49a60436589256411b2023410, (packedPaletteRows 17 0x15c00bc403d40268415408aa013cc006500f140788834421e208f102b86034121d8116c04)), (0x043a3a5b51710a877963976b2285749a0629b45a5641b23023410, (packedPaletteRows 12 0xbc4025080a808d20298841c40ae108304868213c04a18084c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x493b0791b37456788069a52b96842509b29564835621153032410, (packedPaletteRows 13 0x15808aa0435012e48172028888544222121504868121404a98094c02)) [(0x4a38967640795ab83029152a8289054a7795a4385621153032410, (packedPaletteRows 12 0xae005d081e8051300988434301a120d084b8125b022d8096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb4589b5795692247a73b286038475937894b616021131034520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x790567251948a41869871aa3805627ba4628560124034537210, color 0x648527029861b4805b5a27708a4536a16b4375b337121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9285054a276367251648795b86970394856698b5b743121014320, (packedPaletteRows 12 0xac4055200a8111280392004500222070c0a84854210e084f024)) [(0x049765813848654a3a7839547922560739aa6795b921121027680, (packedPaletteRows 7 0x6100302074204a025480aa2051048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x02866374163b2894795a4579954017b37934239512862085160, exclude, exclude, exclude, exclude, color 0x0385425b95683168b09a9742b739805469ba55a243121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a464913670567b4590a5b7a32309a6729b35465621125023410, (packedPaletteRows 13 0x11a008c4046102302118088c013d081e8043280a9013442120487014)) [(0x57873a4681920b6a451b03ba471084567a365b749421823023510, (packedPaletteRows 11 0x2e200ea00f4807a105d021a5011202684814120a0855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a18295b359963077657a487b35782a906437b294921126065310, (packedPaletteRows 11 0x5e202a9015420aa010ca00e2097090b84244120e048b012)) [(0x39a4b854831708498a07a51756540729829573a65621123023410, (packedPaletteRows 14 0x2b40078109a8035012e6015280b8a05c442e210d104b88134211a088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x048654931b361a8861735ab42580ab344a896b9521026325810, color 0x08876a6475791b446b293415b038a7a3514b839221a36086120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49592646130874750b95137568540b96aba36852a621132032410, (packedPaletteRows 14 0x2300898029a104d02228093402b9015c409a121108438225c109e0491014)) [(0x1b6374a4b0723983290aa429b907835b438945a75652151014320, (packedPaletteRows 13 0x158081c015d40228415408ba0134c01a500d24069013c420a1213024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x13a4457b76568b86a257ab80673ab449a783556023121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2147a9583a18474790a5a753939274a5865394275601626023410,
    color 0x02a585a134968497469765a97357480a253297a85631126023410,
    color 0x02746a9a536a54458901931827843906a329a4855611625023410,
    color 0x0389976a427405456583729a6a4239860836749a5611125023410,
    color 0x71a989435058916480a7a395232708a95285a7435641626023410,
    color 0x638058934a118a47467a36a91720276895475a699521023423810,
    color 0x089534a19586a704468756a379248a950729468a5621126023410,
    color 0x0697a963478251498473812564820576959347866a11023523410,
    color 0x48a709335a6128475a69864a593671a5879315626021042523140,
    color 0x65974688124507590a391275670a95846a3247958931123023410,
    color 0x9a67845812054674087312657547098a68324695a631123023410,
    color 0x20789a4834235089684706a4376069572437a3455912191617280,
    color 0x8a98346a961264984557031275a274568643587a7501123023410,
    color 0x70576a1834a9604545280939aa563279434965270912138278510,
    color 0x6124749a39718a35836895a87398560a44753a615602251014320,
    color 0x9734a495928a0316805a4a8270637485961a58947823121014320,
    color 0x742341957a8406630978958a3806547a337a68515612251031420,
    color 0x327566397209a487a985176380849a76395834675641125023410,
    color 0x549a639577a8521608468572946378059a1498376723121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2336] treecertify1104_2336 (by decide +kernel)

private def treecertify1104_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x07b52463924b786487a28646ab9189076b486a4b9a13132012730, (packedPaletteRows 16 0x7e0006040e900f40259802ca0164805102b860542406049501456402b0815810ac04)) [(0xa9b438583572647126b8266549b06a728491749a592013101a730, (packedPaletteRows 18 0x2b100f820ac041d402690134206a0444a02e2207108b848141202029701236405b0811810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0183439a6953275a6578b948783a5769072986b45641212024310, (packedPaletteRows 13 0x178081a400d021e8047202b8842441261815090882244091d8414c04)) [(0x36851369a4782a47b784847a906947a817214b6aa910232021630, (packedPaletteRows 14 0x2f02078086a40350816600b24059010c4226120101456102b0215808ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4852366537b85b10649934567b4965726495bab110232074130, exclude, exclude, exclude, color 0x46567937a62a7a895937560a5361942934a8685110232024170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a561684932948b85207367a89164051798374658510213973420 (packedPaletteRows 12 0xbc1016022aa009480aa103d022a808b28059205c4826084d024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x985256726467546980a19a143858a91374748341302320a1560, exclude, exclude, color 0x6786a28449b9a4b07368b97114097a3837465b9210216a17420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1943829b2677586983076525746a5397838567a95640121014320 (packedPaletteRows 18 0x2f10038201c014d20268107402898024a0124051108a8825c302e121508428241c109a0481014) [reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x17845389673672b026595b27a94817349176856230196014320, exclude, exclude, exclude, exclude, color 0x17529693546a2950847a2b858367a94769a8556340121014320, exclude, color 0x285bb367a3539b70764615a7738b69487652b56140812024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x807b394597a15893abb7a4456a457b3802ab98756510212824310, (packedPaletteRows 8 0x8c0816008ea00730038810c302a0893024)) [(0x6a94138872637153b979254560b763948259b786b810412042310, (packedPaletteRows 12 0x6c101600aaa0114805a1055012a805328039201c10960481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8a5b562384076546a704548a694075186b74a9a172123018620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a4ba3973b07839708468b7543805ab9897543b5652121014320, (packedPaletteRows 11 0x56800700454802a04250126501120268844c301a090f014)) [(0x0a9446328b73651587b6b927875483b60618b9745632121014320, (packedPaletteRows 11 0x5e022aa015480aa043d012a8053280992024420e084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x01923b477b2a5910825b786478903b8753b1456483621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28944563513773ba0586ab61858034697ba389546710212a24310, (packedPaletteRows 15 0x4e800b04058024a803d08265013240b9013c48122117102a8245c10960497012)) [(0x18473499675bb3a60ba52a7b669b07a84a45b7365628121014320, (packedPaletteRows 15 0xe080302038023a8045021a8091402398024a02a404510838824c30261205048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2345086716467558974918a7198805491676759a9a13232024530,
    color 0x02388544689a1796a97574a969a60378451463986532121014320,
    color 0x269593638379a674485a5a1780148569787a41567410232021930,
    color 0x23a51815a789a36908671497a6983457a9746a355640212024310,
    color 0x2558a87349264a974606358a721416579a8364577910213013420,
    color 0x2938074165a753a36880a757169a5807694a63856541212024310,
    color 0x836534a7a6347852789165456095713682689157a710242021340,
    color 0x9a5673a3741482460346a869761729a5825891678210523053140,
    color 0x2836a38379565964047571a6867594a388a795364510212027310,
    color 0x18946263a8393a69a084592a703947a8647a83696572121014320,
    color 0x478a389289563aa267046796a21731a6958364755910214014320,
    color 0x1839956743867923784705a594847635882a43565601212024310,
    color 0x36738a1541a487a28995785460876953a2a965316710242021340,
    color 0x65873499824a637198a624765493058671a835745602121014320,
    color 0x82562486397792563574a83950763584994735684910121013620,
    color 0x6a745784683537594637a396705243a69298516a9810121024570,
    color 0x729838396392196aa8572754605a64789613a7845640121014320,
    color 0x8464a7386359a1959785456270a59487618a97645620121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2368] treecertify1104_2368 (by decide +kernel)

private def treecertify1104_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x278032747699054a694ab58238951a95680186795614312012430, (packedPaletteRows 10 0x2f020f4207a0444a0224817110b84824212a0297012)) [(0x4a9623837241059675ba2805b9647058367857b65613412012340, (packedPaletteRows 12 0x4c105e022a900f420aa0445009a6013280b8840c12060845012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65272b740a65894a6430aa74821a647b764b885381123013620, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b90426654b308798b9aa8327852a598460485695632151012430, (packedPaletteRows 9 0x3820ba8035202e809740239201c301a1215012)) [(0x76a2839b2a4147069a5403598754096587a37a965615213013420, (packedPaletteRows 16 0x7c404e081f02174806a1025010a6017280a92014480a21170c0b8485c21060883042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14264a8837a75602b990b6a96280853496a395485627151013420, (packedPaletteRows 10 0x2b01114803a013c501a205309078243c112e0487012)) [(0x19424ab834665a0976a08b3957b0865a743b83465627151013420, (packedPaletteRows 13 0x158109a801d02268093402298044a00a2805110288444301a0915012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x29304584b2b6aa808a979a286a8b30914695b56113264014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0971538b65796a63292847347a246a0387986741a912051421650, (packedPaletteRows 9 0x134088a015ca016181709048421c12120485014)) [(0x5a06a8437b769484972316962b540735a29145387912051321460, (packedPaletteRows 13 0x178408c1035402a8415408aa0104c02e480d120b8605c112e0851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x508049a396872248a18364396a72856965137b93120516512a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1250687943a796a68b702b9b7a869b8207a4a7b9b832131012630 (packedPaletteRows 13 0x38202a04350112804b30059402c901220470c088481c12120849012) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x209139a7475314585a26387951948067a728978106632462130, color 0x46783751394398505469871627935068a368786102214527310, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x14739856a53049842a02789362a75a04693a36755628161013420,
    color 0x3769235a51064959a80876479a8a51047698465a6421243013520,
    color 0xa745319a6605839756039582917468079a1367485821243041620,
    color 0x3905086a6754173985a7789294328275a86944566a12031412530,
    color 0x48a0597273881365395860a99a247326a78763955612415012340,
    color 0x566039a7a3982345a976278145648a16739327949011052421350,
    color 0x1a8327647325970a8a0698945827084539aa95876523151014320,
    color 0x894964037253147a8537a65427901a8579267389a012016526840,
    color 0x4a567325403689a7847506983a71063849a645a28921132012470,
    color 0x9378724487961a53398a250614697132867a56985602415012340,
    color 0x4a60715356456791a9787038864285a7069834a69412213023510,
    color 0x982873a69473460541765aa3628725489a61a9785605191012430,
    color 0x76649252a3403789a79506879a6a0537462346a75812131012490,
    color 0x1a392588342a7578634506298a16174a398a96875604215014320,
    color 0x8976a75a803427a8295684453192740985a364579412136036210,
    color 0x74536a8244978361858a2536a95259460a7157a99702131012430,
    color 0x9702a45620453861a9875aa27892a847650156725638131012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2562] treecertify1104_2562 (by decide +kernel)

private def treecertify1104_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x947285a3492a05b28410368ab96051684976b7985631253013420, (packedPaletteRows 12 0xbc104e041e500d202b89014422a1811048a8225410ae0483012)) [(0x5207b36a39b9a4b948482767a5110798ba5374568a12014517320, (packedPaletteRows 13 0xb8805c1026041b01054802a101502026015280390154241a0907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb9345a679b80aa269708345867a25b762675156131453013240, exclude, exclude, exclude, color 0x14276ba8702a87b80a5278460ab638549a8b656343121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08942b627433967863a509b9a821ab094649a7b15631727014320, (packedPaletteRows 10 0x2b02178082a404500926009108a8481c1086048d012)) [(0x1a690b3345a0472978872bb52797a954048975a35632151013420, (packedPaletteRows 13 0x3820bc040e00aa84154084a0134c01a5009202988844242e0911014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x097842b7846a512290368952195078738465156341763013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x28b493793720aba4163706126604b59717b6a5495651253013420 (packedPaletteRows 11 0x160822a0114808a10450122804930099403c10aa0487012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a9358747520697ab4086912b80793561189b4375631254014320 (packedPaletteRows 11 0x5e0412900d408aa0255008e6017110b8484411220497014) [reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x24672a68ab2549a373b79678903165b35917604115024653120, exclude, exclude, exclude, exclude, exclude, color 0xa99b84350726317064268b3085769475b461856213521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25468b5379a5b5790436839417a014869a6497381910212624a50, (packedPaletteRows 15 0x16081f00858025a0455008e501520268a004441a21130c038423c112e048f014)) [(0xa8653b037745b859147629783059a487247251989b12031421530, (packedPaletteRows 8 0xac1056042b0101804ac0134c01a4057024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x26187437564856b4305a7391436897964357879010212523610, exclude, color 0x085389379a5567426b9a73ab5047982795b8148121032b12530, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0243b7a89891b8369204194ab64a8309ba7964285613612024310, (packedPaletteRows 12 0xbc103d200a840f280a9011c409e180f090684244122a0855012)) [(0x08a97b4582a919a845076895771b3a0593741b5a5623124014320, (packedPaletteRows 13 0x178806a043d010e8053300b94024441a211310228605c240a090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7380347a5a898462109392a65459a8016691a5485621253013420,
    color 0x12376764a095a4729052895a738a094575a978636542161013420,
    color 0x67892354a833a579a8046725971a1506938374655810214614320,
    color 0x2484075932a08769537864a71255a69101a879355631a24014320,
    color 0x98a06495327754415220787a8147860a38a943656532165013420,
    color 0x92371982836a294547a56a7355380716985496730610624543120,
    color 0x278418a37596a9370465786513690475895463a76a10212524310,
    color 0x026858439296a1834a05974253964705815946875673121014320,
    color 0x598907a273546165287428386190a85639147356a312034147520,
    color 0x94687a4452975aa976230831829593816186a3475602157013420,
    color 0x84a30676a352a752a975815460791853449785129813062124360,
    color 0x7382a49326a475948637a51861850497667a45815601253013420,
    color 0x5490927a238786643867239a18073145a46831a56a15026153420,
    color 0xa450358373964a972615798a59026485765194788712031621430,
    color 0x8495832a76482a791376a9625471a598075963a85601253013420,
    color 0x30a842547a96896570286427198a63074479a3865612515014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2624] treecertify1104_2624 (by decide +kernel)

private def treecertify1104_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x0a965b34716a095482789ab3678279854b038a2b8912561017260 (packedPaletteRows 10 0x2f0109480aa1055020a809320248485c120e0847012) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x03744b25a07b48918b573518862514a0a52b45961267b081270, exclude, exclude, exclude, exclude, color 0x07543ba7895b4a31874439ab964083525ab4389212091312570, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x476832a3695704a1570857b6a93265a9417854265902131416230, (packedPaletteRows 14 0x1304098083a403d0222601324088a0444822211110498605c12260845024)) [(0x27b5490360798489a613a795876a153464b163596a01252321470, (packedPaletteRows 11 0x16080b004b5007a102500ae6017240490154212a0891024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a53486954970a754a075b175207148968b6492ab821123023450, (packedPaletteRows 11 0x1e401b080d8203a804d202a809120238881c40a61211012)) [(0x3b520569608792867a4a8b64a75a186901784356a921123073520, (packedPaletteRows 8 0x3c085d40269017420ba025d00921209014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07a9462470861488937a6937a4569098347a656123128023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b67289233780ba3906548952036479b88973b545654121014320, (packedPaletteRows 11 0xe008a9009408798034901a404f12078883c42261215024)) [(0xa452436371670998b09878954098b436763b47818b12231015620, (packedPaletteRows 11 0x56402b08158107c0456012b004d402590114480a2117090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa150747346587258604ab869a86a1504725846919731232021530 (packedPaletteRows 10 0x2b0417808ac012520068117108386034240e0911014) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0867418093819278179a5b94678350a54b37956123542042310, color 0x79235a69a87ba760354a6b9141976038574363b102215615720, color 0x4596ab20784839b05796745990867b387415676121323031820, exclude, color 0x59283262098644376894670781945b78b4319a4101523653120, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x349817aa1905856907a61a25790842675625a7495624313032410,
    color 0x095728942214688a433759687a994a0736837456a516021317420,
    color 0x236a7683590354197448075691a436285752a9868a01127426310,
    color 0x769601a378a234a987145654103485927523497a4821036526910,
    color 0x09a72685a65918452194963a44350976838254a78a17032432510,
    color 0xa40506739124259a41867681583295a6797364856812034537210,
    color 0x4953637807949267064a6a583784065a92784561a511232021730,
    color 0x93786a9360583469744057a827927405689562785412131012630,
    color 0x46958103573694a5378946172a583726124936a76a01024721350,
    color 0x45680a5a3397287629243984a0a17648553746189812613015720,
    color 0xa7532164564703896489763a8134589a72a849519801232071560,
    color 0x746982556307a4574a07a79460536a94223841568912131032570,
    color 0xa3728468983219654706927a56459a73831847655605121014320,
    color 0x6283a27087261a59940546a893096457aa1864375973121014320,
    color 0x697457506738596840293871985a034161384a57a421132062590]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2688] treecertify1104_2688 (by decide +kernel)

private def treecertify1104_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5a4629a862b583b84a134b82b3a046b5938375467910021316520, (packedPaletteRows 7 0x2e08269015404494034420a1813090)) [(0x7b968269a8b2375a27a32848a9119753a8b374560510016316720, (packedPaletteRows 12 0x2c4026021aa0174805a102502224813202a8882412220855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a95b27675b04486a376919a8287361061974ab5643125013420, (packedPaletteRows 12 0xbc4015402e901528098a04c4826209108478244411220287012)) [(0x79a8a285901456b584306a63198103978496b3a55642215013420, (packedPaletteRows 10 0x1f100f840bc103e041f010f8029a105c48222057024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5861b379828731a92474954569358b47ab2357980610012425310, (packedPaletteRows 8 0xac105e00a28407280690154482e0857012)) [(0xab837643513789286a924745675a98436578362a0610012425310, (packedPaletteRows 13 0x15880ac204e042ea0174802a105d0116804d28018a00c301e048b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x389ab257a1278b456473b839a57a384697a984510610021413520, (packedPaletteRows 10 0x2f01078022a402d01265013240a89034441a120d012)) [(0x76b3428b795804ab8073198570479518a43598b15612253013420, (packedPaletteRows 9 0xf8023a8035201a810d4046a012480aa24130c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x47b86371587492ba2856a781906945387634592b5b10012326410 (packedPaletteRows 11 0x26082b010f420aa043d00ae5017240690144408e1215048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x287a37150645a4368054981b356a94a65983790014212628310, exclude, exclude, color 0x13b88572a69a390b7284a9a3689074478593a56724121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x78839497a629755a42a58221a68963a8174375460410015613720,
    color 0x41a73834538607975405696a8590964a81974a525622a31012430,
    color 0x539a46a9381a352986427845636a8497578549260710012624310,
    color 0x234825943971a24668377a95831a78459a5894610610026513420,
    color 0x65a733741895897592462a916582a476037496280410a13623510,
    color 0x18a76a104875396157089a48640953a86823569a6523142042310,
    color 0x69943358a2a879862aa21473a8504597138475365810056164920,
    color 0x85a7934a84893519762706936a72476a861478a55602131012430,
    color 0x84649a97552a83732a25165649063815736a95780817042126340,
    color 0xa9645374a247061a278295738738a5946813495a5602151013420,
    color 0x620582a5746a1946a594983a73790685179a62388014032132640,
    color 0x6812442a69589a36849779586a7109386359871a5603254014320,
    color 0x82636472638593a74716549a10a54371975349a2a910052124360,
    color 0xa7863983750129560897457169063587a82475a65614212024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 2816] treecertify1104_2816 (by decide +kernel)

private def treecertify1104_3074 (α : Type) (reject color : Nat → α)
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
    color 0x0843a92673513a54a984720895a7886a0594689a5621631012430,
    color 0x680096542a614327a53773a88395a783649374569721021418520,
    color 0x60a98a552348926757432874631175094a636457a021018713520,
    color 0x50834a637823744a39792697451167059846485aa021012516830,
    color 0x562a8a94374938873240752879113a5709837456960121451a320,
    color 0x69375a027983469a82361824a97825438a7473565601051417320,
    color 0x5430791956880764748aa65378228437a60364576a12125023410,
    color 0x3a0436795135498a687957875a229804736781340612021421350,
    color 0x5460a616598a037449975373a82248379a0374568912125026410,
    color 0x834236a752897aa1796804924584798356a15467560a121014320,
    color 0x4530a51688063a6589a9742698797a65230374567812124024310,
    color 0x87423287692563a16547956947835984a70194765603121014320,
    color 0x75496a62593428386a1a832987a87a04695473566501021317420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3074] treecertify1104_3074 (by decide +kernel)

private def treecertify1104_3076 (α : Type) (reject color : Nat → α)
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
    color 0x084968a27534a706596238792357581a0a1794866513216013420,
    color 0x239042a984517452a6a0737568a49a05861a73855683921013420,
    color 0x678478a3501934a23685069a71539765424935875910212427310,
    color 0x14605935a078327a69a9768274a3679505897a646524121014320,
    color 0xa0860243642273595a899418425a8781a45753468913076176320,
    color 0x580072a69474639a358172686459817a52a76381a813042152340,
    color 0x7a3273992641450769546a359a84859a78a475695601216013420,
    color 0x7a853a629536509a6447069a38732745884957230210121413560,
    color 0xa749732284a956429a13058a56164975839618475601263013420,
    color 0x83054a8642a6934693731598475607854a5176480912021521630,
    color 0x263748537725391a989864a785639607a4169a875604121014320,
    color 0x1802a273998564a264095665a9273509a41567a35634781013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3076] treecertify1104_3076 (by decide +kernel)

private def treecertify1104_3080 (α : Type) (reject color : Nat → α)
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
    color 0x084289a9a3217906256375a3839a48570758364a5641216013420,
    color 0x0a8567337274959a3831464a38950467265421877412051621830,
    color 0xa8341675a30974928a759146516a39870283756a5901242621340,
    color 0x7075013239886a256438a8949743584a97646a354912021561320,
    color 0x68472563927a59341a4827069a874869541a29785603131012430,
    share 0x37aab42276b15804b259659768493a76b438659a5601215013420 (packedPaletteRows 0 0x0),
    color 0x98720a5637976432560845479a5684093348a9575912121018620,
    color 0xa14958a28359247a4663073754193a75889634a55602126013420,
    color 0x728a039569651334a6078285a4592a08653647296912417047310,
    color 0x859a31578a27139327286a456763894a5346a9876701012425310,
    color 0x403583987109a4746287959676574a890a8947535621213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3080] treecertify1104_3080 (by decide +kernel)

private def treecertify1104_3104 (α : Type) (reject color : Nat → α)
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
    color 0x73801393765a84a424568a67140a653875976a289612012527310,
    color 0x1832968342057a93a7057928604a693783a865945645121014320,
    color 0x408709193a725368583756643a78653149a854a2a912042621870,
    color 0x429a783387a648599213067256a6957a885a64175601251013420,
    color 0x43059a8957a23961876a1864576304a19a4963820712052124350,
    color 0xa792483482a926051763637a887396a45316857a5605121013420,
    color 0x2a5827678939321a47056954a3469a578914756a5603121014320,
    color 0x4730479563781453256769a85806539719635a28a812042126340,
    color 0x264487893927a6154795a962585a6439031597865603121014320,
    color 0x808467a9594852a96023275364937806a1569a785632171013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3104] treecertify1104_3104 (by decide +kernel)

private def treecertify1104_3200 (α : Type) (reject color : Nat → α)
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
    color 0x6923736874155a64405714983297640387548963a801215329610,
    color 0x8542597360a384763a4907a856290a35748684956712121015320,
    color 0x214a6503578314593847969287a4379a5639842a8a01026726310,
    color 0x96740a95385a19743538267630653a7942365847a912012472510,
    color 0x6954a733673015a2589757a641690483524385968901212426370,
    color 0x4875a34362098479056763827a890564394637587612121013420,
    color 0x865139a3785626744705a96817a56439852a3796940121202a310,
    color 0x878493623514542395671975847985a636254798a601012327410,
    color 0x8173637a6904529a75466458148a95760297a5389a01212428310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3200] treecertify1104_3200 (by decide +kernel)

private def treecertify1104_3328 (α : Type) (reject color : Nat → α)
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
    color 0x57a25a36204875398a46386218985a69170764359810213416720,
    color 0x6981574a681a9329784705a51765497383247a565603212024310,
    color 0x4a67334185309a627a95876540731985a2a896718910242521340,
    color 0x86593379a23708195a754865a74a86539a1386945602121014320,
    color 0xa532834516a079658947973147593a240462795a0210126463510,
    color 0x3758993a4852a9634706284a96a94537814867a55602121014320,
    color 0x208a1764a9735738364584692795648a062a73589310123426710,
    color 0x38573a908392a15697082574660975a8419483755642121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 3328] treecertify1104_3328 (by decide +kernel)

private def treecertify1104_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x49800a27326528361a389945865a1957389a6156347761024145320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6146] treecertify1104_6146 (by decide +kernel)

private def treecertify1104_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x87243a49489a19765a25863077562a1564789136785560213013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6148] treecertify1104_6148 (by decide +kernel)

private def treecertify1104_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6152] treecertify1104_6152 (by decide +kernel)

private def treecertify1104_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x477938a5923861a748a6295251691480a576a356487560213013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6160] treecertify1104_6160 (by decide +kernel)

private def treecertify1104_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x26046397a83942a17545a8687a29754018693978a51901023153420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6176] treecertify1104_6176 (by decide +kernel)

private def treecertify1104_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa279246a879347a5148360598532137549a84a31967650126013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6208] treecertify1104_6208 (by decide +kernel)

private def treecertify1104_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa995086a4782635672524163689a40573189537849a7a1032124560 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6272] treecertify1104_6272 (by decide +kernel)

private def treecertify1104_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x844a39982537806a156097456782709435861367598652121014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6400] treecertify1104_6400 (by decide +kernel)

private def treecertify1104_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3a238a84920856a754990736215747605981a957418561263013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 6656] treecertify1104_6656 (by decide +kernel)

private def treecertify1104_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x360974473a50832a19598a67482683469a701a67894652121014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1104, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1104, 7168] treecertify1104_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1104 : Classical.choose (branch_form_goal 0 4 [524, 560, 1104]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1104] [1156, 1282, 1284, 1288, 1312, 2066, 2068, 2084, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1104] [1156, 1282, 1284, 1288, 1312, 2066, 2068, 2084, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3076, 3080, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 1156])).mp certify1104_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 1282])).mp certify1104_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 1284])).mp certify1104_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 1288])).mp certify1104_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 1312])).mp certify1104_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2066])).mp certify1104_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2068])).mp certify1104_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2084])).mp certify1104_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2114])).mp certify1104_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2116])).mp certify1104_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2120])).mp certify1104_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2180])).mp certify1104_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2192])).mp certify1104_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2240])).mp certify1104_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2306])).mp certify1104_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2308])).mp certify1104_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2312])).mp certify1104_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2320])).mp certify1104_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2336])).mp certify1104_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2368])).mp certify1104_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2562])).mp certify1104_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2624])).mp certify1104_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2688])).mp certify1104_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 2816])).mp certify1104_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3074])).mp certify1104_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3076])).mp certify1104_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3080])).mp certify1104_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3104])).mp certify1104_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3200])).mp certify1104_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 3328])).mp certify1104_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6146])).mp certify1104_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6148])).mp certify1104_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6152])).mp certify1104_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6160])).mp certify1104_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6176])).mp certify1104_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6208])).mp certify1104_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6272])).mp certify1104_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6400])).mp certify1104_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 6656])).mp certify1104_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1104, 7168])).mp certify1104_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1104])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1104])).mp certify1104 ht
