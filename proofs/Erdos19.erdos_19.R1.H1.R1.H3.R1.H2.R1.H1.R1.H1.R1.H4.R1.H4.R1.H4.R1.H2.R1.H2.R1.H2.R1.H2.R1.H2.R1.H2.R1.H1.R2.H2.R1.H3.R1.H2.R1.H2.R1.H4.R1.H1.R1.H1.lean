import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 37,
    reject 53,
    reject 53,
    shareMany (0x3b9289680671525217306574847a64a7b68765b4a012031418320, (packedPaletteRows 20 0x3e001e0116841740899804c502624131109884244126204908458124b08258116a2044845221150914824)) [(0x3682419a08795b52386075644b928ba3598ab6847012031541320, (packedPaletteRows 14 0x1b80035004a045480ae109305098215c092e0292b0064903221150914824)), (0x8397a208657124a312908564947a5463987ba9786b12031417320, (packedPaletteRows 18 0x1710118083a0104842e4045108b8812421260917042a8185409158400b005510322109090a824))] [exclude, exclude, exclude, color 0x68b2794ba91823298106574547864b6873569b0312039175320, exclude, exclude, color 0x435278706a913a89065845894ab63457785a4a9212031417320, exclude, exclude, exclude, exclude, color 0x94a5207b54186a37085641ab6838961768ba3b0312092182350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2839306b471875a808564ba729a69b37642a59b712031512380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197680264455973425a73869a3498256786571a2ba01321031540, (packedPaletteRows 17 0x154088a013488022816d00b6103b022d8056b0085105a80ad281692024845a40ad0912842)) [(0x4b95681673a05362a39a82747b3a82b65132456b97014210415a0, (packedPaletteRows 17 0x119004c0445402e840f408a908045022241110488811c212a0a0d03086104b02218050848)), (0x1ba83028445a973495b7b95a6b7a42567972a1b35801321031240, (packedPaletteRows 20 0x6c04350222440f210890104501a210d0482812334011840cc026580328819404c94024903240a5090c842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x3416079a257568a573a40712675498a489a4504126031812370, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5817a02842067ab496b8738a4569a5297654ab7145312032610, exclude, exclude, exclude, exclude, exclude, color 0x38a72b4508a297b59a873ab2497968519873b64101523031520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0829319abb74a73b75246059a673b56476b1a4287813012426130, (packedPaletteRows 17 0x1a008a80450822810d40299012c2112090503096802b0215804aa0294a04a4225204a850)) [(0x87910425ab36a39b3836908aa7391564725a87910b12052612530, (packedPaletteRows 22 0x2380099008c40460212a00f4204980245012240911048842440ae108d04868212302118048a1045012214110908842)), (0x4b30795a18b263a83b3980a26a971564772598b61011052627530, (packedPaletteRows 21 0x9c004d0026402310098404c0826021300574087a015488262813120988244210d8104c0285084240a50a10848))] [exclude, exclude, exclude, exclude, exclude, color 0x29b0531a694aba7b98326b6a475647172456b74015012625130, exclude, exclude, exclude, color 0x0a661b8b39a42352780497346b5746b2179659a413012527130, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x268803794a41b2742606575a7b445a93893a7854b912031518320, (packedPaletteRows 17 0xdc002c041d401a810d4029901044406084f024980943020d8040b0074822a2119090c842)) [(0x517283290694a786740658765a2b4859793a5614a012031415320, (packedPaletteRows 24 0xbc021d4022840522099011c480e208d08448244c10ae049701498095b402d8106c02b5804280ad2816908b4812221190916842)), (0x23443801ab9964a9b706571569b67b3487ba92545a12012762310, (packedPaletteRows 19 0x46400ea0074203a0144c00242111408890444222205305068122302218040b0035013a2121090c842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a44a9081b58b129762907a8782a6675a4b579360613023543120, (packedPaletteRows 18 0x2f1003420aa01248412405314028884c4226208d08478240c09160256c204604528809240e884)) [(0x8a2b027439a56741a81940756375435962a468a30618021513270, (packedPaletteRows 20 0xbd004602230095408b9803c882e421720228811c212da016c2036043ac0254216920b4885a422d208a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4b5938035a921274b78a928a953a7b8578a4356012471013420, exclude, exclude, exclude, exclude, exclude, color 0x283964953a709a2b07398487b50781565b87265115243023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89a0489b5667152163074736544297b8286790a315021713250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a71238ba8396758b1294706b594a093564975b85611258024310, (packedPaletteRows 20 0x3a8055082a810d402398034808e2809104388124210a060f02428095b40118044a2095081280912054884)) [(0x54a0820566797ab751837a4973419358b3284951b412032182570, (packedPaletteRows 14 0x1b1009420a9100484061091050a812330819804cb00b5105a48012212884))] [exclude, exclude, color 0x3079254745a824b13680b4a83616757b86152ba011234526730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa2164068590786754752981597a8204387596b8123413023410, color 0x259065274ba473a41085293b1769546a75921b43160321a6730, color 0x8733296ba6b048a2087a69ba0a48b347a638b65111247023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa25b432759b7013879028668ba240685787a34b556143a1014320, (packedPaletteRows 17 0x13880ac10560106840d408b9805c882e42112029842341222084ac0896014a80892416884)) [(0x198a520434b6a3ab285496b4659067548835614a7921381061320, (packedPaletteRows 14 0xaa0134209a0114422e090b030080a3b081d810ec0255103a809d2096884)), (0x9b2641543875ba38594a262b586067548316ba857a01321061320, (packedPaletteRows 13 0x13c009d0046202701138049c01550802209502448091308114050908))] [exclude, color 0x0847826ab590a392735486ba87175a604598a56127314034120, exclude, exclude, exclude, exclude, exclude, color 0x56ba124989275989b4ab27540675483148a6774301371061320, exclude, exclude, exclude, color 0x389b4a687916a3754022a98b076548b4183a6a9217321018320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a832170575a68495305b92a7396b63a196a4270621041231450, (packedPaletteRows 16 0x8980348822421120228841c141a0617024380943082d8116c02b5101a80a12416910)) [(0x037a57280569b1396498751a8b695467324b9186b612042132450, (packedPaletteRows 18 0x2b40018103a041d00aa601520278a03c421e2053014a6803b02118046a2085085250292114902)), (0x2a370b418919a87b134830263a8575647652b7490615062425130, (packedPaletteRows 15 0x5e400b04154206a015c502e2217108b8821c1206085102476102a80a52808908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0247379491138a6685a0487653b072a59186756213584042130, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0248789a74a6389394205a6549506a92a351865116352032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49a3286073386298095a4758a990a62a5164756113254041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x092733a5b428b6582417860aab6858a067547b6256134a1021430 (packedPaletteRows 17 0x13c009a804d082681134027980348812404714038901c42221085048561013020d4412a10) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x4856397a93a81729670852328a3627a69627a56014154024130, exclude, color 0x4682aa8a57968253471869317210597a347a556012346031420, exclude, exclude, exclude, color 0x0b327946489b47ab38502956a32a0859a572b56311451021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa72271698b95239ba4046578435a6ba5961957a35601341031240, (packedPaletteRows 16 0xae0046202b020f4204a0414880a405108408284c122e0284c20860413009d4410a02)) [(0x268b479695a904a35230746987a5407681329a855611523031240, (packedPaletteRows 19 0x5e801ea0094206a043500ae6017220b9080c809e280f12088843c40a6108705086103b022d8054a20))] [exclude, color 0xa783046458092b3a59ba863b84b6931928a3556421521031240, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9a56417780684ab961a733b945b629126394b872043210316a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035b4a40671b6598ab8a594646598357b23795817612032182340, (packedPaletteRows 12 0xc081600aaa00742089085c80aa281510428813421258408a20)) [(0x234a60675b735178396804b5456b5316989752a19012042182340, (packedPaletteRows 16 0xad001d00aa6015220a9084480ae208f05078244410ae048d01246104b00a1420ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x23a538717953786944685456896317b67821960012042152340, color 0x49850576b736523278046a393684ba81764530a121021438520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0ba5368688474756212709857641a55384916ba213023153420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4ab561273105378946284ab9456674a2982139769a05821081750, (packedPaletteRows 14 0xf1009802aa803d082a811540259105c420e109704836101b022d8046a02)) [(0x3789403217a05296588b6a42567b596306a187945612431041320, (packedPaletteRows 17 0x178043c013d0826420d202a8a05c412e1091050a8245c09220292c2086045300914414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25175ba9ba78a9338676987b08975b837b25a46102312032510, exclude, exclude, exclude, exclude, color 0x73a8b920164987a2a466b478a4863983642a756101732042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01785427ba940386723869a95676895702369a855614312032140, (packedPaletteRows 12 0xbc405502068049300488434212a090f01296043b00ad4216a02)) [(0x4b9632487890a83905496aab5643a095812675835612152032140, (packedPaletteRows 13 0x9880ba8045082a811740269100c809e109304898213b0225804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x465b396892978107b82781363a756927b489656013412023410, exclude, color 0x012573ab4490a8b89a2639589a83408749b2556317512023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18973a4645b2ab5834a7699b657072638627b9a55601524034210, (packedPaletteRows 18 0x238003a001c100e022aa0054208a0445009e4415108a8821c1426090101438095308098046a02)) [(0x0b21b4a96482735895867b39875732590a8465935611624034210, (packedPaletteRows 17 0x15802ba805d022e8043220a90124441e1087048a82154049d8412c0826013a88294216a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x126773b5aa8359189b29ba45046b7539b652765401932024310, exclude, color 0x4898b6b321a790394a69a361a729b87243a9b56101624034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236540569567a1384708794584735a987637428aba12132012650, (packedPaletteRows 11 0x1d0092209508408283410860615024080a5b402d8416c08)) [(0x0a5b8369192705a261428569349a5984b706478a7617132024130, (packedPaletteRows 12 0x8a801d022e600b2204908444822210504258121b402d8416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x7452096199852416a73058354706a57848729a5312132086130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x693b314a4557829a8b86b37a296a2765918b95a70401031621530, (packedPaletteRows 10 0x1b040d8027a0414880e2109084281844050d8110c02)) [(0x0b2618a747390249a5a627853269a463071649855631751031420, (packedPaletteRows 14 0x2f8017500ba1045022e8045220984254140e0853014a809434011840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0278645a90738656a39819b69a4620324a98556141523034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x264573564b890a8b107a463a74b068a4b98a4263b512132012870, (packedPaletteRows 11 0x3e400e811340259082c809e280f12098810c048da00ec08)) [(0x0485927667a5473b137a053ba86b405862a5438b8612132012470, (packedPaletteRows 14 0x2720135004a102cc026281312098884c42262093102b8420c04a58112c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79ab1642085398728590346357aa08567213a9765641261031240, (packedPaletteRows 14 0x1f800f8809a041c88224205202a88254210e0495014880953082d8116c02)) [(0x0ba6744597812956349a088379a280637a9872355611524034210, (packedPaletteRows 10 0x2f8017500ba105d022e804721069013c48098406c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a9809b4554a98761067594ba467174a58752833b12012872190 (packedPaletteRows 6 0x2e811522009085480a2210b048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x0651b97a73408454982a696a8752a4b0834577a21b821031560, color 0x640481b9538ab62523179279b8a967503756478018421591620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x92a41079578a36387a75069b45636895ab2934580b14012524310 (packedPaletteRows 15 0x4610270405420ba0134882a404312018885c408e108f05088245c109e028f012) [exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x73827560461a358a061978979304682964a8365412a12032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a36278053659ba41073868b7634ab68574685190812041517430 (packedPaletteRows 16 0x9d0016402710138089c0255402a811540229801c880a2805120288414410a2057030) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06a5968b297b39821870a5427563785647a8b3565612b31041320 (packedPaletteRows 14 0x308098080c022502266015220b8904c44262113104988124122e0603012) [exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa99056288734145327287091627a873918a563740a160a4146320,
    color 0x834827597930a9a264047658a69140579527a8936511623031240,
    color 0x476025387954993851a690745463a75618263a1508120a2162340,
    color 0x9542732a29608a8139802587a690458673a894165614351014320,
    color 0x63542840a937a5638071944579696517a72896150a12082172340,
    color 0x28425a7936083a52098621a7689704865941638a65143a1014320,
    color 0x3a87906228742963059a415678a631587748a596a912034145320,
    share 0x469258ba216639b73702917529ba8362489164355408071318670 (packedPaletteRows 0 0x0),
    color 0x9a49867520a8732534806968479021867a3692855611543031240,
    color 0x95287aa97068a52367809442a9503569a34971a55612431041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 1168] tree1168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7b52910896a8b23a97445706a3765027458526976413631051230, (packedPaletteRows 23 0x46102e9017420ba045d008a4409210a8844c2426108905088244410a19010c20860442c0294416940a49012212d0904824)) [(0x4923880465b1a9731a229a85a95b6075864ba6355616321014320, (packedPaletteRows 22 0x1380098804c044d201e841340279105c809e241110888815c109e0601014b6401302214400940b4843a411d1096824)), (0x942750a32b5a071384282ab756942b7546037ab46416361015320, (packedPaletteRows 22 0x2740139009c404e102704138041a104484221211050a8245c09220296c80861042c0212814920848442411d1090848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79ba5406826068317b55397a1342529566a5274bb841317032610, (packedPaletteRows 19 0x4f001f10114809a104d022680493004890442422108105026405b02298052a2095015240a50912842)) [(0x974560276533841a84628769a36978397b1235944701512082560, (packedPaletteRows 26 0x278013a00bc0155021e804b220b90104502a211710228481c142a091704218125c04919014c2046045ac0294416940a4905a42210910842))] [exclude, exclude, exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x2734b076846a9465937959a456597b319527665108132012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b42907952068a16344ab797b925a557a69431a6213140326b0, exclude, reject 64, exclude, exclude, color 0x8927208496067714962851a74565785386947a5341312032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b68015473847a3a680895246a4b8574694156b7ab13012725130, (packedPaletteRows 17 0x5c002c015d202e841340239104480a6204d04898213320258100b0095084a5015210e848)) [(0x73403859b896a3258a104387a9641574642816799612052714530, (packedPaletteRows 21 0xf8807c045d200e840740809804442222097090b8425b022d8056b00b5085a80ad281690854815214250904842))] [exclude, exclude, exclude, color 0x0273845689b617b49928a54a79a03b631982419123471023670, exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x5370123768980a56445a94a695a85696a852379120143213840, exclude, exclude, color 0x63705a4372b39857b08364917b56472861574ba112062412530, exclude, exclude, exclude, exclude, exclude, reject 64, reject 64, exclude, color 0x387a406284947a398975675638659a521796806112032512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017348a162ba93735b4956b549198634b23975485612582042310, (packedPaletteRows 20 0xc8006102f01018041a403c48222113084a82854122a084f02476403b02296016a02a4845241292056842)) [(0x4b97210683208a2a58a957651b4372b609a78526561351a043210, (packedPaletteRows 23 0x27001340098044c0145202e840d408ba013cc01e4413102884844211a091304296404b022d405690874823a21210916842)), (0x0158a2436799b0472a375ab9457736b80a23b759561b241013240, (packedPaletteRows 17 0x11a006a400d00a2601121089014c500e1210c8086044300a1281090884811a21210910842))] [reject 63, exclude, exclude, exclude, exclude, exclude, reject 63, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 64, exclude, exclude, exclude, exclude, exclude, color 0x06942718311809a65785aa479656803a2785656213493043210, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0xb470820765b359325614698b78952418a8a94165a9130231842b0, (packedPaletteRows 20 0xbd005e401b10094804a044c8802420510268421c1086061302456403b081d804ca10a5013248292048890)) [(0x49b0720639ab468451528b977898a54b1137485aa513023173420, (packedPaletteRows 18 0x1b040d4209a0104842e280512028842c242210970426818340919900cc026580524119120c884))] [exclude, exclude, reject 63, exclude, reject 63, exclude, exclude, color 0x0378560b41a17a3157a9b98768b75243ba25829124034584310, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3b8940766548129b307984658a9764793846556211532024310, exclude, exclude, reject 64, color 0x46b06087385782156179564a549478382154b95213023413260, exclude, reject 64, reject 64, color 0x03858a7a65b053b49946b57475673810b967a7911143204a350, exclude, exclude, color 0x3927a765b928b411469a58ab657b98ab6587250013032126730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a55602791b1437246283aba437839a546b938a5780162105b620, (packedPaletteRows 17 0x98804c011d082e21011049848442106085102476102b02258052a20b5011242252096902)) [(0x8725603794ab461b4228374a3853597841b43576a701621063b20, (packedPaletteRows 20 0x8e0046202300534807a042c8816421714008824c24060852c2026044b00a54412a02a4844a412d204a884))] [reject 63, reject 63, exclude, exclude, reject 63, exclude, exclude, color 0x36b8791a10ba2310158a81b5406857245b3a656524362024310, exclude, exclude, exclude, color 0x2b98832370a973b05286789b4068571b9758656514361014320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, exclude, reject 64, exclude, exclude, reject 64, reject 64, color 0x28a503694b74ab34737515178b479a58945abb8102132012430, exclude, exclude, color 0x71ab5614a08321604a7986414078562478a6b56328372024310, color 0x54620734873826849871579a12a16379354769a102598051420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0x8153a52646a07b375a29486724809854794871537610321431520, (packedPaletteRows 21 0x11a00bc105d08268057220b8904c40aa0a0d0489821140c2e0496c08b6015ac029405694024905a42252096902)) [(0x815b07264659a637a523489a248068547348517aa710321431520, (packedPaletteRows 16 0x8d004d021e6017220b9085c809e2105030b61053022d805294024905a422d2096902))] [reject 63, reject 63, exclude, reject 63, reject 63, exclude, color 0x84752369a140a980764756496074383624975b9121532052310, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, reject 64, exclude, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x430816262ba574357927a695b07596391657b97210431541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    reject 63,
    reject 63,
    reject 63,
    shareSome 0x09554a6147a702364b86752a68a3b7b9680b276939114320214a0 (packedPaletteRows 16 0x2c104d20268413408ba012cc016441121048814424061091050781244048d840ac08) [exclude, exclude, color 0x4653078a9295a4828640b1a74b076b397b965b6211532051340, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x042a6b73179801a65875b2b58a18736b0243b57a5631542023410 (packedPaletteRows 18 0x270809420ba0434c006440d14068843440a21093050982414109e061101496404b08258112c02) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x2a40158b5768589b63194a987365943b3745694102021631520, exclude, exclude, color 0x29b05144793ba967564a657351867363b54199a102024735120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    shareSome 0x56201284a80758379b74362a9b278a8975b37465b910314534120 (packedPaletteRows 10 0x17100b8084a4035081a810522018900c41260911030) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa2830454277b6196b8372605b2890b538683975b5651416032410 (packedPaletteRows 14 0x2b4015900ac405610070415810ac0256008a805310498421c141e0913014) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa9509218470a835687469572278637359a85746368101243a4120,
    color 0x6856247425a591a438738906879a46a5439a45729101312032580,
    color 0x359062859a047839652a57816454738a976219a4a810132412350,
    color 0x8165a379732404273186353a986184a6756a49717902512058430,
    reject 63,
    reject 63,
    reject 63,
    reject 63,
    color 0x4105a7469876321989750a3a741106274a7958215623539014230,
    color 0x658072344855734906893139817943785a2534977a12612062410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1296 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 1296] tree1296 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x295538774a075a9746126843b849663498a432898a10132012750, (packedPaletteRows 14 0xb10178086c025d0216440b210a8901c421a109704818182b2015840ac08)) [(0xa385b264b70746254716795895b86745892249838910123013460, (packedPaletteRows 16 0x3e0056202b080d820ac0456010ea0074809a045cc02e2817120b8825c40a60903030))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    shareMany (0x2408821ba893576a4b1364b2a5b745ba187374656410023531820, (packedPaletteRows 11 0x4e101f04058087a10445022204b08498284c1226084b024)) [(0x97061986325a2a28564a2139284a9b53a48374658410041351620, (packedPaletteRows 14 0x2740138809c023d401a900f4207a083d022a441710468422c122e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x364954726507898b51128463b65749865857624bab10312032710, (packedPaletteRows 11 0x1e800b10078029a10450092441710878425c1226060f024)) [(0x236b154437078a425b9a75b189ab8a6737ab83525610412023410, (packedPaletteRows 13 0x58409a0834c01a440d21069013c40a6121708498284c0c260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 64, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x426680a7ba8763457b68a356987b52a547b2303121041521460, color 0x256863508775243387a59964a14986846359249170312026170, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 63,
    reject 63,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 63,
    reject 63,
    color 0x35459364890678974a28734161248a28756762597a10123013540,
    color 0x375946a179a18928173a768a1590496a868473595620243023410,
    reject 63,
    reject 63,
    color 0x86017a645834162754238679a79259a8715375645910023438120,
    color 0x390196aa872586789382657a45676195452374914a10032521380,
    color 0x18564678940a367a318349951a7a35647723496a3420912025610,
    reject 63,
    reject 63,
    reject 63,
    color 0x6205246398971467285387298a97574965157364a810043153620,
    color 0x78573988a509425431426738a4375639563145299610a12027180,
    color 0x5604436678a2993a87829a16456398417289a1747a10032124360,
    reject 63,
    reject 63,
    reject 63,
    color 0x31159694078587a6785a69a497596a53185613424a20238021370,
    color 0x58416957a7376842197683394a603749a81635946420521081520]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2320 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 2320] tree2320 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3080 (α : Type) (reject color : Nat → α)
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
    color 0x01a2764437985a156895067279186a57154173686532423013420,
    reject 64,
    color 0x493867077531a86909582a1335668a947a2974865021042a12430,
    color 0x286797a538413726a4351609456658947596a2789001213435210,
    color 0x34775895490632315a604a281986598034558493a912721018720,
    color 0x828637aa95570924583409178a4569876169724575012136432a0,
    color 0x484613a5370679562893048124510564a3216945a978217023680,
    color 0x9478072a487894636510a93731556478223685a40912019562810,
    color 0x725179838438237693a4065154664a9574a69278a601213054210,
    color 0x69825344760541a640921a8789407a283a3758163912531072540,
    color 0x9695a4273891785475231609a8683756a24376a85601412032410,
    color 0x86037354198719622719a605a9508574393a54785642621013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3080 : Classical.choose (branch_form_goal 0 3 [524, 704, 1092, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 704, 1092, 3080] tree3080 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 704, 1092] [1168, 1296, 2320, 3080])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 1168])).mp certify1168 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 1296])).mp certify1296 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 2320])).mp certify2320 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 704, 1092, 3080])).mp certify3080 ht

/-! Split the outside-star certificate at the next block. -/
