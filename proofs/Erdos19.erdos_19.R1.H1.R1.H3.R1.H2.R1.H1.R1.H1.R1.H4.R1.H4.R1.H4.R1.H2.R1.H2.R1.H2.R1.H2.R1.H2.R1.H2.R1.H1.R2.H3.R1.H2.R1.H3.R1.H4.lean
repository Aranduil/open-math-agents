import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2592 (α : Type) (reject color : Nat → α)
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
    reject 0,
    share 0x0a95432385852979a5638a0184796337206a516a749491124016280 (packedPaletteRows 1 0x15408),
    share 0x65a0654a250749379874153a439a7678236a4194286091120381250 (packedPaletteRows 4 0xac802d0822820b408),
    share 0x026a437895467a639876051a145783a89420167a329395123018250 (packedPaletteRows 2 0x2b0091410),
    share 0x63a047743a15962846507a964383596a8350a794835592121017260 (packedPaletteRows 1 0x15900),
    share 0x7241036a910568a3986593871a86928647592a37546a01240527410 (packedPaletteRows 0 0x0),
    share 0x680549a3862094a53678396114a763473821959327559712a018260 (packedPaletteRows 1 0x15880),
    share 0x0a273986a1584763439817059578a171509a646589a4a1232052630 (packedPaletteRows 0 0x0),
    share 0x07345295483a82a36689a3058a637929a0678146951561214014230 (packedPaletteRows 0 0x0),
    share 0x6204899570531a9324a738955796a885a6327437546a81210476210 (packedPaletteRows 0 0x0),
    share 0x5461148520a83965a9825a4383974537496182a9867097120327150 (packedPaletteRows 0 0x0),
    share 0x397895a74219570647662845a98526a46283572a387560131012340 (packedPaletteRows 0 0x0),
    share 0x6475092498a0426151497a153676898632759437a84081230537210 (packedPaletteRows 0 0x0),
    share 0x9638748539a74506186627352a1759495a28767a918560231012430 (packedPaletteRows 0 0x0),
    share 0x29693aa387954274245706a8345687126758a982569560a13013240 (packedPaletteRows 0 0x0),
    share 0x58759687201a36a649740a5164a918063a945734896481232027310 (packedPaletteRows 0 0x0),
    share 0x699aa457752189137274360883746a46a1839238549580125026170 (packedPaletteRows 0 0x0)],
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
    share 0x072a399325957616848a670361945a80a257a786419563421014230 (packedPaletteRows 1 0x3420),
    share 0x56a430650216837a981974a649251735794a287a645971032425310 (packedPaletteRows 3 0x564022820d408),
    share 0x0283349897652a645a95074113a6787a6095857a916564123013240 (packedPaletteRows 3 0x56040a9005402),
    share 0x74a508285603829a924829637a39a52157963867345601410315420 (packedPaletteRows 3 0x56401f100f808),
    share 0x432367a79856208493589703a656436a29877a85914081021417230 (packedPaletteRows 0 0x0),
    share 0x4187459a323567047a60a891a8793102784562849a7562136012430 (packedPaletteRows 1 0x13880),
    share 0x3529789a370491a247820465a65938418567618a579871023463120 (packedPaletteRows 1 0x7802),
    share 0x3940a7698a4567a581a79504754631052a788731296562123013240 (packedPaletteRows 2 0xf1011802),
    share 0x4a9637560265a3325739048a69534758716a28a9146871012429130 (packedPaletteRows 0 0x0),
    share 0x976853464069a837414329756512938571642894756a70210512830 (packedPaletteRows 0 0x0),
    share 0x7a29a586140568393549a4037657961a68a27327645481021371290 (packedPaletteRows 0 0x0),
    share 0x6a071873944527a83548943506765992a673268593a581021361240 (packedPaletteRows 0 0x0),
    share 0x8a2947372815630a936536787a91584859766875a41560142012430 (packedPaletteRows 0 0x0),
    share 0x8a639445a6682974814508799a3174257a683827a16560123013240 (packedPaletteRows 0 0x0),
    share 0x5423102505769436467489a57a9853a638749487a23891021371250 (packedPaletteRows 0 0x0),
    share 0x495a67247568438a71478509a28169398a572895316560132012340 (packedPaletteRows 0 0x0)],
    reject 23,
    reject 23,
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
    share 0x06a3478954862a59486207157829479031867836951563215014320 (packedPaletteRows 3 0x56401a8403408),
    share 0x4703257a6974354518a926256a1896185a748a37954a81020461720 (packedPaletteRows 2 0x270093404),
    share 0x3906152a875673907518a6a94183648290a528a5794564123034210 (packedPaletteRows 4 0xac041e009e8413410),
    share 0x530485a358917263989426a12894a641a69385673457a1020615320 (packedPaletteRows 0 0x0),
    share 0x3a84729538450a796076948a68593105698a2986a71561213013240 (packedPaletteRows 1 0x7802),
    reject 23,
    reject 23,
    share 0x5a07a39368269144a317856159843982456a84256a9761020453210 (packedPaletteRows 1 0x11802),
    share 0x8240a5570613597a659473937865794368a237648926a1210324150 (packedPaletteRows 2 0x132011810),
    share 0x97a2879a158437543a957624867368512a49a213498500610462170 (packedPaletteRows 0 0x0),
    share 0x5a79182786692336405364874897358420975675a49961021451230 (packedPaletteRows 0 0x0),
    share 0x782456389a4792a4715604a8978436a875616321a87560123013240 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0xa4059367726483494285175348a962513897298573a381060125640 (packedPaletteRows 0 0x0),
    share 0x9351784a68a3873238967aa43679172650984a67825560124024130 (packedPaletteRows 0 0x0)],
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
    share 0x6414393772a4876258069492a47879085326a892567500131621340 (packedPaletteRows 1 0x15802),
    share 0x7a460a087534851253869753289a698751a41a69524903120426130 (packedPaletteRows 4 0x4c803e021f0055410),
    share 0x5673978025a6394287034aa456230648a15773a4695491129057120 (packedPaletteRows 4 0xac0445101a840d410),
    share 0x62704537a56384539879a506487631038269a5986239a1241017240 (packedPaletteRows 0 0x0),
    share 0x5870a994463128a73072839424965781709313574a6396125065120 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x85173246a05469439407866578a30268a754748a9259a2131051230 (packedPaletteRows 1 0xd808),
    share 0x0a15348576a9679364820a93582478a043165483617492129078120 (packedPaletteRows 0 0x0),
    share 0x5a637890452636a073891583a94768703a25245673a491214058210 (packedPaletteRows 0 0x0),
    share 0xa6308a45256497875963480a5497130752a896497a5781231061230 (packedPaletteRows 0 0x0),
    share 0x71634937250374a2548a05979736a858619482951a6590142826130 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x41950637983556a7938462268a47a42761858a74125670130524130 (packedPaletteRows 0 0x0),
    share 0x6997a6352418548867a293248a37173490a673586a4480125056120 (packedPaletteRows 0 0x0)],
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
    share 0x071984657a89256952730a4896526210a597a987416563314024130 (packedPaletteRows 4 0xac013d201e8409408),
    share 0xa8933a069728354216854759261a481593676438a59751020461320 (packedPaletteRows 4 0xac085601228411408),
    share 0x073298a947356a89a861048534764860a2911429587562135041230 (packedPaletteRows 3 0x3d201e840f404),
    share 0x35716a54214098a8685927a49628a709a8167547536481023635120 (packedPaletteRows 1 0x7808),
    share 0x8510a6194a368736467a98052398754a3976957a614790212452180 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x58716193062987498734a5348561473285692357946a91020453210 (packedPaletteRows 0 0x0),
    share 0xa269148556a73759758634586a4989172463463718a700210432150 (packedPaletteRows 2 0x2b1015804),
    share 0x75a367425973835359841a942a6868a9504329784a6031012426710 (packedPaletteRows 1 0xf804),
    share 0x4768289a0629473755a3918497831583125a6454736a51020631290 (packedPaletteRows 0 0x0),
    share 0x627a458734780195482469a7a8295638296717a6253560135032140 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x672191581672a791a956834389a53820795689356a7560424034210 (packedPaletteRows 0 0x0),
    share 0x96792505784934526183a78a6132485173695384a69a41020361520 (packedPaletteRows 0 0x0)],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x50762338a64307a854a59287627589876a513437456091210416320 (packedPaletteRows 0 0x0),
    share 0x044279738516899a556904a18a51349a2076372a658651283013240 (packedPaletteRows 1 0x15808),
    reject 23,
    reject 23,
    share 0x38a17626a9952445a2087674359a409871569567384671023453120 (packedPaletteRows 1 0x7880),
    share 0x47580a37234692770835962a596865a94187a695174891012425130 (packedPaletteRows 1 0x9808),
    share 0x958a7a820176346a26913713982a6421985727365988605107325a0 (packedPaletteRows 1 0x9804),
    share 0x2580a9946a61726735846309a3964807328a458359a391421015260 (packedPaletteRows 0 0x0),
    share 0x82a734985a31063a874963a516435969452a4976281650218014230 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x5640a8375034897327168a672a597a495128a489675081230126430 (packedPaletteRows 0 0x0),
    share 0x89a37a2661836353451807124a97a867954325786a9970412042610 (packedPaletteRows 0 0x0),
    share 0x0936238952a77a5907856331674987926015625a781564184014230 (packedPaletteRows 0 0x0)],
    branch [
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    share 0x0567a148591a0749578345262347988673941a2486a901320623150 (packedPaletteRows 0 0x0),
    share 0x32894736145607a7647159a86584a9a258977895326960213013240 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x9247158a36a567231509787943612368795aa4879265601a4034210 (packedPaletteRows 0 0x0),
    reject 4,
    share 0x56a898136a05a7970514869416720734698a489537a652312024310 (packedPaletteRows 0 0x0)],
    branch [
    share 0x68409a6470251835942973a85976838543197a37645071210356120 (packedPaletteRows 3 0x56201b020d804),
    share 0x4908675985671a536731920418237425437a3a75498a60216432510 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x409aa6755729085738491685367a98523641219a8450a1320413270 (packedPaletteRows 2 0x131009808),
    share 0x8208971aa7367454567893647395539124681934682360210542170 (packedPaletteRows 0 0x0),
    share 0x62503790a264a98843a5762876935984617a4a65189071310425130 (packedPaletteRows 0 0x0),
    share 0x858273452036a9615079685a54a931a670249868974391421018250 (packedPaletteRows 0 0x0),
    share 0x19748659243a8746a582940791a75676a532738619a650321021340 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x65a05489139a7359726154a2754648a12769169734a390210472850 (packedPaletteRows 0 0x0),
    share 0x257374a0478971a8690314438a150869a23754a8237391625056210 (packedPaletteRows 0 0x0),
    share 0x0113788295a668779345029a6483085947a227a9618564316024130 (packedPaletteRows 0 0x0)],
    branch [
    share 0x49712a4685a708693a923907588a735238a46957436590121631420 (packedPaletteRows 0 0x0),
    share 0x8850413a9609578446373261a879a664a953216a729972150321580 (packedPaletteRows 0 0x0),
    share 0xa92468592338067a739754284795a1a350796857346860121415320 (packedPaletteRows 0 0x0),
    share 0x948205563a794298a6a2971323587aa546937147365370110615420 (packedPaletteRows 0 0x0),
    share 0x88076997504a814a3752a6983a75466951a37236274962110352180 (packedPaletteRows 0 0x0),
    share 0x4432a291690a5852823a15797a8392916a347557634370160541620 (packedPaletteRows 0 0x0)],
    branch [
    share 0x764501a46590148785956478a3738a658a9314a8329091220326170 (packedPaletteRows 0 0x0),
    share 0x7950a8a41345263834726395088a29847a53835417a791621061420 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x661904749557a8543471823693782185367435827498a0210362510 (packedPaletteRows 0 0x0),
    share 0x6370a85a654192975a78230643976a8193a58415379591224048160 (packedPaletteRows 0 0x0),
    share 0x68876372450369354a7924169216a8935a74143a9787a0210412360 (packedPaletteRows 0 0x0)],
    reject 23,
    reject 23,
    branch [
    share 0x007516a645529438447509a66489a73a6870523a968891231721340 (packedPaletteRows 0 0x0),
    share 0x443a2683a528097647160945968a5198256767319a8a90123713240 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x55710aa38997264963841539a1688a7324654826957670120453210 (packedPaletteRows 0 0x0),
    share 0x86709248947a6340938a25a2571857a390643619a578a1231051620 (packedPaletteRows 0 0x0),
    share 0x539a87692a0164448273956387255138a7649475386760120453120 (packedPaletteRows 0 0x0)],
    branch [
    share 0x59a047438a681771887a3604547693083614a2635a9691225025170 (packedPaletteRows 0 0x0),
    share 0x8237a5936a23075294a78593a134685426a98497256650161014230 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x6650a85475389810834a1574136a354290a8837a946491227076210 (packedPaletteRows 0 0x0),
    share 0x64285a973956637a581204385a9497468a5229a6487840113032610 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa805169154098743a6874a3937849673425a6163725961220531280 (packedPaletteRows 0 0x0),
    share 0x7686394752940345a93075a8286357a168393925416a50112826170 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0xa37405376294238a8716548526a167835a94425a639560110427310 (packedPaletteRows 0 0x0),
    share 0x648557510a6367a2391485374892982467358456397790120324610 (packedPaletteRows 0 0x0)],
    branch [
    share 0x6776639140198a8a4287a539342596954172388a354091520327160 (packedPaletteRows 0 0x0),
    share 0x665a89529078415433492a564a8973183a761324968a82010362150 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x6958529a741845728a3756a4256919426a388a12964603010342150 (packedPaletteRows 0 0x0),
    share 0x5983a4609a1386907169437341a5367028495436728491225057210 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 23,
    reject 23,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592 : Classical.choose (branch_form_goal 0 5 [532, 2592]) :=
  from_hybrid_multiple_tree 0 5 [532, 2592] tree2592 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x278019736a05764894385369752aa4398a9325536a4691421021870 (packedPaletteRows 0 0x0),
    share 0x39275a64251892078a67486a52923816693a5756347750411083420 (packedPaletteRows 0 0x0),
    share 0x2680759457350128849471a395534867842a31a9346091620316250 (packedPaletteRows 0 0x0),
    share 0xa6182952a864592597a3980726745268a7638965374870411041a20 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x02a649351a9437946876854a0187429605683179852563217012340 (packedPaletteRows 0 0x0)],
    branch [
    share 0x5819a265437a840283576426389a7a8335a64936457940211071520 (packedPaletteRows 0 0x0),
    reject 24,
    share 0x9850a673122591786584752609479606819472643a8891323043150 (packedPaletteRows 0 0x0),
    share 0x8440532739879671956096854a8a755672803996a17653121012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0xa698486304793529a4753809a675129014a8568a567651322021430 (packedPaletteRows 0 0x0)],
    branch [
    branch [
    ],
    share 0x47254a64a9a05378936588034138960693514a5169a391722012570 (packedPaletteRows 0 0x0),
    share 0x8750a4a452450a61869826359345872691387a61394091720372150 (packedPaletteRows 0 0x0),
    share 0x654832735a94a614836904858a495132a9857698736560211012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x293778590314863475a05a9687a64565903781936a1561422012340 (packedPaletteRows 0 0x0)],
    branch [
    share 0x486340967517629847a5298306758923574a86365478a0211315420 (packedPaletteRows 0 0x0),
    share 0x48a059231a85732646896a3507876407648a2975198591321071230 (packedPaletteRows 0 0x0),
    share 0x581579795262940873a834a98a67234608375936457930211a61520 (packedPaletteRows 0 0x0),
    share 0x691054a238618765a03865473847299473108683729475212093150 (packedPaletteRows 0 0x0),
    share 0xa625795790628445107a491843816a7840652958a36891323037210 (packedPaletteRows 0 0x0),
    share 0x915a2865a574813677483965564729679130484863a890122042150 (packedPaletteRows 0 0x0),
    share 0x106a7249865293a74478360594387a0572a49664879a93211051230 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa732588524430648a9791467a529814779a81575a98560132012340 (packedPaletteRows 0 0x0),
    share 0x674092a364683774158983a2064a6905879a3283514391521012560 (packedPaletteRows 0 0x0),
    share 0x74582aa2937645964136748a4a759113506978296a5650312012340 (packedPaletteRows 0 0x0),
    share 0x7530a98413814a4656798503937a6206317984a8734491522027150 (packedPaletteRows 0 0x0),
    share 0x3620a4688193641970576a489347864781903585379791522052160 (packedPaletteRows 0 0x0),
    share 0x5a63134857867256a8472a0337a214a634798564735480211051620 (packedPaletteRows 0 0x0),
    share 0x90283591935a8a346168a24954a6726341875947365a82010541320 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 5 [532, 3074]) :=
  from_hybrid_multiple_tree 0 5 [532, 3074] tree3074 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    branch [
    share 0x366970a8175089a274a23526489a281648976565437871031451320 (packedPaletteRows 0 0x0),
    reject 24,
    share 0x87709a6a424916577433498594a52338506725896a7581021312640 (packedPaletteRows 0 0x0),
    share 0x6738928375146991634a76581958a3702856428a579560241012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x30a46357a239784926856103271a95059678786514a561842021430 (packedPaletteRows 0 0x0)],
    branch [
    share 0x7257a34836049125a966084971357486802341489a393126a018270 (packedPaletteRows 0 0x0),
    share 0x755814475a02a193983603a84189658097433496785931262026710 (packedPaletteRows 0 0x0),
    share 0x6172a0a753369841453894a7296a155890644829576850132462310 (packedPaletteRows 0 0x0),
    share 0x612608a982571654358473967469533954784375a82870120342160 (packedPaletteRows 0 0x0),
    share 0x760981a8509327a43651a387483a61872a593762549931240546210 (packedPaletteRows 0 0x0),
    share 0x287441397905384368a42765965a8459617365871a9a70120652140 (packedPaletteRows 0 0x0),
    share 0x296a91734a3516563735820434a879604875569247a870121452630 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa34285596267018746a74318293a2964693a1774356081950173520 (packedPaletteRows 0 0x0),
    share 0x38a042235a961867849846597175349815a6563972a7a1020163240 (packedPaletteRows 0 0x0),
    share 0x9564a88397735a3a74932596a15236406857296a748560121012430 (packedPaletteRows 0 0x0),
    share 0x384052648a658964389a62155a97139a147627469a3a31020172480 (packedPaletteRows 0 0x0),
    share 0x573084638274257a69341568a658914a75937436592691020123780 (packedPaletteRows 0 0x0),
    share 0x41598647267a289a134789067928349a1876578369a650132023140 (packedPaletteRows 0 0x0),
    share 0x092678a3073431895879465a526a899a586126587a1654132012340 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 5 [532, 3076]) :=
  from_hybrid_multiple_tree 0 5 [532, 3076] tree3076 (by decide +kernel)

private def tree3104 (α : Type) (reject color : Nat → α)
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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x683074239a5326a59764a80394678107a6594332549491821017280 (packedPaletteRows 0 0x0),
    share 0x1625a493877a8445389705167a289696a571526379a640312012380 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x9620a498539a471574832a738254a8374156841a376091620568120 (packedPaletteRows 0 0x0),
    share 0x5671648298617433594a764869a5174893528357942902010352160 (packedPaletteRows 0 0x0),
    share 0x0276759378363986359807893741908a45261862594564211014230 (packedPaletteRows 0 0x0)],
    branch [
    share 0x4605a941a0728578158927349263743746915887496891230536120 (packedPaletteRows 0 0x0),
    share 0x97783a36a27804845690253a56429184759345a3698340211516720 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x3146093662879a5879a4566854392487513a75481a2a90120724160 (packedPaletteRows 0 0x0),
    reject 4,
    share 0x36a5372139848a74571609a796459a60574864539a8580122426310 (packedPaletteRows 0 0x0)],
    branch [
    share 0x57518356609a31a4936a0487246387081a943548625491722025170 (packedPaletteRows 0 0x0),
    share 0x753a1984a63195435947830638a94751a4765246781870212062530 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x372969723a6545773948162461a71a25483995a8342a80810412570 (packedPaletteRows 0 0x0),
    share 0x3654a9908723a1787415a97498312839654a5372a46091620586210 (packedPaletteRows 0 0x0),
    share 0x35943149581a37417985068279a678a063545a83974650212472310 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 23,
    reject 23,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3104 : Classical.choose (branch_form_goal 0 5 [532, 3104]) :=
  from_hybrid_multiple_tree 0 5 [532, 3104] tree3104 (by decide +kernel)

private def tree3136 (α : Type) (reject color : Nat → α)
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    branch [
    share 0x38278724290a7492365a9148964a814981576375463a01530165720 (packedPaletteRows 0 0x0),
    share 0x874229467598958476a5074348936a6853273179568560121031240 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0xa48735627651756628194346592859237a412748a950a1900142760 (packedPaletteRows 0 0x0),
    reject 4,
    share 0x08945257287a249083714637861a231570898279a3565149a031240 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 23,
    reject 23,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 0 5 [532, 3136]) :=
  from_hybrid_multiple_tree 0 5 [532, 3136] tree3136 (by decide +kernel)

private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 5 [532, 6146]) :=
  from_hybrid_multiple_tree 0 5 [532, 6146] tree6146 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 5 [532, 6148]) :=
  from_hybrid_multiple_tree 0 5 [532, 6148] tree6148 (by decide +kernel)

private def tree6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6176 : Classical.choose (branch_form_goal 0 5 [532, 6176]) :=
  from_hybrid_multiple_tree 0 5 [532, 6176] tree6176 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 0 5 [532, 6208]) :=
  from_hybrid_multiple_tree 0 5 [532, 6208] tree6208 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 5 [532, 6656]) :=
  from_hybrid_multiple_tree 0 5 [532, 6656] tree6656 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 5 [532, 7168]) :=
  from_hybrid_multiple_tree 0 5 [532, 7168] tree7168 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [532] [2592, 3074, 3076, 3104, 3136, 6146, 6148, 6176, 6208, 6656, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 2592])).mp certify2592 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 3104])).mp certify3104 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 3136])).mp certify3136 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 6176])).mp certify6176 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 6656])).mp certify6656 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [532, 7168])).mp certify7168 ht
