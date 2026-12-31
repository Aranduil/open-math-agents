import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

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
    shareMany (0x5823bb3714017a967a459a02b249a73189ba96b70603125542130, (packedPaletteRows 20 0x5c402e021700494408a1045022280472209908344826220904268180c091d8408c0826011a481d048880c)) [(0x4b23b958aa09467783a2670a9134685516729ab50601123531240, (packedPaletteRows 24 0x4c8026201304098107a105d021e440f120988444302a090504258123404898810c2085103a842d410a9207488420c21048e812)), (0x372b89b5607342a85a97a403b419a58194b2a8676001125541230, (packedPaletteRows 18 0xf40078803c101e0212811724098a04448262211030881213081d4810a10b4a03a301d0908812))] [exclude, exclude, exclude, exclude, color 0x2081460b35678aa74b33a5788673a4956b4567b112280a52130, exclude, exclude, color 0x3728059b0759642567448673683aa98b14389ba101252431570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7a309509841586a158646b1732a493248768467ab612250732510 (packedPaletteRows 17 0xf8807c0455082a80890c088091c030d8806c0295104a8429411691014605a0c11025480c) [exclude, exclude, color 0x0a3928ab9148753396727438683b47657549656125180042130, exclude, color 0x2800379655b7631ba543ab59b6a9a41b67456971322906a2130, reject 25, exclude, color 0x8144a3a702368923a867531b6b17b27a9175a56056254041230, exclude, color 0x31049056a2675b7422b57697648456b3b57146a123310b43120, color 0x17634598092b428b72b806b967a036918746965321174041320, exclude, exclude, exclude, color 0x96438b5807a34382915706a74920a3757a368b6112564045310, exclude, reject 25, reject 25, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1306a05b672ab68a485348798634589476a27b364b21120731250, (packedPaletteRows 16 0x1c040e0126810740459084c8226210f0c078242c0c218112c04a5084a410d0612824)) [(0x10aa850672957684393547876854a9b48a182746b421120631250, (packedPaletteRows 17 0x1340439084c410e024f00c96205b01298046a2094a05a4125181284894212a0c0d048c80c))] [exclude, color 0x250a6076583476194839471b7389798162465b8132240192630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x294a6017ba18567848317a3ab44936b85b6246512b320043210, color 0xa16b256905986a73947698a6422407813754a8b028153431560, exclude, color 0x08751849354692264a3745795892168464a7bba136230071250, exclude, exclude, color 0x1a0805b6396a57b43789627a4b29b7a89a31678412210632140, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x719b63a610875a349890465245a9345a0788b7425223121046730, (packedPaletteRows 21 0xf9007c400d08068111402b9205c882e4217208a8184404a58092c0285201a88194114910548242302d0856812)) [(0x0415473ab2893b963237a949a36546580ab8297b16a5121045230, (packedPaletteRows 20 0xc2006042e84094044a015c881e240f10868824404a60182c2016041300a1480ea10846042121d0612824))] [color 0x2458904b317483a1657832992b8657646b854a6136120072530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x489605b62b599268437961a7360527387318a18105214437260, exclude, color 0x2834a567a432b973b97519b84508263775ab896104251138240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01574b32a92a7895328658796464573498a986455613120041230, (packedPaletteRows 21 0x1900ba801c882e2817120b8885c422e208d048282153102d8416c02a5205a882d4214940b46052109d060e812)) [(0x218b4452a10637899a436309786789456078792b7935121035240, (packedPaletteRows 23 0x5e800b04034201a045c902e440d20848885430260487012b6805b1029840ca40a51022842d281492064603210a90616812)), (0x037796484618ba75a34b99b428293b4560782a96ba11123032740, (packedPaletteRows 22 0x308018102a042d010e804d1406890344216209503058122b40158404c0285202a8815420a92054882a3015060a812))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0747293654829abb39a7a85a84b38b5492a5b56311120041230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a0b80948482a732a5176382634b5764a6879b231b120471a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9236a0b857147963a6459743b31ab28b89a144658521120042930, (packedPaletteRows 12 0xc804e202e808d21039043c441e0616d00361052902d280c824)) [(0x4a36b154927923082ab5884b7b71864087a353655615216031240, (packedPaletteRows 23 0x2620130401804aa2055022a804f24069103c501e1817048782114092e0192c4036044301254814a20750402501d2112848)), (0x923a50878a148963675b37359314297b692154655b21170042630, (packedPaletteRows 14 0x32013880ba0254901a4415210a9045c412e0188a40849042422120948c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x20781056a35196859a7476814937463782964a8132250432510, exclude, color 0x29a74706931406587946a5a583478035a251a06132219532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85a62097b59a73135448579a2386318a656b8b7123120062190, exclude, color 0xa4b033718397676a896a432983b4827a164659b012240182730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082133a74994b6577358a87262718636495b56815615420012430, (packedPaletteRows 19 0x6402f00534408a020c902a420711098244c10aa0615012a6805b10098046a10b50452502d2214908)) [(0x2746ab3a95095468495780b4aa6b29156073b2761711132023540, (packedPaletteRows 21 0x118103a013488224217140b890444416209504888181c04aa0186d0046044300a54810a0834881a42211812842)), (0x0b2733a84984195763ab17b2928917aa495957b85615420012430, (packedPaletteRows 21 0x17c000c8035082e8115404892034880e280d12038881c4222180d03018095340098046a4035081a82292216842))] [exclude, color 0x0314975a6aa25872974b6a28183656078253797434121036540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08373a42994158a47866237a8653a29775a6156115240012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0283a7914859664979762a2864534a89a597456315120042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063724a52934169b8796ba8159478978236a8b565614350012340, (packedPaletteRows 18 0x32015402792044881e420320848905c440e1815042180653402d8044a08a4a052422920968c0)) [(0x4a3150986b871a3434975762a541b72b4a9b89549612230052310, (packedPaletteRows 16 0xc8055401e80954028920343022091701278063b100d8052940a4843a301d090e842)), (0x125375478b4069857159062a2b46796a0b36a937b934121032540, (packedPaletteRows 16 0x1c400e020a8055208a8842c412a090f0249806430215808ac02850442502d1814842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x916807a7424b8a35857668514a4a832735764b2312260057310, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x065478a7648a594355678b15422a398713764a23122b0017350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63b2a084a2798313a925764a757564898956498112130054320, color 0x59b4603a7784921644899a238531875683a6b26126120053140, color 0x0934735516ab7645aab84718231570868ab57b8223124041530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a98648735437a1596a27a93867139ab6175456b911240058430, (packedPaletteRows 13 0x19002c082c901a280503088061308098104c0455103a84112416904)) [(0x0796bb739282963348a1a38595a63842849714561611250045230, (packedPaletteRows 21 0x19005c045d401e880f4087a0134882e2817120a8885c422e20910c028122404a58108a20b5085a8215220e908)), (0x216690347ba97648a3b1384a9578a9b95a862456b412210052130, (packedPaletteRows 9 0x190089101c841641150c058243302214206908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a9b1b934a9764973284ab7a234b8217a945657613260082130, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x796a843ab97053582391380732a41867a945620014252164530, exclude, color 0x247a063354b976b3883ba96794ba98a562a8650112210642130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013743b4684ab65a76598a67429a5925a17b57315612230012340, (packedPaletteRows 16 0xc804e012e804f24089081c482222090c088184404ada006c2095084a482d2216904)) [(0xb2574039a947986386151a67968a48216a9973a55614230012340, (packedPaletteRows 15 0x5f002f4001900bc405e082f0217804bc0115021e440f20818092b01114414910)), (0x03574b3aa94967b1a6952b19462a48216b797b3a5617230012340, (packedPaletteRows 19 0x6402300894403a1045011e44171088882243022049100c8680430815808ac02851042840d2410910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354976a8b0782261aba0537823456156087489367b12134045120, (packedPaletteRows 17 0x13a003c102d00a6480522099084c822a0254d0046104b00994404a0894904a44252112904)) [(0x0a257b5968697941384a83731846b784065297461635121045230, (packedPaletteRows 23 0x5e40030215500aa2055080e8115404aa015c482e221710428214c0c26048f00c268013082d8096c02b51052841d4114910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b701a0569432943b4b68a9a68a82964846a106123210541230, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x673a80559418316748b96a48b602178a4a9b5b5172243032760, exclude, exclude, color 0x03b47a956b62187a96b473456816805b8475395212137043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4213a1587024689a5b76781b46b34a7ba219375a5606253031240, (packedPaletteRows 14 0x1310138029a011c881e221301268064b08258102c02a5204a88214212a08)) [(0x3247ba9450738268254bb8a471a63849a3b61b935601525031240, (packedPaletteRows 14 0x228405402190454502a24031088812340486018ec40b5204a88254212a08)), (0x8a2b41845074926293759384a3a75987b816153b5601a25031240, (packedPaletteRows 16 0xbd004620230055440aa023500ae4817220390434048e0192c20260122880d4208a08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x347298580627a97a382475a91348896721a58651066a3031240, exclude, exclude, exclude, exclude, color 0x98827aa64a753b53614014874728258a37b1565102636012340, exclude, exclude, color 0x2b145a836529964b8086b349536a7951a18b565301924041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3768a05b81b236562814a5473497a274853593469411260037210, (packedPaletteRows 11 0x3d00a24811210890454442a0615012b6205a9029440aa10)) [(0x5483b05a72a986572b94136759a53b46832861b96912210031850, (packedPaletteRows 11 0x25101e84094084a013c882e208f02498064308294816a10)), (0x21768055673916a9a874a438536a58b3762b9a864512290032710, (packedPaletteRows 12 0x1a105d00a6241511078603c10a6061701288065b011d8048a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x42653579b8a562974b896537861037858549397011242031460, exclude, exclude, exclude, exclude, exclude, color 0x706306ba823456a689419b732589b85a3417a98412210731460, exclude, exclude, exclude, color 0x2510a9937a5b768b4345615b86481732b7a486a012260432750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02356381aa71b6941a95b388b4a937960b594b566525124042130, (packedPaletteRows 21 0x18408c0415021e8085402491044822a2807120788244122a084f02498093c031d8806c2096023a9019440ca08)) [(0x02659351881b6a943ab79a5ab74637a1065b49566523124042130, (packedPaletteRows 17 0x18407c0245101284054082a01449022281104888214c0c2e024ec0846013a900d4412a08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1439799706a752326a455b26a9a476b18a54665201153031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b2598075963732b9168614358a268578912556307714041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6933a05a7157b648b4b45875269432947a87b18a4812210032150, (packedPaletteRows 17 0xda006c4036041b008d8029a804d1022841340239101c842e22150c036021b00a94814a08)) [(0x294750669163a583b85347a8a7349ab5842b71484812210032160, (packedPaletteRows 15 0x4d402684114089a024d009e480f220a8825c109606070245809530219480aa08))] [exclude, color 0x3b710962408a5ba47278982546791b5a8537a56415283032140, exclude, exclude, exclude, exclude, color 0x71a408ba586486b6b57a265347324578487a395312210032160, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x213a6567a9753655407885734640867279a1698012213432150, color 0x5ab8064924375bb8476b8232463247686a5848711125003a510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x739b3a84525469276b6875a1ba54701b9585a2898401123031270, (packedPaletteRows 17 0xf8806c081d080e8107402b9204c882e420d110a882340499810cc0466011a88214206a08)) [(0x9831872452476b754a04683a1b3483a6b8762a375601525031240, (packedPaletteRows 17 0x13c009d004e202704138109c044e0127004f5008a015c882a4115048b8183b082d8116a10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84250a36b39a6181654925743a9849486a573658b711230052610, (packedPaletteRows 6 0x320118204a011c121e0844c04)) [(0x0425b68941a963837641237a87a9b8974a26837bab11230072610, (packedPaletteRows 16 0xc805d401288094084a012c9016440b210b8905c4122018ad0056202b0815808ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0951b46a34a698867434276978a278b693678a8211230071340, exclude, color 0x08583535479a06a94a936b26a362a98596485b4112241012830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x053632a8aab75962147697519ba5245608776943b742131043620, (packedPaletteRows 15 0x46200308034085a0114880e21110c0a8214c0c120190d0086200b080d8110c02)) [(0x0a569232ab382564769b768317b891897248927b5641150041230, (packedPaletteRows 15 0x6402f0815500aa2025082a8115404aa011c822622170c056102b022d808ac02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb17743a508973146805782a5636a502758b4296236141025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0465b477b32861a9236378b1934ab28a9678a974a711230064210 (packedPaletteRows 15 0x6402ea00940459202c8416411710438214c0c1a024ad0056202b0215808ac02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a4b988b7549133541283697152b549a78385a8217720052410, exclude, color 0x07a86b45684b3a3849485ab7a572506853a76ba112231012340, color 0x35ba089a59b87144879574235a2173688b94267123140023150, color 0x075a3876471989648657693475124958356899b211230043270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092b4a8642a7537592756ba81659b183567a97835631120031240, (packedPaletteRows 16 0xc802540268813404b9103c842241091404890244412210d0c028215b082d8084c02)) [(0x132420465798a8a69504597ab7864b9a7319752a5631126031240, (packedPaletteRows 17 0x118208a101d022e8087402491054820a2415108b8823c3022061102426105b02218090c02))] [exclude, exclude, exclude, exclude, color 0x09b17946a8348a5a548627569382a6946845956312250042130, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0587147b9234ab63a298a859475ab39928a544566b13210051230 (packedPaletteRows 11 0x6402680912403910448206220310828603c122a024f00c) [exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x593a06b967543a3a4654628b4a922174867ba8b123150021530, color 0x328096b7815a42b577a184a5471b56728347594123340053210, color 0x7348376a58272157aa604898156359806746510029121654230, color 0x01b2a923967b48276879137683b55a78b998b65315520041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02697564697458aa814982a4614872350763a569b137121032540, (packedPaletteRows 11 0x610030213440aa101500a2421512098604c12160487012)) [(0x2a4597414095867781a5807a431862450676a732b636121032540, (packedPaletteRows 9 0x13500aa2055020e411312088884c42262091012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x231864a450b4a768ab73a7b947489907b6ab38565612231012340 (packedPaletteRows 10 0xb008d5003a204d010644011406884440c220495012) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x379106a4675392a8785649453a52786996481b8213210051230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x60b7105ab8a746335458397423a8529436773a169412210672150 (packedPaletteRows 10 0x1b100b8106c044510224817220b9085c82221811042) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x47098a1b43a6354238b667248992867ab678aa8019210632140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x024378597b59851b838ab293219baa5904869a741643121042530 (packedPaletteRows 13 0x18107a80150092410f12078883c421e20970c038243410aa048d012) [reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x19643ba2078568347907385498563a850217569a5621194041230 (packedPaletteRows 10 0x2f1015404292034881a421510428601410aa049500c) [exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x6773054a9923a7b34a68ba532582b162689575468b11240061430 (packedPaletteRows 0 0x0),
    color 0x7647248519036a78a15705a93182354506762957a934121032640,
    color 0x4880760a5572389623593a9145734249586931a50917210641270,
    color 0x8268735a14a7598341a89262794a395a0785946a1603121042530,
    share 0x267a097a3579b343544b65764532a32a86195b6ab811190062970 (packedPaletteRows 0 0x0),
    color 0x238a574645698469587942a31796215607892876a801123031540,
    share 0x658609332a785a345254a6b281b7647b56aba8477b12130041320 (packedPaletteRows 0 0x0),
    color 0x6384237298a3648597756a31a4367a1756892a485601120041230,
    color 0x2302556706a8497436896453185791a7986a89276541123031240,
    color 0x7426769905648a14950a89742a381158067589a28731123032640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1168 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 1168]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 1168] tree1168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x014672a896a2384748256719485398a75ba357965635120031240, (packedPaletteRows 27 0x6400690154401a0434901a4113108a86054109e061702446405b102d8416c10b6015a901d4416a10b4a05a482922168c014481210ad0616812)) [(0x0147a93b273758462835aa58b6178b67a566b9244612140051230, (packedPaletteRows 25 0x1900aa0835008e480522098a04c48262211108386054240e091501246104b00a54812a20950842480d22128c094483a10a5060a812))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0189748a562ba392398b6a8b143b98569b415a5312640014230, exclude, exclude, exclude, exclude, exclude, color 0x96043078b673581365527b6a4a8274472a49885112130a42360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137998a7224b3a93246b69b73a8ba417ba894785616210041230, (packedPaletteRows 19 0x64022810f22089041c481a120ac8056202b080d810aa4055102a8215280a92054842a30150904824)) [(0x062a59a1b923a87538b7687b53ab68139792a4565711260081230, (packedPaletteRows 25 0x19003a10350412804722098904c442e21050c0b82424109e0184c8036202308118106a404510228211280892044842230110908824))] [reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 8, color 0x084235a68131648b6784576445b6729721b97791231500253a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01469592b72452b93843b97683751ba85475956316210041230, exclude, color 0x01a674a2947390859478894683541a983727665312515031240, exclude, color 0x029ba897a43b2728433b97861347988a9b47956616210041230, exclude, exclude, exclude, exclude, color 0x689307853a89159713367498a4968372654561b211240064230, color 0x0ab59b43168756374143756827ba848693789581246200321a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x01374396548b2147289545b7897b586a271b87535616230013240, (packedPaletteRows 21 0x1900ac024d020680512403884342426091502498065320298806c08a6015290114112940a4845230290914842)) [(0x072634a28684915b94a635b74b51497a92617b695613250013240, (packedPaletteRows 23 0x6402f010f4808a203d08224813220690844502e21050c038484412220847012a8064320098816c02350452502921168c0)), (0x03a6b78a571782a42b49457b384915b9357b21585612380013240, (packedPaletteRows 17 0x19009c0225040e810d240691034841a410f12048885424118114c029520224225180e842))] [reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x03218a4458b94262385996b546549b3ba6879b535611620031240, (packedPaletteRows 22 0x3200f8027a010c82222815120a888544222180f042b8123c049d880ec20760413009d4806a2075043a501d240e908)) [(0x273a40a453b4926896b56b5931593ba9876b725a5611620031240, (packedPaletteRows 16 0xc8016081e900f4408a103d041e8111220190444480e085103036012288114114920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03799265842a572a8549731547a3a87973a9556411820031240, exclude, color 0x01b97249520b2485a64a938a5649a3919836556316128031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    shareMany (0x2138b565804a36b76254a8607434ba73786ba5819010212731540, (packedPaletteRows 17 0x58804a042482162815110a848540c2e024700c96402310258412c1036012290194412a10)) [(0x0a82394a9375482894b61469b537b86b579623985612510031240, (packedPaletteRows 15 0x5e012a88154201a083d022a804522079041c1222048301286403b101d4816a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8597635a01485676440396756857b389241989b120312243160, exclude, exclude, color 0x0147b65b285947437289874b798b8a539263156312510031240, exclude, color 0x0b47965a96b7439b7185349a73a53a5ba213b56212510031240, exclude, exclude, exclude, exclude, exclude, color 0x3b74570a587415764428069384b6b68768ab7a0210251132540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x973874216042687354b718a46b8a3656287ab5975601253031240, (packedPaletteRows 17 0x13c009d004e202704138089c025600ae810321048845c122a0843012b80653020d8048a40)) [(0x8759a321a0326894763513769a941656287b49785601254041230, (packedPaletteRows 21 0x11c008d0046202301178027a405d00924407108a8245c1086025500cb6405b102d8416c0856015290294416a08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, color 0x492173a11a36a538928a977854a980126948556037254042130, color 0x32b556987436959814b89726753a02764178bb6104231072450, exclude, exclude, color 0x02457a9bb9811874946973678b5483b99137a56321620032140, exclude, exclude, color 0x172a796b035b6a429739755ba319a9b78417b65302514041230, color 0x24b5a4a65683b73467a835812a740875675a239103121052640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareMany (0x56b408a789326a1129738a49b3635642947b4a817611250045230, (packedPaletteRows 15 0x64017020b8026a401d021a805121098a04c3026091304288183b200d8816c20)) [(0x07949a1b8623847842b557a684934652367a5b91b811250031240, (packedPaletteRows 12 0xc8036101a880f4205a083d00a6210d0c06821440919900ac02))] [exclude, color 0x065b375b3746922b5471784397454a62863b5a4211230061b70, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4788093a1936585976a25471546a3267a7628b6211340024350, color 0x57390a2561388967548a5763346564171a87907212430914250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01282a97bb5974aa43b8487157145b3687a3972a5635120031240, (packedPaletteRows 13 0x1900bc20550822481522089041448121217042681234032d9004c20)) [(0x0a2b276a49568a7439a8179858157433876798265641520031240, (packedPaletteRows 17 0x1900aa0855022a8053240b9105c820a24130c018484c12060256c80b62013082d8116c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x374a9941298a2a4858a45915836451677895606600123531240, color 0x599624467a85a368428a658a26933895b749301100121532460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareSome 0x0874ba39693251815ba828a39465b986aa6924656214210054130 (packedPaletteRows 14 0x1f40019003a402d021e480f22079083c822e281711028484c108a060b00c) [exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7698354a3b6709928455318716987aa86545620014212561430, reject 7, reject 7, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x06a2b998726b9757b9434735ab836541457854395312130041260 (packedPaletteRows 12 0xad0006401a900d4206a084500aa480f220a9045c420a1805042) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4758b967932a283b753a904634656057a2b6717014121654230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x238a68147409725a743990b86b38476758159b870610123531240 (packedPaletteRows 15 0x16082f0105802aa101d00a6421720848a05448261217048a818540916025700c) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x2a3875a95094416850968379342a36959876260140127532140, color 0x24a89550672973b9590674b893741465674b506310128541230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 7,
    reject 7,
    shareSome 0x8ab6074739856925363a6925864b5821573293ab5b14120034160 (packedPaletteRows 15 0x6402300918027a2055082a810540279205c8826240f0c048483c121e0843024) [reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x526a08367b4936883b9775813924937529b686542711250041630 (packedPaletteRows 0 0x0),
    color 0x9726795a1426508a83461489a6531485796835976502173031240,
    share 0x8a6307a5b265a48942855b6187345633267487ba7911240031250 (packedPaletteRows 0 0x0),
    color 0x327a98418246509a5436a84598394a71925675815607263031240,
    reject 7,
    reject 7,
    share 0x457680637b524a42b5239a657523178b86a9a76b6b11420031450 (packedPaletteRows 0 0x0),
    color 0x8364214156749795169723864487953a2363a9855601250032140,
    color 0xa249679284705943a7107984581645a0a297589a5631283031240,
    color 0x9756a9428a407837240485a164a63897051329676512163031240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1284 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 1284]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 1284] tree1284 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2568 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x73504a9b64386b22a74816479ab891aa8b267672b912310071340, (packedPaletteRows 9 0x19003a4015080e808b24059102c84121809048)) [(0x6b405437674358a5927610769849a1bab57862658a12312021340, (packedPaletteRows 12 0x3c405d402e9017420ba084d0202280110478243c10aa049300c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05164297479667b42932684586a545978378bb83123100517a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x945053b766817b536a472a76981a5691a5b739ab8b21230012360, (packedPaletteRows 11 0x6402710138204a8025201288094104a042500964205090)) [(0x035792b6724673897b4615468a268458a57435b7a812130051360, (packedPaletteRows 9 0x1900bc401d082644050c018481410a60611024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x09138b8773453548aa45b9174a798b957918256221530021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a07b7942376a5382569456ab98410a97665392561213b021340, (packedPaletteRows 13 0x99004c1045202288114046a014c8402280712008883c2426060300c)) [(0xb650398743956711a74827a53735a46829195a86a412130062970, (packedPaletteRows 14 0x32011880bc205e082f00978026a10350216440910428481c108a024900c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0239a8a9654764378a6739716857601a417959218324201a430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97068053915234835a27549b84356a64397b48968012710627150, (packedPaletteRows 11 0x56012f004f480aa025d0086280d1201821140c0a025500c)) [(0x03547913426a8377ab9584a236b89b87064a465b8912191064720, (packedPaletteRows 12 0xc2006042f00958022a201d020e808740259101450260613012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x072353a4178392948824974365569b378964ba4612180076120, exclude, color 0x97084a5948a3397672598a435723518686a945a112340026170, exclude, exclude, exclude, color 0x0386493545263a2578451656911730a464972a9712189028350, exclude, exclude, color 0x078837360495a5395604b2197827308464b2749512191827350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb4504289737ab176432a3684b6b74769b8a93867a812130062140, (packedPaletteRows 11 0x6402f004b24059102c8422180509038244c10860485012)) [(0xb6503897227981674534b675a83b54a52b775ab8a912130043160, (packedPaletteRows 11 0x6402f100d5006a40350212809309028210c090e024900c)), (0xb6508a9723756167432936785859a4a829b73b9aa5121300b2160, (packedPaletteRows 13 0x1900bc105e0413008d5009a40350212808910438240c090a024900c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3650a58792685258471647293439b987461b7948ab12130061520, (packedPaletteRows 9 0x19003c201e009a810d40278603c12260497012)) [(0x035b3864826a7267491ab7628947b7462ba87a34ab12130041390, (packedPaletteRows 7 0x6400e841340859202c88164213048)), (0x9a503973b56422634a14278654879b8729585b7967121300513a0, (packedPaletteRows 8 0xc8055102a8209408b8821c10ae048900c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6538b74387061b34609467b885490597946a2a7212131092380, exclude, exclude, exclude, exclude, color 0x08732934a893658415396a673574a529a59685612a210041230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa80157a42736969274745a86334752319a6963a1b501240631280, (packedPaletteRows 7 0x45202288114208a044d0092084f012)) [(0x01a849725869b62937936b5847b64372189b85315641250031240, (packedPaletteRows 12 0xbc010d200e8095240a9104c842221050c07824340926024700c))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05a89717468a2854767941794243a6986a19294321320013a70, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x873491a545a96076284346719925416085737a852001232561340,
    shareSome 0x072a9467984165256813b5687382758371b4b5929a21340013460 (packedPaletteRows 6 0x3200d880bc0155402e820f402) [exclude, reject 8, reject 8, exclude, reject 8, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x670026a84a81595138175a496435683294739a485421760937210,
    color 0x097a8537a63897456389857a321246a9264a84564a11250012930,
    color 0x095a6372447168a38a471587469865349576a5939321230012a80,
    share 0x49601775838576a53a89a745892549b32468a296b612310041370 (packedPaletteRows 2 0x32009802),
    color 0x065a3467514769839147578967a53428659983518a21230012470,
    color 0x096a474a297483137526851948a96725864356a75811230062310,
    color 0x085a47795673a37948124698a835945612a6a1439321230061780,
    color 0x02a79043a691593a6245738616548879a43263495811520437210,
    color 0x24568a908a746136474076a28a8597920a6671399531231012340,
    color 0x68706789a9a35245324a45169383916a458974872712310051a60,
    color 0x3179722a4428a678562414560976a5998a1a97585603153031240,
    color 0x9758634213846072964a57198a2491a875663a547401232051390,
    color 0x6770328a925a8915945986a4234564618a798347a412150067120,
    color 0x9a535846147656934a7426085174828597687639a102131072340,
    color 0x35594a44687057314207963286753a02869896252812131069470,
    color 0x645925a3786a4a93484217685854998271a137597a01230012340,
    color 0x54719581096a229745086791a6a35725069a64738431234063210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2568 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 2568]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 2568] tree2568 (by decide +kernel)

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
    color 0x450836a7829a80376329a37653645952a87625781801141754230,
    color 0x430670963789645375518a92484a3257361a96130a12280512740,
    color 0x27896517aa52984297697304536474068355394aa501121436270,
    color 0x58790761963a863a51748a6393645425387a84750a21210954260,
    color 0x623a98a57293672384145683a3564859267a94874001140751230,
    color 0x573078a96604a2816249853064a36459a0357a794821121953260,
    color 0x9a36905722860791239846a853736458357745398501241714260,
    color 0x6a812386579236a97a1879a463654548037259834301721095260,
    color 0x57905683a2748a18234a9326736456418a796735a812150076120,
    color 0xa84692954835a125975390a8635464608372a3947801121634250,
    color 0x70a980363917846a7387432a93654546187291a6a512420862130,
    color 0x545a763879362627a8186739536742a89359345aa901210051270,
    color 0x8150a422346a9927364a6978537455738a668a717601210531240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3080 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 3080]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 3080] tree3080 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3088 (α : Type) (reject color : Nat → α)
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
    reject 8,
    color 0x0374255a889748175628973791483a5309693a561664121032540,
    color 0x30862944169057a361517692573a8a748568927a9610423532410,
    color 0x14a8a9602a6533548a7901694153880569a6789a5623124041230,
    color 0x26435149893780aa6378897355793a67a64984560210212561430,
    color 0x4a975958180746a6135408a49148723507627a939a32121032540,
    color 0xa950425a3427086239817a69446533659a7876a56910321175240,
    color 0x78906524957604a463a483548271962897a95a873a10251172640,
    color 0x9a4782864876532a64659a8437951156078293a75701123039240,
    color 0xa538595072814398a797a6476492564701a2a3914210623136850,
    color 0x1647468704a95a7254086a95193a8985037356278923121036240,
    color 0x79068794836a5a32946584714875909578635a795621132021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3088 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 3088]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 3088] tree3088 (by decide +kernel)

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
    color 0xa86972538295a2783a4367891649a315a71684650510240164230,
    color 0x692a7541456084a379278a49583a4672765387965601513032140,
    color 0x565874a0268493724146307894753a37986298759810321165240,
    color 0x28a7a813265096437983175134967917825479865605264041230,
    reject 7,
    reject 7,
    color 0x59626632785a2739379864184357949815a78a150510420134260,
    color 0xa8351938a0649537074839a2836a4607189746125612525042130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 0 3 [84, 644, 770, 3328]) :=
  from_hybrid_multiple_tree 0 3 [84, 644, 770, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [84, 644, 770] [1168, 1284, 2568, 3080, 3088, 3328])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 1168])).mp certify1168 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 1284])).mp certify1284 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 2568])).mp certify2568 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 3080])).mp certify3080 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 3088])).mp certify3088 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [84, 644, 770, 3328])).mp certify3328 ht

/-! Split the outside-star certificate at the next block. -/
