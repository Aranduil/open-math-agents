import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1044_1090 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 33,
    reject 33,
    shareMany (0x1b5a82374642339084791a08a38a3517095ab9765624152012430, (packedPaletteRows 22 0x2f80175006a4045021a5013202686034241a108f04448122b08298116b00b54042882d281690894602221250916824)) [(0x4659220a5394ab8971386407657a985873509a865613241012340, (packedPaletteRows 27 0x5e101301034206a041ca026405714028841440ae1811084b8245c112da016c80b6105b022d6004a8035105a482d211690484605a2129090e824)), (0x4a83b2045b32919688a51b075991ba5659a037a85623142012340, (packedPaletteRows 22 0x1310098204c044d020e601122079015c302e120d084881834091d900ec2076043aa01d440e8c074423a121d088e824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a09348228ba76396278a3754873baa78b4651b012605465230, exclude, color 0x37624285a7981a75985362a89a4250368747965013461014320, color 0x026537a94971a15849890573a5677846058a365124362023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3264092ab8a366405b9a51942875b385647ab9850811032512630, (packedPaletteRows 22 0x1f01114807a0444a012440920298a03c42262091084b81854049da00ec8075803aa01d404e910248152301d1208848)) [(0x0a4723864678b8954298a4a056b31969720156b85612315013240, (packedPaletteRows 20 0xbc0455202a810730079103c808a24071026842441222088903076402302096016a8084845a409d180e890))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x298108ab73254635a9a7386b964856476a87206511092712530, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x3190870397659283423a648ba86465478462bab21a012716930, color 0x5430487a3285092986a82739a1466547167b479315012614530, exclude, exclude, exclude, color 0x23a0549a97564801a6936a48345656476947570112032125930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37952046a98201968b785498453747586b48156122631014230, exclude, color 0x089a373965840173642657a45a865647671a4ab112032425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3123087794567a8b98405698b258a9305253675611246012340, (packedPaletteRows 21 0x98087a4055082a811722038a01c481e1093048b8125b022d6004a80b5015a502d2096902946052211d090e844)) [(0x219ba38244b538059965a076a5b96640a7b73965561a321013420, (packedPaletteRows 21 0x58802c043e0092901730079011c4212181104888224c0921a00ec80760442c01d501090884824240ad1808844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x037865340984ab23957a675a844a967262374b4211051216350, exclude, color 0x503410939b17a67837867538a54367851b456b9122402624130, color 0x467250a983571a69796408a921789605a81275631324a012340, exclude, color 0x71a3493b4b28205758a79a3b28814369987a365024715013420, exclude, exclude, exclude, exclude, color 0x364740a8a598377ba5076a9725b5930682b6556211241012340, exclude, exclude, exclude, exclude, color 0x40279a723585363796b49ab6746308749a32706511201412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b3723469278ba764921505836617b89a5b1a6275605143013240, (packedPaletteRows 16 0xbe0046802304118024a103c88022207102286014212a0908d0096105aa0294048908)) [(0x2496b7482a8391b28ab1603567b1a399ab237a985606148013240, (packedPaletteRows 24 0x2e0016009ea0094804a1025021e600720278a004441e210f104a860542426048ac8056102b0215500aa2055012248152208908))] [color 0x1a473603537bba9475180769b24729a38a92556256146012340, color 0x27a190949438687374a6b8a62a387985a946956102132021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247ab934578496a8570528491a8776a31b8a756303162012340, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x082739b64839205475368795b9479768a785265116542023140, exclude, exclude, exclude, color 0x7019354735a86b2a49680439a8b25678248a786103253b27190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a348756329876a4124983a057b7287430a941b85615125013420, (packedPaletteRows 15 0x15202a810f140788134301a0887012964013082d5016a2054905a40a51212884)) [(0x3a98247359a840a518b69608b525bb4028a75b295614139012430, (packedPaletteRows 21 0x78803c105e010a8103220790124481a22130c068485c111a024ed00b6103ac0295016a0274903a441d2094890)), (0x0b295387b87a469b138742a059a9249520b741a85615138012430, (packedPaletteRows 15 0x5f000ea01740899404c809a2807108686024110a0246c20b5802a881d120e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x46859301bba8045b29352189a8ba5674a61949a132062421530, exclude, exclude, exclude, color 0x2906434bb71a56486b9a758923879874a83944a012302723650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07473b428a98b1a39668a7b3278b0947a9b4256216136012430, exclude, color 0x283a06a8a357654962854679674092787413a57112305413260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4938a1087379794527643a2965b51685a69681570612032521430, (packedPaletteRows 24 0x4e005e02130053408894044881a4043110b88454241e090f044a8185404ada016c20360402c0294414a0204a05a482d2216902)) [(0x734924861ba60ab9259731058683792a068698a75615235021430, (packedPaletteRows 20 0x7c803e100e901140849805ca012280912048822440ae1211048a8120c04a1a008c20b6045a88094050940)), (0x7b40a13788a4a80b928752945a3b1a55674451986012032521730, (packedPaletteRows 15 0x3e00aea0134203a044c8806221504498121b40198408c08651032808d2416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05b13680765743248196547748934289894a2b5211306236170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24a1b6493357705b9372a076a5182870a35b9a155616246021340, (packedPaletteRows 19 0x46010b00474804a10250226441710288423c1222089303088125c048d8416b0085104280912408908)) [(0x384b5406a753a9b62b78307698152178a05627155613246021340, (packedPaletteRows 16 0xac201e01229013408b94014882e404912048843c302a0908c20460452c0094052940))] [color 0x028b78b6178a52b63a25347946a8560a7845679123103431520, color 0x498158593a7273869384067a2475759ab321556016246021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x168970256409bb7a3256192ba6a5b9843854706341021415320, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x318954534968a03b23a90762948b0a98ab21556616241021340, exclude, color 0x695734158b62065324b75486975739861b286a9013241021340, exclude, color 0x968340358973a7a21607545a89a2957327a4656115426024310, exclude, exclude, exclude, color 0x413505a492a97329780769784589360578b1556616241021340, exclude, exclude, exclude, color 0x3aa205976b59a749830762b5676983058791556416241021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb87a503a83b4562a4b1425a668594104678963787412302623150, (packedPaletteRows 13 0x17900bc085e022f00938020a80452026404901276103b02154406908)) [(0xa188530496b756925b1278a4b37a406597879ab64b12302623510, (packedPaletteRows 15 0x57002b04158049a100d020e601128089011c40ae09130300680430211404e910)), (0x789a503a8374562a4914259768574104678b63989412302623150, (packedPaletteRows 17 0xfa007c010540229015280a9015c40920256d00b6104b022d600aa20b4905a440d2116904))] [color 0x0b73449214b769826565074a967b23860787356125195031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x21034371a955649a8575942685a4687197a868a012302623150, color 0x2610a027783b98376b98a24456364b7949857a7153012462310, color 0x3744709385656a26178b4ba154058a796b84a96112302a23710, exclude, color 0x49786357569652141894732816206758a95867a014324023510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8934781456756389643370856a3b8b2a9072765614125021430, (packedPaletteRows 16 0xbc0255202a841330019404c8092208f0c0b8423c122e0891024b6404b082d5016a20)) [(0x283140935b686759a8b67b98723654b7061894569512402724130, (packedPaletteRows 17 0x158200a805508228103220a8905c4416120b0843824540c2a049701236401b08298108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0455708712639546389424687896967a15a318a127302132540, exclude, exclude, color 0x364a57818397a921652a94779a6540a79887656012532024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487352a97b4a91731a384025676928ab569a32685605147012340, (packedPaletteRows 14 0x2380098088a4035020e600322098605c112e0495012b6404b022d500aa20)) [(0x12a7b35963944068a5467b7029893b50571925a85641632012430, (packedPaletteRows 20 0x1d000e040701055008a043ca02a440f202389044422e1215030a8125c04a99010c20a6045aa0214416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2389a9ba34240671ba8316589b256589b54a956041231012430, exclude, color 0x4a512983827749183420a57894717985ba5285603319a012340, exclude, exclude, exclude, exclude, exclude, color 0x6789354239a70648799a07541675058654683a5122413013270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x209b563a14763b785a634965b245678034ba31b48712102421360, (packedPaletteRows 10 0x3801311098484c0c16049301296404b0815500aa02)) [(0x260a3579163b38b9849639b67245607854bb91487512102421360, (packedPaletteRows 15 0x568022840b300a94044882a404b14058902c4402208b10238225320298406a02))] [exclude, color 0xa1608352378b90478b384564566b217a5467b97212013463280, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39155a0a458086b6a37896415582b9a14b39a70211024624350, exclude, color 0x30a807347972b795145298b4656589438b56416213102458370, color 0x2a17b59733b7694b65a6942465653b978396570012102521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a374b668340375a26587a12475695a783b9a355601421014320, (packedPaletteRows 17 0x178022a045c808a2113104488134241a108104478184c091e0244c20a60442a01d440ea02)) [(0x2936a7454b82b4873568a167815b908956ba7b255601237012430, (packedPaletteRows 18 0x2780058087a804d2026840d300494034808e240908408220c0c2a0246c8036044aa0254412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1930528a763942a764b517259b547b634b75a60361021415320, exclude, color 0x752a23865970843987425346579168a3a6398831017620a2150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7a53841439726a8a6930752a15848a5076927a5614213023410, (packedPaletteRows 15 0x5f002ea017480ba105d0222441311038813c1222060902468093b022d500aa02)) [(0x0b793846146842a7687350b92a13878b364a94765615215023410, (packedPaletteRows 13 0x17c000c2006012e841740899804ca02a405111088811c049d8106a02))] [exclude, exclude, exclude, color 0x378409791b74648ba824969b581087932596b56211532032140, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4627583a3718994a2a75689a461096a83796856011342023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a49836772368a278a403a964a791b52879691875602143013240, (packedPaletteRows 15 0xe082f0085220b8821c40ae1091048b8225c09119016c20b60412a02d4416a02)) [(0x1b4974a5237aa678319028953a6b16578ba896275605132012430, (packedPaletteRows 16 0xbe000e008a901742049804480922407108488224409a0488c8046105aa0214416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x20866933b56754a8a74863465780b5414b8a59a112302723160, exclude, color 0x6803926a798433165852a6945689357a2a97875105012a12360, exclude, exclude, color 0x1b038a9353bb79647a541526a94596a39473660261021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372984354893ba0617a8905276a987160a5832685615142012340, (packedPaletteRows 10 0xf0809480b8a05c302e0917044468013202d8416c08)) [(0x78b930474293b8a613a8505276a46b16a853b2685615142012340, (packedPaletteRows 14 0x1f800f8407c103e021f00875008a40450226601322038815c30099006c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7b801a93550742a785654733b26aa2863b43884161025326170, exclude, exclude, color 0x3aa26574196504849809a279721682057a79565183613032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x497b3068893618a4ab90527623ab76a7b0572a485615139012430, (packedPaletteRows 10 0x1380098048a4015021e404712088420c121a0895030)) [(0x79bb287945a201a915662087a9647305768847b15633451014320, (packedPaletteRows 15 0x56020aa003420494044808a280512028841c411a120708468094340299016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x019283b267a98a5b8109628a6b673a08948ab56433421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a4687593798062367475b415921712653846539ba11024325670 (packedPaletteRows 13 0x11500aa4055082a8111300888844422220530c038484c112d8412c08) [exclude, exclude, color 0x72419378b54523b69a764b594763b597a973b06016102521340, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2618a5389a05649376b409b879b2a17069aba2865643215012340 (packedPaletteRows 16 0x2c405e00aaa00d40839404c882e405511078841c211e090903018124320058402c08) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3ba599835708aa840637921765820497496a865172513023410, color 0x70b09266a4b56392438718567128647b34756ab112503438210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04236439b89a39a695a478a536a2817054872b895615216012430 (packedPaletteRows 14 0x2f10018400c08354012900528079013440ae1817090b8421c1206048f012) [exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0xa54264973828b0676a90758b310854a949a8b65325637012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2719839747830a2665a90651b1a49a502b93825a5641346013240 (packedPaletteRows 11 0x5e021e811130088a0444822221110888824c242a1093012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x681420336195495a7a852a867205678357a94b0243104716320, color 0x0a7393972280414554ab79a167b1256a765b36542a913013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6953705a3725648b3294816aa2b380985371a9b5b417201821760 (packedPaletteRows 11 0x36801f200d8206c044d0216440911038485412120609012) [exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x42a3634524786b7a1875495486705683a7b166b013201821340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x752048a425690731862156b78b67492b684b87540631031415230 (packedPaletteRows 11 0x56201f00954805a0454a00a4053104a8605424261093024) [reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x38a580516978947372a9626348436a50795646455a12102421730,
    color 0x798a4783943738a61346921057a25675a98659285601641012340,
    color 0xa40580294a3673a8965836275164538576a273685911042712340,
    color 0x9183526924a73705495a8a837a836164987a82756504215012430,
    color 0x4972945a23a6580465330694a71260685976597a8a13213012540,
    color 0x9a388526236a494152a12789a7896640587794365601351013420,
    color 0x849840133509876724576a49259645276383a691a315021721840,
    color 0x7a025849859402a1362186a7869a75796a4257496031031415230,
    color 0x4902a693658047768935a82137156a49815284766515732012430,
    color 0x65038728697a6331a89a925782941905786172a6564514a012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1090 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1090]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1090] treecertify1044_1090 (by decide +kernel)

private def treecertify1044_1096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 37,
    reject 57,
    shareMany (0x4b77a2934a3261b04619b7059a35b80ab949416a5626132012430, (packedPaletteRows 20 0x8c0255202e804f280790144412210910446818340921a00ec80861042c0215010a2084a042482121108c0)) [(0x8a547307829b56a97128360567b429ba805769455611426014320, (packedPaletteRows 22 0xf20118408c041d400a9015420aa0124a0064407140b8841c410e2043024364013080d441690434601a210d0896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09441237ba92575838a7480395b87a940559a651231a2012430, exclude, exclude, color 0x59b012089327364879a6164b4a68749b468378a121052452310, color 0x289107563b3670347825a76689b348919b78306411025415320, exclude, exclude, exclude, color 0x46837328b9741058921676525b7a95688596756019421014320, color 0x07823654a94191a54b7578a3a88706424a83765122369023410, exclude, exclude, exclude, exclude, color 0x52b0a47436670a837129685a28187536467b506311024514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x045b883a47923a2b49127270586a2198031ba5895649315013420, (packedPaletteRows 15 0x5e8022a00f4804a013ca026440d10878603c212a0896c0295405a500d2116890)) [(0x01847b34239758274928a6502b2a97580a13b8975645913013420, (packedPaletteRows 19 0x5e402ea003420aa014c8812405714068885c422e2087090a821340c1a0256c8095405a808d22168c0)), (0x019322489ba58a70464a5756288374a98986435a5612315013420, (packedPaletteRows 24 0xbc4006042e9003402394034880a24170c078485c2126084f03078095b40299016c02b5805a80ad2816910b4845a409d180e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 58, exclude, exclude, exclude, exclude, exclude, color 0x078b1349896446aba276370a92a79b7029a7b65143126021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x218a4549a8670574b2b0728a380b788574ab656312315013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    reject 57,
    shareMany (0x3a2190568943b6a82b974b83a671247688a46b155605123013420, (packedPaletteRows 18 0x1f0107802aa10450086440111098604c24261084c80b6103b00956008a8075104a8095240e890)) [(0x4729a8534289517b6948203ba7b16a97537b1a955605123013420, (packedPaletteRows 19 0x26202f01098028a8035081a44111400888444222209110268183409219016c02a5103a80ad2206890))] [exclude, color 0x0721936897b42a8638a48a032b89ab694a7b956143162021430, color 0x1796704394a2a733815bb587a4895723b859156205241012340, exclude, reject 57, exclude, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 57, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 57, exclude, exclude, exclude, exclude, reject 57, reject 57, color 0x39840237a1254a7b9784758b32618b45745ba5a105123091420, exclude, color 0xab69619734946423b5078517533b7a2475ab65b101236027410, color 0x025a93634790a317588762a7baa78618a627556446132012430, reject 57, reject 57, reject 57, reject 57, exclude, exclude, exclude, reject 57, exclude, exclude, exclude, reject 57],
    shareMany (0x43982031a9a4a547685b71056a27bb9047a416295616235021430, (packedPaletteRows 16 0x3a401d081e8051300894034881e40530c0a82234091e0250c20b60112880d2406908)) [(0x439820b81954a54b73b65106892a3ba94681b9255616235021430, (packedPaletteRows 23 0x27001f04098023a403d0826500f22008a03c480220950c0a8213c0c1e048ed0076013ac009440ea0274a03a441d210e902)), (0x01a927436a484785395ba85b76231b0a468b45295616235021430, (packedPaletteRows 18 0x308018107a800d009e601328078903c421e208f102a8485c11220612c2086011288252416910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x49a82539a8470a5385b7b962316b8917ba62856016235021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a93a103985665899371a075274726308b8245365611425024310, (packedPaletteRows 22 0x2f0051480aa0144a02e405710278423c112e085303098125c04ada016c2086015ac02d4410a02b4a05a482d2116904)) [(0x8647a10a3a7b92834b325076b7435680a23189755615241021340, (packedPaletteRows 15 0x47002708118208c0435201a804f220b8844c30260892c2095105280ad2412902))] [exclude, exclude, exclude, reject 57, reject 57, exclude, exclude, exclude, reject 57, reject 57, reject 57, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 57, exclude, color 0x4a38504336962982a8b50769b89b03b81a63556115246021340, exclude, color 0x496137588343869592716a5920375862894757a011426024310, reject 57, reject 57, exclude, exclude, exclude, color 0x478205a363a8525473076b746397088b1362556116245021340, reject 57, reject 57, reject 57, reject 57, exclude, exclude, exclude, reject 57, reject 57, exclude, exclude, reject 57],
    reject 57,
    shareMany (0x047a39a51489758a89273380752a7b2450a654ba5613128021430, (packedPaletteRows 20 0xbc024d4012840d40219403480a6281311098844c410e121708478223410ae048d012b6404b080d5016a20)) [(0x063479b53419a837297b6150838a772a568b26975615921021430, (packedPaletteRows 13 0x18400c02352012600728049102480a221150c0a8215c04919016a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x456780527a6a37b572698143a4b065288134b01128301436270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a29b94a8b504579b37a172968237481452176a5601536012430, (packedPaletteRows 18 0xf10038106a80352012805730029405c502e2211108b88154302a1093024864042a02d4402a02)) [(0x489782a9324a6759951430365ab18a6481a524895603215012430, (packedPaletteRows 16 0xbc0445201e600728079103c808a211504468214c092d9016c20b60142a02d4416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 58, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb74235954b68547a38037a6216786b68472b5a6103215012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x028ba376a4b192087548a6b572487b65313578ba5616142021340 (packedPaletteRows 21 0x138400c0806010ea0154802a011cc02e44071409860542126089304268183404a59012c2036014aa0154406a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, color 0x2197b84843aa86b9362559b43a950867b839256012416024310, reject 57, exclude, color 0x0375a48b483987a729a32ab5848907353a52756115142021340, exclude, color 0x4b870493770a4892b1613545a276832b968379a161024326810, exclude, exclude, reject 57, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26394b9a8a23054741a52796ab7173489394156a5601526013420 (packedPaletteRows 18 0x2310058086a8035202e6011280b8a05c482e2097102884804111e060701286104300a14410a02) [exclude, exclude, color 0x56391973474654a863a798ba024687267a594b9102135021630, exclude, exclude, reject 57, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, color 0x948b394a235b08974a920762165704ab6b74a6a155123013420, color 0x24a7704867368a4923a98356908a74548a92703111502625410, exclude, exclude, reject 57, reject 57, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    reject 57,
    shareMany (0x98b502342547b47637a68609a51367a590b46a97a615132012430, (packedPaletteRows 12 0x8e004e082701054808a015c502e1805090b82113402d900ec20)) [(0x7689347b2354190781b6a0a963b52405867a16475623251012430, (packedPaletteRows 11 0x3e022a8047300994044882224150428818240911a016c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x084937279b6b658458170292a682450b54b7865311639012430, exclude, color 0x934053b877261287638479aba80794a16a482a6114632029130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6ab80a2b97647843b49293a8536148b9a423a7b13011062512460, (packedPaletteRows 11 0x2e022690013008940448082280b10828483c112e060ec80)) [(0x06b575a32439a8953748927513b4708369a24813b614102812a50, (packedPaletteRows 15 0x7000b100d5006a4035009e600f14078843c40aa181504488182b402d9004c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 58, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b57609b370784932611a56856a29753ba28536b4b11028325710 (packedPaletteRows 12 0x6a805d202a804f220790134410e121504298182340118408c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x823793760541b5a6ba159a9872b6839568a3756011025b27310, exclude, reject 58, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x092b36a37519a465b172809a87b7a5b0941a69755645132012430 (packedPaletteRows 14 0xea009402a9405c808e2405110388414241a060d024280913202d8404c02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 58, reject 58, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 57,
    reject 57,
    reject 57,
    reject 57,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9aa67801825937a6492755423825603975a753466018104341720,
    color 0x372a92865329740686a45187a9a9347814197a526501635012430,
    color 0x79a08327324945069a8466895355647812418a970713012512430,
    color 0x7589a3472a93640531a48975982175489428567a5603216012430,
    reject 57,
    reject 57,
    color 0xa07648793527543251a6937894185063453286140a18102426570,
    color 0xa26849397514762a97573a86812456a0897318a55605123013420,
    color 0x280267364581a913a94975a6793a097455a718626545132012430,
    reject 57]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1096] treecertify1044_1096 (by decide +kernel)

private def treecertify1044_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 37,
    reject 61,
    reject 65,
    shareMany (0x4a7153928234b807ab960765821b790571868b495615426014320, (packedPaletteRows 22 0x2f08098083a8055021a804730019101c500e240710438814c212e088d04296805b080d5014a20a4904a420d1094824)) [(0x512ab80439846a5237694b58b4829396b85768ab0613021514320, (packedPaletteRows 20 0x5c040d082e8113280a9103c809e205309068243c109d8400b0075405a8801280e90874823a211d090e844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38051096648ba79873445767a626859ba6b355b213021421370, exclude, exclude, color 0x638a084519a74209783298a53a765647725a8b7111032625430, color 0x7b50a2097a18894ba9364564a79387144831b641230521523a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79aa28474632038439a50769860369873685a65115245021340, color 0x786a831912545694237656b9273057865b689b9013421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7a081387a752403269924b8853a6564749b15876011032425130, (packedPaletteRows 17 0x17a00bc805e102f010f4207a0454a026121508428212b02198050a8095013224110912842)) [(0x9a3057891378240479a624a88a53656471624589b011032625130, (packedPaletteRows 26 0x2710138409c04250822811540279803c441e210f10268482c211a0610d00b6045b00ad600aa80b5015a502d2216908b4813a24110916842)), (0x71a45307a6b9048843993256a69535647b25746a2912012615730, (packedPaletteRows 20 0x7c401d402284034081a0144882e4057102a8245c10a2061301286044300816010a80850142500d1208848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x2755990466346748a284ab918635ba3a12847a7012317013260, exclude, exclude, exclude, exclude, color 0x340564232b719a6845ba713976b546a27b94675013502162430, exclude, exclude, color 0x930a648943b872455a7267856ab084257439801126103253460, color 0x43a108499b52698385a62b38565647265a189a9011032625130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x238b580494726a37936076941a8a9537813a82955615246012340, (packedPaletteRows 23 0x5e800b010f420b9805ca01e440320288885421060855024b6805b022d804ea8004a05a4201209690294425a122d0896842)) [(0x5b07207a4a8b396896b457246856b958a1a782b69614201512340, (packedPaletteRows 25 0x78405c0145082e8103402a9403c880e2801104a84834210e088304236801b008d6004a8035013a501d210690434811a21250912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4832568473b80aa63b7067a20a5738921a36556115246012340, exclude, exclude, color 0x081267943a99364b78701a9238b8a7094a879651246a1021430, exclude, color 0x249536507583048b47b82465673489983b2750a111062792310, exclude, color 0x564070382a349554a7498a428325a63695a8171121061263540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3aa402589178b7359a725974793a5882179a506413201512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7166a3907b3456458922b451927a4045976a43b98012301513620, (packedPaletteRows 21 0xf8807c103e04268115402694034808e211708458245404a5a010c20858042a029441091084844241211210884)) [(0x20aa8973484b56751981ba54368b4430a72b46276912601713250, (packedPaletteRows 21 0x1c002d004d402e8055220a9012c5026221310898824c40a2121108458242b0829810aa2054903a42012086884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x5309213804a6629187a7934765248475874a264012653a53190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0753768963b804b8215a9b9a7598a572a95b75a121361023860, exclude, exclude, exclude, exclude, color 0x409808a5b569b517324761673463987473a5887212105413920, exclude, exclude, color 0x582903a8845656749267537594402678a63747a112301413850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71923865954b67b54820248998b354b913186a47ab02317013620, (packedPaletteRows 21 0xfc007c403e0806810b28088a0044422208b09058424c122e060cd00a6105302258046a8055103248292054890)) [(0x37426596ab736798a4202845a19454ba11a5b3478502317013620, (packedPaletteRows 21 0x178803c043d0806804b30099100444162097090a8243410a6061302486100b0225600ca8065103280a52212902))] [exclude, exclude, color 0x374ab0b8ba125682549268b4568a5317863b556103142021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a9b643a5a38047b5631b922378579ba824ba65124671021430, exclude, color 0x671a95939a7244386708ab245656893b2487987103412025310, exclude, color 0x59781359b456892602b6538645769b2a8374946101372023150, exclude, color 0x759083a7385b0243614ab78a57646547284a506116032425130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x056938a67107813957694427563756816547a9a243021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x735820897a3b561a7522438b9b440a578b6815476b12103413a20, (packedPaletteRows 16 0x7c4005400e8055280b88124212e084902496805308198052a8095103280911212884)) [(0x08a49243837656a24796375197a150876786154ab612903513420, (packedPaletteRows 22 0x380114208a0414c0125015220288814422a0496d00b6105b00ad6012a8025104a80ad241691044825a40ad1216884)), (0x23098874aa67567b619b5342482640b7a13765480a12103513620, (packedPaletteRows 19 0x168026501320288a044482e2211104a8482c111e0617012b6104b00a15010a2094903a44151212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b95830a446a26234781495a8571b05766b5a7839a13203125640, (packedPaletteRows 18 0x1f020d802ba805d0822810d402291054122a088303018090340258412c0896015a80992816902)) [(0x69b108374374902a36bb25487419b5674a5481290816032521630, (packedPaletteRows 21 0xf8086c0145400a8415402a9014450222111104a8815c24160895042581254049da014c20b6015288292406908)), (0x032b4134768860286a5a587979ba556744b819269a1a032521430, (packedPaletteRows 22 0x3400f8081a801d080e811730069405c8806220310888244411120845030a8093b0825810ec0275801a480d2116902))] [exclude, exclude, color 0x8ba3750845a5b23764165641a80748768913490212302431750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5069808746625952314578793b79862473698ba131201423650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b16a895029104a76327a942867587a6495a73860643021415320 (packedPaletteRows 24 0xbe001e012ea017420ba044d00a2600d2808890444416108304296800b08098102c02b5805a88154052940b4904a42252096902) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x7248606ba743a92a3407539b265a940b89a7665115321031420, color 0x370676484594182a475a6a865356711a5398229012302135740, color 0x86931029a70379678346145657834a2536487ba121052452310, exclude, exclude, color 0x1a73526749998264857249a753974a7a5836960063021415320, color 0x083b452aa861b2a69370536a899865044b9a659124132018430, color 0x074b295a54980387ab4356478a1b4941238b9b712135203a150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01392368ab724767ba48a019b89a679b4a84769b5618231021430, (packedPaletteRows 17 0x18400c022500a6601328049011c480e21050482821340c1a049101236101b02155004a20)) [(0x08a7434bb8a25663b571705aa235b9ba604468ab5617231021430, (packedPaletteRows 17 0x138048a80450822810d22079014c41061213084982214109a061302496104b02115012a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x215b3a464a4a73725891a987b3a0975b749b656019321031420, exclude, color 0x2a5b4ba497783219307ab9872b1a8b95739a556011423034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2874a35b79306751b6865489b39651582a8259479401327023160, (packedPaletteRows 14 0xb0111408aa0124a012440710268485c122a085501276104aa0054410a02)) [(0x7349586a437067692b51b49aa179526875296347ba01523023610, (packedPaletteRows 17 0x11500aa0444c012501112018884442222049084a8240c0c118408c0886012aa0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x653814928547596a178949a217a763398275a40021034732510, color 0x326b097873a434958b782939534b5b872789b60111052452130, exclude, exclude, exclude, exclude, exclude, color 0x34b197256a89424808a494a637a81627936a165102369013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015b8730976a9454832269b746563b47932796b48b12012456310, (packedPaletteRows 15 0x61006840f300591054502a091504438212c0c160494c2056013aa0294410a02)) [(0x390a6785b5154b296b3672854568b0374127348b0812102461350, (packedPaletteRows 17 0x7c00ad001e1026a0134089a013cc02a5015220a9013c4822048d012a6105300a5440ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x289aba4148503731927a545635798aba3587298012412054310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97ab535983406718276465ab9455207842763a486411326023710, (packedPaletteRows 17 0x138800c204e08270093802b98044a006441720238842c212a0910c20b6042aa021440aa02)) [(0x86a3994aa7b0674b76856a1326520598172b1348b511327023960, (packedPaletteRows 21 0x11c008d0046201304118089a801ca012440114098904c4096121508448181409160254c08a60122a0254412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3458a06496b589b751078672a342b870aa7b35646411326023510, (packedPaletteRows 18 0xf10094209940448822405510298484c211e090b044a8215c0c0a049501226044b00a9500ea02)) [(0x783493b8a460a7ba5609b71275698674225674935611523023410, (packedPaletteRows 14 0x2284114082a0154a0124401140a8484c2102088d03098121302255016a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x07a3895269b34717a69ab293240b7a826974b56411386032410, exclude, exclude, exclude, color 0x036737b81482a432b18a8b9789630b958b72656416792023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217536977b9ab4263894514a52795b64731a85970603021415320, (packedPaletteRows 16 0x2c4046041aa017420b91034441a210d10288485411220613024861043022d5010a02)) [(0x46253b9725983a162194b77b5a4a7549b91b83750603021415320, (packedPaletteRows 14 0x1304098026a8035021a8057300a842441222088702486101302294410a02))] [exclude, exclude, exclude, color 0x3565b67279984732198a6428577836a9a896706103021415320, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32800374b5a921645a69bb958464519a5a9b886116032425130, exclude, color 0x0496a0335b28948a2b63465768b90a2b1a86997112342b63140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x532467452478091376878065a683b0ba864962abba15132012430, (packedPaletteRows 9 0xb8085c02550226804509088213c04a58412c08)) [(0x4b7015373a52908326a726949ba87569ba1a846b6011032425130, (packedPaletteRows 16 0x4c4026102304098084c025d402e841340889103c240a084f03088123c0495a00ec20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x90270468b5816843632575b69184a97537548a7213103512460, color 0x93839a75264b27615a74974a5815897a45a9860011032425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6358702aa270485899768443657184963297613aba11052432150, (packedPaletteRows 9 0xd88089013c481e209508428095b402d8112c02)) [(0x23561029a980b758686b29437567486abb86349a9a11052432150, (packedPaletteRows 12 0x7c0216008e8417402a9405c80862083102784224121e048ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x324637a6a094955108792a7607a542897a45365181623023410, exclude, color 0x765102882795637423a6589aa9348664597380a411042352710, exclude, color 0x2994aa86570867708594375605691336459826b112a32034170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6b99328a80562ba61a09b8436571405897843b125a12342043160 (packedPaletteRows 12 0x6c083e00ae810f40279013c40aa120f01276803b08258112c02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x24a099637378960186ba47287ba39489623b756181246042310, exclude, exclude, color 0x35a09464847a98613575892670569426b4a189b123201812430, color 0x2b6a95043b94a6904a24375637068175ab216a6112572075140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x275b6bab40878136410a293791643095b94852b75691632032410, (packedPaletteRows 15 0x17002b100f420a940448822240d102a842241126085103088122b08158108c02)) [(0x23ab927b840615b7a870a9697b5034986a48957b5611532032410, (packedPaletteRows 15 0x16200b02058029a801d080e8107402a9014c5022220f084a8210c0c258108c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7a30086443595b593728697b6b95814763829a74b212012814350 (packedPaletteRows 12 0x7c042d082a81073003901045022120d04898222c0c060485012) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x0895043794627b6a3a4595639a1b36756385ba2712012513790, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x58b309b7965128647137a1b245630a7492b9a476a713502425310 (packedPaletteRows 9 0xb8020a8035080a80532806910344826120d024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9327705984bb84a4203a78127654b890765483795612613013420 (packedPaletteRows 8 0x9c204e022a440d202b8a05c121a0855024) [reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2390787b1a948295847782b4b43579a3954b106513021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x397a80549a072813461579b57a949368717b59480623021415320 (packedPaletteRows 11 0x5e020f005130068884442161097048a8220c109a060d012) [exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x055270866a1a8426795392748341994a863643754712107391620,
    color 0x163a8254a566072148a0498693865048558a93424972312013760,
    color 0x520a2613695780478658472a645358469a37894690130124a2310,
    color 0x937a3048a4509758192a871786546978a81745a36522513013420,
    color 0x6854720125943957397a368a4610658a4392a854a017102342570,
    color 0x2a96539249878154a378a2a286174058618374a66506153013420,
    color 0x452a58a04706a9183964578291a347682638794a0713015625310,
    color 0x479a51a4808961a4710a793598673094889364725621632032410,
    color 0x340368895a8967a4590a32157267a4608418a7565622513013420,
    color 0x74836aa8915091a6260578478960a7583391847a5623421014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1216 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1216] treecertify1044_1216 (by decide +kernel)

private def treecertify1044_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a0340852b57638a115786b76389634561a794659a12402142530, (packedPaletteRows 19 0x16201f0115420aa041ca02e220110428485c0c2d9006c4096045aa011441290884821a302d1092848)) [(0x4132a89038749084575a93a768b29a76752a45760612031512430, (packedPaletteRows 28 0x4e005e02068803420ba0444c022210d104986054242e0913044982134092d9016c40b6101b022d6010a80b5105a502d2412904b46042212d0896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4983203775b20ba6a6345763b89a13ab475a765114256021430, exclude, exclude, exclude, exclude, exclude, color 0x461a9709846309815a87a292a846829a7651a06132043532140, color 0x41750287823986a396467582a697956a4787a06315021415320, color 0x48ab70398175938a329a40657a6412179308765215245021340, color 0x628a803715843b2ab3657b834756079615a7895121402647130, exclude, exclude, exclude, exclude, exclude, color 0x04528a9847950b25684ab57b37524b79839b4371132310214a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b5986a4598110654236b0786584a32a0b972ba44611235028130, (packedPaletteRows 18 0x2f8007880ba205d02266005220790134421a209508478214b20118114b0025013a441d1216848)) [(0x593744a6684a1085925830785636a72b07aa29648911235027130, (packedPaletteRows 27 0x2e009a90134209a0414881e4049140489024421220830c068425c112a0246c80b62033022d6016a8025015a50292216908b4605a242d0916842)), (0x91a307342769849054789a25836548b5647b87690b12012512730, (packedPaletteRows 16 0x6c044510068107280b90154442a121104448185404999014c40a6041a500d2108842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x23849042b357579684b360785a987b409758156116236012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91085a82246337598579475b6a974430768b27190613201412350, (packedPaletteRows 20 0x9c404e012f0055300890154502a2415110688454412e0856c40a6045ac015501694084845a41290916844)) [(0x094b9284a273731685a87456658943709a6162578a13201612340, (packedPaletteRows 24 0xe005e8026880b420b98054a0164417202288424241e090702446405b10158112a02b4a05a422120968c0b4425a122d0896842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x93a61b097853283927850768596aba4956274a7131257026130, exclude, color 0x03a516348b629504a6b598a7b498576484ab647121032821530, exclude, color 0x43257a3187b0867b68803261b5094572ba84665115a23023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x206785a38624a175a754967b267304861489a06513201412350, exclude, exclude, color 0x7449a61b203574973b50732648209a166a59bb5112367032940, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63857830124309a67568994b832a51ba96752465b012024154630, (packedPaletteRows 21 0x74407a101d0222280f1208884444106120308478185409260256c80b61043021d6016a80b51022440d2112884)) [(0x0b9a33768259965315384248b97689b58064b4566a12102412530, (packedPaletteRows 16 0xe003d022a6015280191054808e220710888603c1226088eb0074903a441d2088890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09b356728874515b982439767893780b944569a312102412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x1976256ab4838b5896b307574b92487125764a8301215027630,
    color 0x580b40718529a67763143756ba456845235484b211203632170,
    color 0xb599837a37108591236a76565b8286b927b644a01123a027130,
    color 0x37a8b0795416358ab9496732794158b214598b2102123034570,
    color 0x10536088a4ba85323b5496318b83a27b6a4655b241201621430,
    color 0x173549a3497a45185307856658729b812ab94b8201234027130,
    color 0x0b8a94534476929583170868367268747248556151239021430,
    color 0x1b373a849965b42a5b07918897a2287965ba256401531021430,
    color 0x169203b78b5895639874b7916a8b469b246a856501231021430,
    color 0x75a510429780b7a923648373a859895b43765b8122016365210,
    color 0x246705bb53574946a18692713768547b7b965a9102312032410,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x173584063457491a2693078656876b81892b4ba251234027130,
    color 0x384700965746b494298321567a6385b55b92898171032521430,
    color 0x8b4130645982386ab5230764985a594862b949a311256024130,
    color 0xab34276584b842168307865347ab89749b76469101236027130,
    color 0x83672a41458476923817508766b43864a5624b7011235025130,
    color 0x984460562a8a9743879427651ab6087553a8975112302132860,
    color 0x38a285651ba1548a46b3765964a26b41725644b001237027130,
    color 0x45193052598a461672897653a849687978b3107122301638250,
    color 0x137a4598357419268370865298466741562944b081235027130,
    color 0x780806b4139ba9735468137826ab3894b746559221601721430,
    color 0x902b4a3a8472803356709623475687ba67a9856111342927140,
    color 0x659507b34964532786a486b8129b25744b78978103123021560,
    color 0x128a397a506983649570a18a93858047548a965421531021430,
    color 0x26930165a987854a9548879628326a273476545102315073a10,
    color 0x2b074166583753b38558024a67989847345678a102612472310,
    color 0x091a74683a486a768358a793689590524297665211437024130,
    color 0x34270a8966574416ab824a7b8713a628763899b102314032610,
    color 0x6403781267959383957647038823b7a95264595102124841630,
    color 0x27359a8538683744257309678645b591649257b101412029380,
    color 0xa379856345129466a8270759863ab98442a5656101235021430,
    color 0x709409828b7457945382536358b16457571b4ab132102312780,
    color 0x20580314378569532b69a573a579a97887932b6126106721850,
    color 0x964567b512709193a707865a4b9565abb29a45a311237026130,
    color 0x7835bb9a79675439a8170856139ba41b8a52656201238021430,
    color 0xb80568357384b6173a79328a238727a41746556402615012430],
    shareMany (0x60873129542697433a4162b8a5465a7095bb58678013102572340, (packedPaletteRows 19 0x36041b009344079105c80aa209504498211c090a0250c8086104ac0115014a20a4905a44111212884)) [(0x039a4b5991a686ab63b24170857834865092ab965621231021430, (packedPaletteRows 19 0x5e400e900f408a91044502e220f108b8824c2412108904488215b08156008a8045013a4421208e890)), (0x1357860a9ab487b6238540951ab63478509a42585621231021430, (packedPaletteRows 18 0xe900d30079403c881e404d12068883441221809044a8215320215016a20b5014a441d208e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a200b491464ba83855982bb61856b9434756a8122013536410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a310394947459085a268876596875b7b64b48a20611032521430, (packedPaletteRows 19 0x16102f00554806a044ca02e404712038843c411e088b024b8091b080d8112b00a51052481d2212908)) [(0x76910534ba7a420632b6828659957a8897a4a8970611032521430, (packedPaletteRows 18 0x1f200f8203a1035022e500b14058902c412e1817090280923102d8416b00a5015a502d2206908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x264098aa3613907758317468a5645764964a140312052152930, exclude, exclude, exclude, color 0xab400383a65924753b127587b85a9a87287b987411032521430, exclude, color 0x4820337607498683752685aab145576475821ba116032521730, exclude, exclude, color 0x23064a367909b35981b9726745ba56749714aab112052452130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x45a18348697946523768075a6852ba84975a665011237021430,
    color 0x3b8179b74a4601984a97506a3b0946736a48720215235635410,
    color 0x23b870679b63758982a8bb86494076255a91716152103534280,
    color 0xa396243768975275a807685a62185963b398556011247021340,
    color 0x6097543348a78b623a46987b537218074545680211206521430,
    color 0x9837345a962560845807617a696095a7b897556211238021430,
    color 0x9376b7480b2462ab3689715673a405794879b56135152021430,
    color 0x186990b4a7a5b36b79a60753a97849022417656235125021430,
    color 0x581b09aa64609854633477845a2468b5b6845972110295216a0,
    color 0x084328aa9837512759b0a67a597943089578156143521014320,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x395794768a06b682b902782b53ab0985b439656211351031420,
    color 0x93a25437986870383475076421890ba9a712556116246021340,
    color 0x2647069a86372094573b9528968973565b1860a113042521340,
    color 0x71a828723a302a99374524b82559378aa43786501b4b1041320,
    color 0x6814906ab83a95646a785b3a480579185714998122302532160,
    color 0x3859705468275b49280762ab491839057938556611246021340,
    color 0x285840536779a35b43280769a762639a0578556a11241021340,
    color 0x37ab6588394089679a076a8632190ba89267556211237021430,
    color 0x34a8254b708648729b075a268b1b08a694b3656611327031420,
    color 0x4a92363730785b84a50762714a7509638a32556116248021340,
    color 0x85b36457b82a70632879076b85103a85a72b556411246021340,
    color 0x098351ba8576a038766a9ba68997368a3465745122b12092310,
    color 0x3a2840594a593a4378076b79628936057268556611241021340,
    color 0x495a6046765943ba17b251345a078516a2b3795211302732640,
    color 0x2a0978a37695604579868b363897463581b39ab125012312570,
    color 0x9b74438a492837b89a263056a8b998a4b2a4756011261021430,
    color 0x479809a7838036553174a766546a347935694b6122512012380,
    color 0x792463735605194ab44058b45650a7239a53ba61226a1017940,
    color 0x849730a694687a83640751379a496a077524656211238021430,
    color 0x943917648276347823a4925a8413780568a9756015256021340,
    color 0x690874a5204a67432683aa27931547b99a48556311296021430,
    color 0x3a73bb780438a69b7280a4786290a678a849756211461041320],
    shareMany (0x789a4659b459a01368420b6a3271508a2494ab695612536032410, (packedPaletteRows 21 0xfa007c803e081f020f8047c0145202288034203a0454a006441708498240c0c0d8412c08b5012a482d2210904)) [(0x71a9805aa87467824163086723715b9430a6458a5613526023410, (packedPaletteRows 20 0x7c023e008a811330099404c88264057104b8425c11220484c20a6045ac02d4408a0254905a442d2112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x83775962849406b185028973654076b9a498656112532032410, color 0x398b2418b7047756ab0211a395270493495b756612536032410, color 0x48126055ba0373a93987b7a546a56987b789598122013735210, color 0x21380967455678944672134917b58643984655a012032732810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x174b3a439a80837127516968738a9324598527646501256024130, (packedPaletteRows 18 0x2f400f408a9805ca00a4417202a8a0544826220908498184c04919010c40b6102302255004a02)) [(0x9b62a3813a584756a24b9017867856257b84b6a56501231021430, (packedPaletteRows 21 0x13c009d004e202708138107c044e00ae9011440ba0414808e24071088821540c160486c80762043021d440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4869008281463b591597452673b4a3975487a384ab12012532810, (packedPaletteRows 14 0x1f0053300990104501a180d0486822341096024cc80362033081d4414a02)) [(0x375a80712b967354896549086b29b546702b61944a12123031580, (packedPaletteRows 15 0x1e080f02078027a103d022a6015280a9105480a6220b08468242b2021500ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8760162387b7506a95395a66ba54718245812a0123043243160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a1807a5943528b394378ba94b506842b4a8949712103b31270, color 0x2018754a832a995738a698446539074a6a97207513102421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32174b98a3b02476a865315b9b7a56541974718a5605832021430, (packedPaletteRows 14 0xf01054209a043ca02a4417140688204112a0492c8096100b02115008a20)) [(0x8a791344318024672937869b7a91515a694b468a5605832021430, (packedPaletteRows 16 0x8c045e00aa90154402a104cc026404710808225c108a0616c8026205b022d5002a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25a485a1b90647548b925b534183649a3918a6b102132032850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26756089451893573a2a376475941ba68494b7a91012103436250, (packedPaletteRows 17 0x58802c20160122880d40899402c882a2201104a8485c2122091704488215c0921810ca02)) [(0x917b806548746a517592076862347358206a35818a12431032570, (packedPaletteRows 20 0x9e005e802710138409c084e022700938026a045cc02e5017220a90124108e0495012b64033102d8108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x69a207a968512b84486158b34a32549a5364914012031536280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb832038492591718764a7b6954978759862617480625031415230, (packedPaletteRows 23 0x5f002f4017880bc1056042f0117804bc0114808e241511038842424121093042181854048d9006c2036044aa0294414a02)) [(0x173b53a4a5924789b240781668a759468a5a27955601231021430, (packedPaletteRows 15 0x5e801e840d408b98024a022441720238901c42262085048a8091b200d8406c08))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x347b897a4b9783062b9840157695ab210a8976585621246021340, (packedPaletteRows 14 0xf20078803c101e01128115280888454302a120308478243c10a1880ac08)) [(0x3988a05523b0614764a71758ab2b7391a7485456b712036462130, (packedPaletteRows 15 0x4f000f040b4806a1054c0225011220a8a0544206108901286403310218410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8920a5654a468138499283a76a31504276456a7312108612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x379ba4991a640857238170868a5320875a4628955651231021430 (packedPaletteRows 16 0x3c4025101e840f408a9805ca02e4055120a888243026121308448215b202d8812c08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x785047a46b412b68a238743765309684853a626112502a53170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a968453695ba72a87317086b359848690572865561123a021430, (packedPaletteRows 11 0x5e020e9005220b884242112089304248125b10258406c08)) [(0x4a776093652b14961271345a8b95705876429ba7ba13203423610, (packedPaletteRows 12 0x4c042600aa900b4408a0434c022090b04298184c09218810c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x794b19a6603ab356053989ab5786052a3475658122713079210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x193b349b3206a882a9b078136a59ba80594756495641251021430, (packedPaletteRows 12 0x4a40450822440f20238a01c422a108504828215b200d8806c08)) [(0x279b9a46363a0848376073953a28580574215a985614129021430, (packedPaletteRows 16 0x2c013d101e811728049105c80a62415090a84234121a088d042b6405b10218416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x079816a62a43a8498493525086a76b9870a436575712312032410 (packedPaletteRows 12 0xbc0235201e880f42099804c8086241710468421c122e0897024) [reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x786996a246832907ab5087931a748508a6943756b512413034210 (packedPaletteRows 8 0x7c021d100a500d22049010c420a1095030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x964028691067887547956b3465581349751983a213032542160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09a8734423618739a16270858165a64a508ba5465652137012430 (packedPaletteRows 9 0x178024a4045022a501720278903411060857012) [exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04891462538a54936ba72098ab986659a04ba4965612312032410 (packedPaletteRows 12 0x7c0844a022404312078880c421e120d08438241c109e060f012) [exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8037096253878a36439179284a546a16a4798546a612102412730,
    color 0x9885349a1764256973a2817085693a775a42a4865601231021430,
    color 0x80390562857473865a719927a664573a49864a18a612102412350,
    color 0x96a934843510275687a260757a398507894287a66511236021430,
    color 0x566704842a53987674323586a84617093458a1549512102312760,
    color 0x48628491375564a7683710853a95295a684294765601231021430,
    color 0x75275096482a43964a76a358a3865048763386794911201321750,
    color 0x73056948789a034123a1a857a8947579a48368196025021415320,
    color 0xa73a513670458a983a47108659862807465468756521231021430,
    color 0x5390432797896a813652a387a9173078459167456542612012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1282 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1282] treecertify1044_1282 (by decide +kernel)

private def treecertify1044_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x278a440597b8b5683391b607658a1139508657395612426014320, (packedPaletteRows 24 0x2c405e100b04134807a201d082a601328039105480ae280910298485c122e0897042b6404b08115012a20b4823a301d108a848)) [(0x479178039218685a7236450657ba4359a08a35795612426041320, (packedPaletteRows 27 0x5e022a804330099405480a2221110268604c240e109704838223410ad9010c4096105ac02d5016a20b4a05a482d20968c0b44242122d0896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x367a490825367916a285705764b5a3908594356112427014320, color 0x8356a76841830379526b306a9290578a295abb7541214024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x427839a125ba0673783420576b58a8b59a5b456311427041320, exclude, color 0x9712b07569843651836387485704628768549a7122503432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39449b0a2ab717a54a5b40875972b869065728915613235012430, (packedPaletteRows 19 0x5e400f10034406a012480ae2217104b88144210609110446821540c1a0256c8046014ac0211216848)) [(0x09aa374268743780a459a85936126b694291685a5613215012430, (packedPaletteRows 25 0x18106a404d1012840f30078903c441e208f102b8425c11220616c80b6205b00ad6010a80b5015a50152208902b4602a241d090e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x71438a0ba85035968a76973657957ab27684556213612012430, color 0x0988249663a74a25b731b767ab50b6a37452965141253023410, exclude, exclude, exclude, exclude, color 0x017a4a923ab854b465698539274b9a859246a56316215012430, exclude, color 0x359a80746b375461646b295249097ba17b32498121305253760, color 0x01342792a7853b6ba48a573ab1b06445728a156316265012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5306aa372983189454b599b7827740b38b7192a40615201412350, (packedPaletteRows 19 0x5e008e8407402698014a01a440d202a89054442a209704278123b00a95010940348122212d0910842)) [(0x9107882a54633579a6397a69b744307682a963170615201412350, (packedPaletteRows 24 0x9c044e0116500520288a0444412209110258485c12120496c80b6205300896010a8085015a502d2096902b4605a212d0896842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa658320774b29736439806597b8936321658756114245012340, exclude, color 0x4987657836520a6437a4017ab8a0788124a5665123532021430, exclude, color 0x7a25440a39b8b9b49893a2650ab84239875ab65111523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a236493987875a358702456873a06927a53856112541012340, color 0x94376a46902514872bb084b9a09b76236a78978113261023a40, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a5278054a28047669714b295a185942785794b8561313b012430, (packedPaletteRows 22 0xf1007820bc0855101a8415402691014809a2417090984204111a060d02478095b202d8414a8095100244012094884)) [(0x785b429632a70476a31841058b9854a05896b58a5613632012430, (packedPaletteRows 22 0x1f8017a007c103e041f010f804b9805ca02a44151202888144092109304826402b08256008a8094885241091216884)), (0x8b57b4a532a90468a48671907b635208475974b55612631012430, (packedPaletteRows 17 0xfa008c0846020e90174409a015488262043030a8122b20296004a8074904a44292084890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x620847933877558496418529a405a96136149a7121302523680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1833905646a59ba327613649b57a5ab28529b41ab802124014360, (packedPaletteRows 16 0x1c04252022880b4023901044426180f048a8123b080d8052a8075105a809d2416890)) [(0x574320a719b6956727683604a5b6a8b51413592bab31214024370, (packedPaletteRows 18 0x17200b8089a201ca002280110488424c121a0248c80860152c0255010a20a4904244212050890)), (0x05432b674175798a2768398065a966a8113865248a51214024370, (packedPaletteRows 19 0x5e402e6007280b8a05c48262217104b8814c241e091303098095b202d8406c02b5405a882d4056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x586201a6945376a35427b369a149b7743b59aab102143072560, exclude, exclude, exclude, color 0x27068344b675418987780263566b949482671a1102531952430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087756899348395ab251a4a0595a93608143a7682612124014350, (packedPaletteRows 21 0x178208a205d081a600f28079103448122217030b8123b201d8416c02b5801aa02d4056910b4822240ad1216884)) [(0x283100469574498a69b753a7685769b5aa74836bb812023513420, (packedPaletteRows 21 0x58802c1045201a841540299400c88064041140a8811c24120886c80b6105ac0254408920a4882241151216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x076a1439a37897629a45570963480798526a165121235021430, exclude, color 0x309619084677546827573a1a78456925396488a121203523910, exclude, color 0x429a80332a59ba757341b52166a63b1387b4a06715402142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a62389b5409457a537610768732806927614a55611235021430, (packedPaletteRows 21 0x98209a404d00ae5015220a8905c302e1211044a81854092d8816c20760142c0094416a0284a05a482d2210902)) [(0x48a6295473a074863958b10687a32b0a6286175a5611235021430, (packedPaletteRows 18 0x1304098027a404cc01e501314038904c44262093102b8223b10258416c0225105a80ad240a910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43720977642a94b954b3106a7a368b06ba57956611235021430, exclude, exclude, exclude, exclude, color 0x085227939aa56143646a3b5b9790b746b18397b115204362150, color 0x6310a4734680572a468a57b9574b6559b814207218032521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x485b31083b52965898324076a7b7a39056219b355619241021340, (packedPaletteRows 14 0x138017a004c044500ae440d20268813c210a090f04498183c09292096902)) [(0x2486ab90397703a55723697aa46853ab913ab5260611042521340, (packedPaletteRows 23 0x5e4012900f4404a1034a0064057120b888444122108f04878223c10960611024980943101d8410c0295805a80a52812902)), (0x48365198a47307a928a94076b727a085392ba3855615241021340, (packedPaletteRows 18 0x130113402698034a00a440d20218811c302e090f02498095b00ad600aa2025015a502d2412904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x498795463b0b5321680758a9b30769275893656116425024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0471985a734b692a9b6a309162598b6a734257865611523023410, (packedPaletteRows 21 0x18044a20250822600f280889044440e204f090b8245c108a0495012a6105b00ad4412a0254901a442d2088902)) [(0x2a7799824950646341510678ba534028785347a25611536032410, (packedPaletteRows 21 0x5c002c0455202a841140289014c5026241311098824c40ae0916c20b60142c0254412a02b4905a442d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073795a38ba6bba7890766252a8609b82549356111523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x519720697b8836546b35430827a89267501479b5b412413032680, (packedPaletteRows 14 0x17800b8081a404510124053090984254120e0254c80a6204b08295014a20)) [(0x2875806135796258b5694a97427a44086376937b3b13102421850, (packedPaletteRows 16 0x4c024508228043280b9104c502e241511098605424260913044a8185c091a0250a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25786713696a95495a2434671a8795177452840013204123560, exclude, exclude, exclude, exclude, exclude, exclude, color 0x279598160365a348a680ab5ab91a0549643b956412328031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47198b613b7258463a52707856a2968ab896b5715603231021430, (packedPaletteRows 16 0x4e0026801310098204c014cc0265013220b8a05c440a0856c80a6104b00a14416a02)) [(0x2491883316465a497489b03685ab39572b7251895605126021430, (packedPaletteRows 15 0x16020e900f4204a013c882e404f12068213c0c2e0254c40760152a029440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38718962a44694a56705278a9595a1274a58956103632012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b7ab682415034783286587b9a54816977534b6a5602523031420, (packedPaletteRows 20 0x1d000e02070057480ba2054c02a50152207901244102088703048124404a59012c2096014aa0254412a02)) [(0xba7196b938402476349a88b2715451a972ab64895603632021430, (packedPaletteRows 13 0x17840bc105e022f00954402a010ca006404d12008223b2009880ec02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x341296b72848565b791987a280b4a3983b17556025731031420, exclude, exclude, exclude, exclude, exclude, color 0xa6b429529a9503735486747a01738679a38426b105412712350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06784499217783a534ab90a71562a7409a3958425612513032410, (packedPaletteRows 18 0x2f020d4806a103500a25011220b8884c302e120f04878211c0c2e0256c8086203b00895016a02)) [(0x04774966218a8345365b9a781568a04b7238a5765612513032410, (packedPaletteRows 21 0x18400c08551012840940279801480a6281711088824c40aa1817090684254120e0605012b6405b00895008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12b0976a678385946a8685274568a9b45524b379b701012542310, (packedPaletteRows 15 0xe200704154803a204d081e600f104386054240e088d01236401b080d5006a20)) [(0x2895048952361471a62ab789b4a379a8418376b40635021415320, (packedPaletteRows 15 0x56040b010d4407a104ca0164055110686034121a088702418095308258054a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0926a85384271ba9816b3356493a86684b5397a141502325410, exclude, exclude, color 0x75026859a3a9436b42b87698ab41b7683657494104015715320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03747252586a65931a27694073b916ba4055637b8314123014620, (packedPaletteRows 10 0x2a880f104a8604c242a091504298182c04a19014c20)) [(0x3987846695a072a42a64ba2089156405b9854986b613132021430, (packedPaletteRows 10 0xf100782079803ca01e440d08458212c049d8814c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa4808762841376557a34352a996a40978654679213102512430, color 0x5b42957386105b22789405aba60864a582a9ba6314132014830, exclude, color 0x03469557a827612763948b5371760458562972b814132014630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x870a028463259b61364173852b4649587b3965749511203472610 (packedPaletteRows 14 0x2380118088c012d102a6015280a90104412e204b048b8095320298814c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3705094a8778a63ab4657b886bb182434832a2b122015415370, color 0x6a50833247a7b614152864b8709645835a724b4211302653710, exclude, color 0x0576903917ba837454276ab6ba1695421675896213032452130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x507b70636128542458b8347aa694ba5676a3287b9811203423510, (packedPaletteRows 7 0x2e009e6011090a8243404a58412c02)) [(0x7a6860a35087945a27449863b3612375824957319511024321760, (packedPaletteRows 12 0xbc0455202a88154026980448096241704858184310198408c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x58409895a495b374713462a8b0a87567b52188b127209a12540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x32776496504a878a54ba2986156904a57b846a275613132021430 (packedPaletteRows 16 0x3c401e082f0045420ba0144882e404114068824c112e0851024b8094b202d8810c02) [exclude, color 0x9b6016737a8953765318484b4ba9652564817a8123201542630, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x0b78635a8b9a2965359b12769a087bb923a5856113625023410, color 0x65a02838b6527a34507487349487068a4b5714b112325031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x038418797b225793b69a462b185364906b7ab6477a12501651420 (packedPaletteRows 9 0x178203a1044a0224055102984824212a0855012) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x8450282476b7a6a47390a85136a745087a68256315612012430, color 0x5408713a0965738462a64171a862b4a578a25b4213037561230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4527058128996b75364631458bab09a877a31248a816203432760 (packedPaletteRows 12 0x9c2026021300934405a015c4106180d09018424c12260857024) [reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4a7520531064864979b658b936897b934875108213021513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6303487254680354689a25717a69768a31b82376b012041512340 (packedPaletteRows 9 0x13804a88854240a10910489822540c160495012) [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x794508a507623861489b7a65894715b15768265123632024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0425176788a506536949b542a646482b73874921b212371031850 (packedPaletteRows 6 0x302018048a201c80a61207042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x03a280125877a956492873624a982549a86564376716103431520,
    color 0x427451913a8369078765a98763a9589422a716856503126021430,
    color 0x3942046874998632a381525739570854656a79186a12103517420,
    color 0x68374098431a2985254636797a659763893a85720611042521340,
    color 0x80540a9492136415763672a575992537423574a9a81610a372460,
    color 0x54324a7713578627683a9085689859a3113965249601214024370,
    color 0x702a04754694133695a87561528a39754458932a9816201327460,
    color 0x4a97aa46183769628353578919528950a71258a65603126021430,
    color 0x614a7378504756a3298809a718979012495a4182562353a021430,
    color 0x294785a43806979487306a25713a2064118546a96532715012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1288 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1288] treecertify1044_1288 (by decide +kernel)

private def treecertify1044_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x483ba0892564109373757a8662a75ab4368943585612521014320, (packedPaletteRows 22 0x1301034408a045cc02e5017220b90104441a2101104a84254112a0492c40858052a01d4410908b4824a2101088e824)) [(0x245a83047136079686a5ba5719782947a588a7545631213023410, (packedPaletteRows 25 0x5a002c10252022805711098825c24261081044681834092d9016c4056045ac02d5016a20b4a04a420120968c044425a122d0888824)), (0x1238708b498565ba794ab7a83a958a043977a9345621512023410, (packedPaletteRows 22 0x710038084a4015101e80492808901045002220d0c0b84834121a088d04298185b102d6008a2084825a21010896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8043195657873682467a7392b8695029a85649a123104241530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x718350472358506974692865a675886946b94327b912312013450, (packedPaletteRows 20 0xac040d02068041110a88404412a0913030a6405310218054b00a5405280a92814910a4815230291214842)) [(0x80739905a562268a146146756351b7895b24a3985a12304143260, (packedPaletteRows 25 0x11a008c4046022f0055480ba011ca02e405311098843c412e2055090a8421411060256c8076203b021d8056b00b5405a442d1216848)), (0x5243607a13b891ab74570856ba86584a0ab743816921321023450, (packedPaletteRows 21 0xbc005c804d100a810540298a04c3026091304498213c0c2a0248c80462043021d600ca80650142441d2110842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x817b04839422596b72365a68579758536794860412013513420, exclude, color 0x21a5b93575098b4636a45b485a8426a83294b79012013413250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70985602982321b7a465413a689a497851b89346b621301453720, (packedPaletteRows 18 0x1f800fa003c043e00a2440d14068824c240a0915024580953020d500aa02a48402410d2048884)) [(0x2a750856b863391046a4ba7a24693758b145ba760613021415320, (packedPaletteRows 23 0x16400b1017480aa2044c022221110898824440ae1813084382134091d9012c40b60442a02d405294054844a30250912842)), (0x263974a03b75108368b5b478a54a56874b4187960612021415320, (packedPaletteRows 24 0x9d0016200b010d408ba014cc00e5013220384254112e085502458094b20258106c02a5805250212112904a4815a30251092842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6454a2537962870a9709553a697018459875a8a113632046730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b47338427656894a581a0379276549780683b565612521013420, (packedPaletteRows 16 0xbe005d202e8813408a9103c808e21071041818240922025091084845a41291212884)) [(0x0a748b592a85694784b1903732b75738409947385612521013420, (packedPaletteRows 17 0x179006a201d022a804d140b8885c412e204d0c068243411060616c08a5405a88251214884)), (0x0247268b379586944591a02893725a94807b84795613531012430, (packedPaletteRows 19 0x15009a600d110688434411a205508488245411060615024b8095b202d8110b00a48842421d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0821439b83a69a5a75a6993a5b7b04864b62556214132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x064398a7a87491573a059b2975795306a593756412128013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16b2934773a5a9b842607865b87a689b79a8b6735601213023410, (packedPaletteRows 16 0x1c400e0212440520208882409260246c8056042b0091600aa8095105280952108902)) [(0x189ba934a453645842607865283b936b77568ab35601215023410, (packedPaletteRows 23 0x5e80071003808aa403d00a660172207901044426208f102a86054242a108504878212409259012c0225103a442d210e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x637ba0621a88456453a27488b20856596147374132107531620, exclude, color 0x1a782359654874a930817296715a86783a62565041263023410, exclude, exclude, color 0x8945036a6729542760a7539548a796278b56956111342023140, exclude, exclude, color 0x2a89387a35406a9615905275927089479368a56142316013420, color 0x743506a1a5854427608759173657968396472a9281312023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2543b90815360872897a86714657619346379b42b712052146350, (packedPaletteRows 20 0xac081cc00e441314098884c422a121503088125404a99014c02058052a0294414a02a4821a40a11214884)) [(0x0a73b82763985364951249764657905831629375b814102512340, (packedPaletteRows 21 0x1c00aa4055102a811540269404444222111102284834211e0494b00a5405288194054910a4825240a91214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb40598433827596a2a19b65b019568386ba45a5122304163820, exclude, color 0x379a50858278359143926a5657a37827813a40641a102412350, exclude, exclude, exclude, color 0x092a28b74353b56a376ba28456870b96563a956114142012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b9806317342a409a73329ab961a35764182a4760515052621730, (packedPaletteRows 20 0xbe00260413010f480ba205d022e8051300794044882a0483012a6204300ad600ea20b5015a502d2110902)) [(0xb8610659496082a52a5728b9391b75764a7b81969413032721530, (packedPaletteRows 19 0x5e802f08178203c0425202281154024940548082280d108486024241e0615012660402c029440a902))] [exclude, exclude, color 0x9b3a04b8233ba04657273784a95764125497807611052652130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa3089355231492898a62843456736426814a9b7011502465130, exclude, color 0x387105949694a07287289a6b85576479681250b613032521730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x94ba26082a61564938b0758392a7a9b06b4395865611235032410, (packedPaletteRows 21 0x138207c022520228115300a91054809a211710278420c121e089704238125c0495880ec0876013a88094054904)) [(0x3b94a60383615689a790759284a289b0674285365611425024310, (packedPaletteRows 21 0x17c003c101e012e88174087a0124a01e404d10818243c10aa060502456204b00a9600ea20a5015a502d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x48ab96785404535109498647530689763512821122132036540, exclude, color 0x3489a0569325687742076825497509a91763556113246021340, exclude, color 0x598b4633691379587564257a2057837b2846569011426024310, color 0x4387905653a989b107582b45253907a3248b656116426024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37986a8794ab5052910486278360596784a256876411324023510, (packedPaletteRows 21 0x7a003c013d202e8815140a88854422a2093090b8245c11120852c0896015ac02d4416a02b4885a42152096902)) [(0x26b85a3749b94b7a9108763725804937bb9746535611526023410, (packedPaletteRows 25 0x11a002c1016010b004d4806a201d022a601128089104480aa2815110a88404412a205304808225c04ad8110c0235802a88012208904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b156a8489725947239788274ba705828276556311643023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x986ba07ab59431523815287b65b49146879793842012302436150, (packedPaletteRows 14 0x2702154808a043d00ae6017202088224302a1203084581833201d8110a20)) [(0x7361206254793856a984a89b68947507824874a3b412103531260, (packedPaletteRows 13 0xf8207c080ca02a441314098224c10960496c80b6205b022d5012a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6a9406532137109729ba574b6a1476589b54305213023746120, color 0x765486947a12a568316275b847307186a37982a012432034150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a3508249725a531b96549b54340719867942a8112302437150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x145a437637802841b927b648279868b9798615735601253023140, (packedPaletteRows 14 0x2b4009408a98034a02a441320298813421260246c80a6202b02298048a20)) [(0x189a779647320a4b4253b056b53a70a579a52b675631216023410, (packedPaletteRows 18 0x2380038801c0435202288114088a0124880a091304248121c04919012c40960422a0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a9b87417a72b5893534658a568b9a2b314a707102103431250, color 0x73849894b110a98a35a2b217658ab95b9273865021573032410, color 0x82571459b2b8746560589b347534181738642a4021736032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x53a1208247679b58b3748695a8260754887954a39b12103431720, (packedPaletteRows 14 0x17800d8043a200ca02e44032022848341112060d024a640331019804ca80)) [(0x218a306849736452975508abb5a49750a75a84926a12312038910, (packedPaletteRows 16 0x1a405d021e8055300991044210e090704248123c04ad900cc40b60122a00d4406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x538a69942169b3a8a3b5946570b346139ba2602215102461350, color 0x9563062517a9414847593a7b637b597ba5462b2012012437610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x159a09323a937804ba7871627497465a34836a1b0652021415320, (packedPaletteRows 18 0x780178205a042d00ae440f104988144241a0911030b8122404ad9016c40b6044b00ad5010a02)) [(0x1677a80235bb03a949397ba2b47543a87381574a0652021415320, (packedPaletteRows 18 0x708038206a4035101a810d40289805c50222117044b821240c260256c0886015aa0254410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02b469839b52704486b6931576a9458b7489296153132021430, exclude, color 0x54269ab36a729a357623467581470627a4619b9101532054130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a50789573418a76186a46459a895463b1674950632021415320, (packedPaletteRows 22 0xb1005808bc014d200e8053280a9105c809e220f10878825c40a61217042181844092e0256c80b6045300ad5016a20)) [(0x239744b17b585465ab3a97a189b0a58949b623a85601213023410, (packedPaletteRows 14 0xb04058083a4055021e600d220790124409a060d02476404302214408a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a30586497847689751a589798634a713549606132021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9320561b836954742780765b1732389406768b35641215023410, (packedPaletteRows 16 0xae0056402b1015840ac1056042b01158049a404d022680571086824440c2d900ec08)) [(0x2790537a7351860b3469b482468b9b581478b9256011032425130, (packedPaletteRows 16 0x2e0056202a900f4407a043d00aa500b108a8604c242a1093030b8124b20298814c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5a3630a194b8194a47b86597b520478562a849b3b821203523410 (packedPaletteRows 14 0x17100b802aa0434c006500d202184844121e060f0123640331019810cc02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0889402a475761b345386b29787981a5b5a97a6112024b54120, exclude, color 0x73a30424569a7482b36ba75206784515476ba58612153013420, color 0x3a8517542840b460975b786a0b4856a45b87176123231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1283976b580456437ab0257a689092a7665724385641315032410, (packedPaletteRows 14 0xb8003808ba401502266013110988144302e1091044a81824091a0254c08)) [(0x61aa40636297b47b283a5194b15058764b2953a45715203423610, (packedPaletteRows 15 0x360823020d8023a400d101e4417202988444240a090f03088094310218110c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x06894637275147956375848b535a06b1b9a84a5113207426130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x193a379ab4720585708a322a76b60748bb2469a75641513023410, (packedPaletteRows 13 0x38801c045e00a68813408ba0144880e204d084682234092e0246c02)) [(0x398b081b240587758672591a293a2749b29a75b85641315032410, (packedPaletteRows 15 0x1e080f00534804a20044402208d0908842541112084d030a8123404ad9010c08))] [exclude, exclude, color 0x04a168b1279b29350a1893b57385b4978534256145982023410, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa670089327187b56436143852537ab619379a6475b12024841620, (packedPaletteRows 14 0x2b2015880ac1056042b008728008a05c412e109104888224410ae0493012)) [(0x235005967917648a4371438589a65a815969a736ba12024641720, (packedPaletteRows 11 0x16200b01074807a201d02164041140a8823c112a0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2908a015a7667853435149873898579a6b65734a7912024341620 (packedPaletteRows 13 0x5880bc013510268055300b90134502a211710218485c10a20483012) [exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x0377a1294579654a6805328a815407a985631b6132a26031720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17a830969a4ba5856078322ab5842680b938542a5641513023410 (packedPaletteRows 12 0x1c400e021a90054087a0154882e280d0c068484c10920493012) [exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0414789283a64b69397068b27188ba904a38b6915612326031420 (packedPaletteRows 10 0x2e8109402798054809e281710878823c408e0915012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x237260957a1486728463a2899581aa68497754360915103431720,
    color 0x877843aa93112a042496178a9a567578635648925601952023410,
    color 0x08752035276a439836167a4864549837a832a7199a15102412350,
    color 0x89933a417485279a246567a1568487905762584a6501312023410,
    color 0x3072a355468675496486a5968712507848a719230912103413260,
    color 0x591a43898a34a12478175aa739236048972846536501295023410,
    color 0x70293a467824735469564a4685a07856363a5918a811201329740,
    color 0x398a39741128456547158a2367948a307a4526735601265023410,
    color 0x9705a38692a49542660318a9861748a0583a57695611273023410,
    color 0x893a513562086472467095a17890598a6986a4535641213023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1312] treecertify1044_1312 (by decide +kernel)

private def treecertify1044_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x41239b0725ab8a753b12a497987a16753ba74a950613024514320, (packedPaletteRows 22 0x2f20098809a041c80ae221710868825c40a2180d0849824341122084b03068125b08098100b00b5404a88212116844)) [(0x7a9b406a2b43105836524567925783a4769586976513021714320, (packedPaletteRows 23 0x46080a9015420aa045500826011220b901444826091103088124b20098110b00854032422120968c084424212290894824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x067588723a116775b40ba94b35b5a403314baa9122832058170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07553147a6882798a62654729669034739a85a6213891051320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4929206748a5a38177596586911586796784906313024514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a26943085610839ba82a9763495656471645a28b011042825130, (packedPaletteRows 21 0xfc007d003e401f010f802aa401d0212241108428182b200d6012a8095011a442d2116902b4602a24210916842)) [(0x3166aa0392750834a89894a3759845647b4895622b12012415630, (packedPaletteRows 22 0xf80078081a040d009a500d220b9013c422a209510298604424261097042b8093320158100b0075013a441d20508c0)), (0x4a6603b982b70839384258a7b39745647178ba647912012415630, (packedPaletteRows 20 0xae0055082a8103402398034a01a440711058822c212e0905030280933201d8040b0054885240951210848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x583b44083b21a794a2289aba7b396412957b479011532058130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30a2880a923bb786739457549ba7b35981587236a914201512340, (packedPaletteRows 24 0x6a100d00a6500d2206890444422210f10448482c1206084d0246640330229804cb006540324201208c8c06442321219088a842)) [(0x250b8076a98436b693a457746288b96a713b28769a14201712340, (packedPaletteRows 25 0xbc002c402d2016840b4081a015cc02a501722008821c302a1207044182144090d804aa8055015a410d204a8c054422a1215088a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x08452a84b9817696374572ab94609b7319286b9313201712340, exclude, exclude, color 0x231874356749a37695091a92674079628964765138521021430, exclude, exclude, exclude, exclude, color 0x2a7a3497942803496b07695b2ab3051a83ab556115247012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8896323495061b37ab50a89a2b540827575a925614631012430, (packedPaletteRows 21 0x34207a0134c0225011202689034421a205709098240c0c12048f01276405b081d8108a8075102a440d210e890)) [(0x3158b69527b906a4962b805172385403875987b35614621013420, (packedPaletteRows 24 0x3d001e202b0405480aa103d0222441512068843440921095030a8124c049d9004c08a58052a011441291094844a411d1214884))] [exclude, exclude, exclude, exclude, exclude, color 0x714803ba32946984698b256b97086457b93472a120312673410, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x52a10a29798a54368198b6a3745646196958286013542742130, exclude, exclude, exclude, color 0x4a53b8399b66a125104a9589a4027468b8a2696210351413250, exclude, color 0x3972425453706186b3a08278b27598747b89656614531012430, exclude, color 0x39a850727540614692938ab3854839757839556614126013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1274583aab826734b150825672ab8b74a9a5861b5604136012430, (packedPaletteRows 24 0x1c044e008e840540249014448022211104988134302a121304298094b201d8412c0876014ac0255012a2094904a440d2112890)) [(0x835970342486a712a85419576a781b7a979426585602635014230, (packedPaletteRows 24 0x3a400d080e8113280191004442e208508468245410860496c80b6105b02258056b00b5405a882d4046920b4881a422d2056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23a4058814659a9657089524566478972138676130172921350, exclude, exclude, exclude, exclude, exclude, color 0x0952b384b792a816140a9a36846a2b891a36b56412389013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x052ba23768b337a57147b826465876ab31436b8a9610152412350, (packedPaletteRows 24 0xd00060403008b480aa105c882a2405102686044091e0250c8096101300a56010a8095104a80a5241291094824a40a51212884)) [(0x9177a63234680585b4720976b38480971a18b5635624516013420, (packedPaletteRows 25 0x13c009d004e08270043408aa011ca01e4057108a88114240e109504228185404ad840ec02358052a0154416a02b4881a412d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3201b8a85b77956a876a92b45676b39283b67a9013102612350, exclude, color 0x7231a2854738aa96755244569036783689a5768014162012340, exclude, exclude, exclude, exclude, color 0x8b23629154734587659819757083565a84267a7113402642310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a219b0896b0847a835239a63b5a65674869a42b6513052421830, (packedPaletteRows 20 0x7c10260413010f42019803c8806404f120b8824c300a0604c2076043b00816012a2065013a441d210e902)) [(0x2a61380bb47048792653a76897ba65674487a12b6513052821430, (packedPaletteRows 18 0xb0215480aa104d0212405110888822440ae180709098241c0c258416c08660102c00d4412920)), (0x3b6700896a84ab87563ab13214378567425714689212052451630, (packedPaletteRows 16 0x3d001e10228403408ba013ca02a22090c0a81844092a0252c2096044b00a56016910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a475109b636b829384076487b287350b921b6355615246021340, (packedPaletteRows 22 0x2b8015480aa105502268043300794014881e404310818824c10a60252c20860452c0154404a02a4904242292094902)) [(0x76543b08a8939b123690758496a9a368b28ab4565611425024310, (packedPaletteRows 19 0x3f001f40179007c203e081f010f8047c011500925003220b8885c420e180704226105b020d4040904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0627458a531688346a7015423ab826059463a39127351012670, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9351673856b46719bab13524897086752b2a54678010423723610, (packedPaletteRows 18 0x2780138109c024e008a8107402a88854242e085503056041300a96014a20a4905242292086902)) [(0x73689a319b64642b7b85311b84720675852948670a10423723610, (packedPaletteRows 21 0xb8021a041d00aa6011280590154482a2215108a8825440a61213084b8092b08158112b0055102a442d2106902)), (0x5b216739968467148a913b248b70867523a9b4678010423723610, (packedPaletteRows 17 0xbc005d002e4017040b8105c042e00ae9007402a888542426109503026015280ad2114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02775b8a41b98389347130753a89b62580b459ab5614921021430, (packedPaletteRows 16 0xaa4015080a8105402a9403c808e210d104986054241a108d044881834091d810aa80)) [(0x06783a674a148329347350981a237924806b89a75615125021430, (packedPaletteRows 18 0x1a900d4086a0144c01e5017202a890544426208f08498222410ae0248c8096105b022d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x09424735611a8375b8049675b2798b0628b9756813254024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x129627937810564357898a528a317b489a4b85275604135021430, (packedPaletteRows 18 0x70045408aa0134c012440d20298485c212e0895042b8124c049d9012c0896015aa02d4408a02)) [(0x479a16b374902b28b3485a19ba1981896938217b5603247021340, (packedPaletteRows 13 0x98087a1034c02a5015220a90134441a210d10238425b08298110a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x429014965257ba656057bb537931a97318642ab120436732150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54a2693686438a542a1577928397264163a7907105301821650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x275a38bba48076348766b07546590738b18b692a5613142021340, (packedPaletteRows 20 0x2e0016080b02138047a043d00aa6015220190144442e181308498224c09159012c2056014aa0254406a02)) [(0x312a7b826837b564793059a84569067a5893b5425a10412642310, (packedPaletteRows 20 0x3c201e012300434801a1054c02a4415202b8905c442e209308478244c111e084d03086404b0091440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x169802672b59a6a4238b414859b5378463b894160653021415320, (packedPaletteRows 20 0x1e003e201e90154206a043ca02a441512028843c301e1213044a818540925900ec2076043b009d440ea02)) [(0x2a1ba604726809189327865984b34956793658410653021415320, (packedPaletteRows 21 0x17a002c0455202a840b408aa015cc02e50172209901344212120708488223c049d9016c20b6013aa0214414a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x372594a6713b5a9a7807421ab86a4657b285b34a0610312423510 (packedPaletteRows 19 0x5e100f010d4809a103d021e804b30069402c881221170c068481410a20613024b6044300a55010a02) [exclude, exclude, exclude, exclude, color 0x9a655914b3725708463876294085163b9876176210723138520, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, color 0x5b80a33a574262969468a8964a6781943a98206110352423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a0507ab357948296345687b46981789b4984a26811032425130, (packedPaletteRows 17 0x7808ba0454a022440b10858822c409e181509018423c121e084302498095b2029840cc08)) [(0x2a648953427085138677b2959753bb50874576986a14132012430, (packedPaletteRows 13 0x18403a405508268115402898044422e2097084b81233200d840cc08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x724906aa875803b8965293436573981a412563985a11042342170 (packedPaletteRows 13 0xf9007c0815202e8401300b890342422090d030b8125b202d8108c02) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x380086947a8537a45b921749469ab8b7941639b122103531820, exclude, color 0x09832416575739a66402543756a87904a5849752113a20a2160, color 0x56960889753212877816a35604a3764a97382a7114502325410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25a980b32065b598679a8343657a43b8118469326b11042342150, (packedPaletteRows 14 0xb200f810ba103c4422210f090a84254111e061502478093b0829810ec02)) [(0x82770693b90a1b8675287a43657ba386464a823ba911042342170, (packedPaletteRows 17 0x118405c0846020a900940809805c4126180709098244c1126084b03018122c04958408c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x264a7937745b54a8803471924a0856323819a6a510127321540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267ab9a23416731948957b54b6935748618569740603021415320, (packedPaletteRows 15 0x16080b011348079105480a22217104b8814424261091030180953201d8110c02)) [(0x1b96797a34262817454a898a719359486a3698720603012425310, (packedPaletteRows 15 0x5f000710174802a1045022e805520258883c4116120904848211c09160250c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2067708496213584735951a2ba56956974a35476ab12301436720 (packedPaletteRows 11 0x46080b0111420ba045c42061809090b824440c220493012) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x890b1a34045369854b86a6954b253784a59315a126021b21360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b9a025789337585643296b169a407619a4168975634582012430 (packedPaletteRows 12 0x1d003d20228415402794004442a204509048423412220485012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4b088937265a63364972a5659ab1064572a547965310312712480 (packedPaletteRows 10 0x1308174802a01444822221110878604c242a0893030) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b508ba37154675814a65ba365b04768298234a17610321423850 (packedPaletteRows 10 0xb0113802aa044d009a441320298814c10920613012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa7089247a593642461a80763592814368a9463756510127318420,
    color 0x932a68775a83768915aa402641759298712693575604516012340,
    color 0x320563a94177982683180957546a7863948795265a10412624310,
    color 0x58a732693641954a3978767619a210a7884715626504935012430,
    color 0x768462a5987a34453084274a981375a8625a17939010162312540,
    color 0x9a2732a83549a16981957278295540687468371a6504361013420,
    color 0x6a24856537969247150973379480874364679328a310215825610,
    color 0x685303428106291649a57882764458973a1579860673021415320,
    color 0x41a0557a89a4128460872a26735894605746a8156532361013420,
    color 0x830273a79498259a47056867895a4850698563715616321013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_1344 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 1344] treecertify1044_1344 (by decide +kernel)

private def treecertify1044_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x42869074272b3305a9195bb8a685a67a95b93b585631741012340, (packedPaletteRows 14 0x1310098081a1015020a804d28069011c50022201104864053021d6014940)) [(0x365870294483a10469ba53a75629758987a789a55641231012430, (packedPaletteRows 22 0xf010d4801a205d081a810d40289105c4802220110478215c0c2da016c80b6205b02096014a80b4a05a422d1816848)), (0x01437652828744390578938736b93a69468a65975612512012430, (packedPaletteRows 17 0x178081a040d009a6015202b8844c212e0909042b6805320298816b00a5405a501521148c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13594209aa7b284357814458989a71b9b738956032175012340, exclude, exclude, color 0x034437509985861b3176364b8649984759824a7221501215360, color 0x02a67437983bb80a4267ba894b878a793981a56112643023140, color 0x498a963585a373206278907433718a64784655a112512024630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x048734987535906483968b7a925776482697b56121521021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b57a24794923a35b93a180675674a83b87895365602142012340, (packedPaletteRows 16 0xbe000e022e840d4088a013c808222150c0a8214c0c26048ac80560452a02d4408920)) [(0x12a840853a98679434b619b648954b63ab56b9715602152012340, (packedPaletteRows 18 0x701055002a403d102a501120208883c302a120f04838123b200d840ec0835803aa01d4410908)), (0x315b8246579326b98a7843076592a814a5189ab75601237012430, (packedPaletteRows 16 0xbd0056080f010f480b9405c88022205102484234121a085503046803b08158112a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x745ab03734b21896b168406578a257856738556232146012340, color 0x7534897a94678a532649804852943617a82b765101265021340, exclude, color 0x39127634487a82b94b80a3979a86a9b2b497a65102813023410, color 0x41378a6932948a87a630759a9786958262a4956201431014230, exclude, exclude, exclude, color 0x589703342a0586237694785961477618a682468121035451230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369a42079872b4b861b463069893578b409b81495612132012430, (packedPaletteRows 18 0x2b40078806a043500aa6011280a91054809e088f024a6802b2015840aa805510524829208a884)) [(0x3671b2048742a4ba9a834b07599538a9b07b97585612132012430, (packedPaletteRows 18 0xf100d5006a4035101a840d4086a010c8806404f0c08842241112085503086102a88252088884)), (0x08527a893623414ba34185968ab624905877ab465631251012430, (packedPaletteRows 18 0x2b20114087a0154c01a5005202a88454411e205309068423c108e0616c80b6103ac01d5012884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37495728298b4b35185393bb3580b794a914856012172012430, color 0x236a405b97a3794b84207195b9b934064796565113267023410, color 0x5488705473ab94b4329a75897a3981b72b93706121205125340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a329307a6481865b8714b725ab586a547692b840621031512430, (packedPaletteRows 19 0x57002f0115480ba044d009a500712038844c409a121304288182c090d8406c0805803a88012816920)) [(0x4931960173b658249278438b75b5786a97b7485a0612032521430, (packedPaletteRows 23 0x5e021aa0134209a044d0086404d120688834411a204b0c088485c12160895024a68053080d8100b0095100250292414908)), (0x81792435a24330b9769a780765a4925b083735ba5651241012340, (packedPaletteRows 15 0x47002340118081a200d0826500d220990124481a0496c40a6103b02296016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41763a528699a3a638993a43527854672956470021071412630, exclude, exclude, exclude, color 0x2158099b404a8787324b78949752ab95789a356331251021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05678654aa83420239619748b4738178964814933912352027150, (packedPaletteRows 21 0x178080c022d2016840b40879403c809a220d108688154242a1097048b6805308198114b00b5102a48152116904)) [(0x82a43148974b650b96a50761321a7906a84a96345615325023410, (packedPaletteRows 21 0x11a008c1046021e90054202a010cc01e501712078423412260895042b8185c092da00ec20b6043a882d2116904)), (0x714a3ba719a4450692b50671829362046873b6975615325023410, (packedPaletteRows 22 0x1f40179007c043508068113280a9105480ae281711088845c4126121308448214340118410b0085104248292114904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49517b89831a283657a423057662a19a6753657a5601248021340, (packedPaletteRows 22 0x2780098804c045d4026900f4209a015cc00e4057140b8905c442e211710288481410ad9016c40b6102b020d5016a20)) [(0x749b183634b723658a82340765158b995ab658175602142021340, (packedPaletteRows 17 0xfc00bd003e081f01154204a0454882e405512088881c212a061302496404b08298102a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x462a793839545827237160765781b98b8b24656101435014230, color 0x45a26873ab4778539361406578b936b8738b665101245012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x604556735913a4872433b7a48712268ba968b79102103826540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x469a73ab134820b977a26407ab9788b59a3b31855612142021340, (packedPaletteRows 15 0x46011aa00d4806a2035021a8047300a9011c5002220f02456402b080d500aa20)) [(0x0b41573a63982870597234a9b54a93957ab857b35612142021340, (packedPaletteRows 17 0x17c000c0235202e88174088a010ca0264403202788844409a180d0906842540c119010c40)), (0x0946546b17a328305a329775968b939ab75b519a5612142021340, (packedPaletteRows 14 0x2b04018048a0434a02a440d20248901c412e08550304640431011840ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46a1937a9b45539673b240ba982a053aa936b56212146021340, color 0x4788959093460372356a8a68952637816a34907121054214350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa628075b5875736a46334676ab40938575a8483121201412560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b657859137825a349246058a436878a6b5386474912412026710, (packedPaletteRows 15 0x5f000308158080c025d40069013420ba045d008e404f10498183c09298806a80)) [(0x01364345a7b82879582a906bb5a76496307763a45612512023410, (packedPaletteRows 19 0x56202f01034808a100d021a440f20238881c422a181309048425c12220609024b64043100d8108a80)), (0x065a827b531246a3789770a33425897640ab34a11912851082650, (packedPaletteRows 14 0x2b400d4804a2035081a804914028824c21260897042b6405310118106a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06a7b06159a39254532487697541a4726971ab6213103437250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a445279b8261948137a06a59783669875476b485602132012430, (packedPaletteRows 18 0x2b8007880ba4055102a811540289105c302e121708418240c10a2060d024b6105b02155002a20)) [(0x9144a2373b65894b3894067567a8b7859a6a7b965601231012430, (packedPaletteRows 17 0x138081a200d080a6009202b89014420a20510c078224410ae060f024b6402b02095014a20)), (0x8215065849a397b7a362a781b28a43496a81b7480635021415320, (packedPaletteRows 16 0x7c105e021aa0054809a202ca01a220d1086881242426090304278124b20255014a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a12b9653a812582734576978a5b8a1a987606201036514230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a97824275b10ba44390567a5736840a56b45675612132012430, (packedPaletteRows 15 0x1e201e601328099013c412e20510841824441106085102486804b20258812c08)) [(0x385b40a7a429197866b306579732528b70a7645a5612136012430, (packedPaletteRows 18 0xf10095008a404508228111402a9405c80922809120988424412a120304818215340119012c40)), (0x2458073a7896631941a5b8a339827a045879726a5641251012430, (packedPaletteRows 16 0x2c4056011a880940279404480822801110784834121a0897030b6805b202d880ac08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3897546b84a7202180167a1736407589b58a465162352023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36792ab743741081b4a90576a85368046b5ba4655621231012430, (packedPaletteRows 12 0x3c104c808a211110428813c121e088f04288124b101d840ac08)) [(0x574960a835081341925bb47a268198256a3a6b954a13024326510, (packedPaletteRows 16 0x7e003d401e880f4207a043d009a601520268885c2422108303088125b10118416c08)), (0x794b301915627b485324087ba96734856072b7695631251021430, (packedPaletteRows 11 0x5602269011420aa0444880e2215108a8245340298814c20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4907097b453a38195516781b27a785942a84bba123203532410, exclude, exclude, exclude, exclude, color 0x0b6a748892189442790183916778a6094793a65132362023410, color 0x03546737b7181368964a5849b698054724b83b9521291012760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487635b534a017893a14067528695190a4b74ba65621237012430, (packedPaletteRows 16 0xbc40561022a0174808a1045009a500d22038845c302e121504898185b101d8416c08)) [(0x09583223457165b18b69b06369873478905a71685642192012430, (packedPaletteRows 14 0xea01340289405480ae2215102786024112a08490243640531029840ac08)), (0x085b19a41632475687a49a7329a564708957698a5631281021430, (packedPaletteRows 18 0x2b10018403a2045022e5017220790134480e1813090a8421c121a060d024b6405b102d8414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x074a9931585b3247a353b78b938a8a02287a456121594041230, exclude, exclude, exclude, color 0x5172872638258a46267a5a496793a8674375a06301041541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2ba540683872641959781307658ab19540a75b285631237012430, (packedPaletteRows 14 0x2b4009500ba404d0812601528099105480922409102682434111a0853030)) [(0x2b1580a43482a87954719307657b169570a9472b5631238012430, (packedPaletteRows 13 0x15840ba405d08268051120888834412220550c0a82434112a0849024)), (0x1a48608a852b0769439b14b795258942a58749b15632136012430, (packedPaletteRows 9 0x15440aa103d009e404712068883440a21201044))] [exclude, exclude, exclude, exclude, exclude, color 0x08435a4979a7830429573983a3164798a786565121625021430, exclude, exclude, exclude, exclude, color 0x0863b35316852467251b49043b7685094b273a4178214028610, exclude, exclude, color 0x9804016154ba682753445767945376986b587a8321021721340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1928374ab4a7497066180657a52b18052a9765985632136012430, (packedPaletteRows 12 0xbc40560226901340829805ca00e21170c0b8484421120889042)) [(0x09b82547637a1680b86aa64b5463247b8a3739843912031217860, (packedPaletteRows 11 0x68026a0134809a202d022e404512028822c12060849024)), (0x0ba88541136726375759609394ab1573a0435ba94912842028510, (packedPaletteRows 11 0x56802e90054409a0454880e404d1108884444086120d030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x073650a639b728293491584569984a3ba348559112602826310, exclude, exclude, exclude, exclude, color 0x087a3242b85453673b57b3868b7991048768b56142512012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a752379b824086379149076896a760b9a848a695642132012430, (packedPaletteRows 8 0xbc400e022a9007420b9403c80ae1817090)) [(0x4b7b2a79a293104851a39b8739a56076584652475631251012430, (packedPaletteRows 16 0x4d0046080300974808a105d021a804f28089103480a22405108a86054242a1093030)), (0x2187937a3892605b5a140579793b1a06497459275641235012430, (packedPaletteRows 14 0x2f0405808ac025d08226011220490134302a108d048a8223410ae0617024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a74568362690a53ab7b1986429898a736189378912051321750, (packedPaletteRows 13 0x1a004a802d0812601520248a0244812220910448811c240a0893024)) [(0x0a972536b556804137486b8934b1778963585b494912412072510, (packedPaletteRows 11 0x6010aa015440aa1055022a805328089015c302e108d030)), (0x672910a43582574579a89673a3496085634b86394a14201321870, (packedPaletteRows 12 0x5c103d022e804522029010c440620510c0984854122e084b030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x095174ab3287394326ba079456395a0773b6565162142021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a5423a8968b057461807651b569b0541984b9a5631238012430, (packedPaletteRows 13 0x58807c1016021e840340849803c88122817104b84234111a084f024)) [(0x02b81532178479a45932678a798a5a709689a4835631421041320, (packedPaletteRows 12 0xbd0006102b0085408b9805ca02e4413202688834240e108d030)), (0x487a14317995608a94260765b79522094a76a5875632136021430, (packedPaletteRows 11 0x26102f01114208a040cc02a240310818815c12260855030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247a3493645b51a9601579615a80a472a259665173623023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0255a61478396948059a4378a5387a165474689aa712032126430,
    color 0x0192743687249a6893854a065a3279475068a6546531251012430,
    color 0x8935120a36427a76537485783646893057a89564a912142012530,
    color 0x213a74a623689079a54983057698471905a7a3856581246012340,
    color 0x238754a6994230576839a260759a8073581a78535611426014320,
    color 0x06a89378457a12569931627065a49588a07425975621431014230,
    color 0x76448108a517927382a39468a35960976a58a2545631251021430,
    color 0x72184538aa97074a84160157396759608a5453986512362023410,
    color 0x036718a55394a520829483946a4a896846a955646712132021530,
    color 0x2398405248a715792976a307657314aa901a29865661435014230,
    color 0x8342379696a1a9507428750856a7870a369568326511245021340,
    color 0xa13729838496274633568a799857a60458747a595601251021430,
    color 0x09643837894a21a074283a197a198574396a79646512862023410,
    color 0x92780389364a819153724576a26457465a8594766a01021514320,
    color 0x183740252496697a3384170675a56917a3806a855692142012340,
    color 0x325aa09657a3891342689784648277849634385a0611025415320,
    color 0x5a7a063834709454267169759817a245618324a68911023523470,
    color 0x239a36a725168739516845675842a74a8938a4956001021714320,
    color 0xa328304572841579a491a6076587a2694a5077845661231012430,
    color 0x256440a9392897835836720765a81186709a93565671425014320,
    color 0x27388092435a6a857463546795a7406a93573569a911201412380,
    color 0x27a884634a59093638720765792583508a9934a65611421014320,
    color 0x95a45063366291486329387527a45087534749a84a11201827960,
    color 0x436793a29890863785420576257843a057986a755611421041320,
    color 0x8392382aa7481460549157692a7596849782a4595601531012430,
    color 0x20570591a45939867487a367856457386a9936a48a12102421350,
    color 0x479089162485683075825796769a2a35697367450512014234810,
    color 0x496a2384a428a691839570363157885964a961a75602152012430,
    color 0x8647a019a305729639a49548243687835a2548733912061281760,
    color 0x32874995a419873a613245672a7656437a879a865801021614320,
    color 0x130a58394670a48956436758a8796846a97487255621231012430,
    color 0x478036936aa81753495a0276157967948016a9545621532012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2066 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2066] treecertify1044_2066 (by decide +kernel)

private def treecertify1044_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x245870483983b695a37a610a78b9a27a760716b55631245012340, (packedPaletteRows 17 0x5a002c405e0212900d4404a10250226501120298484c211a090ac80a6045aa0292208908)) [(0x08524382b93b77405a9654968b17648b726618955621315013240, (packedPaletteRows 22 0x3020f4408a101cc0265005220a8901c420e20530c048484c212e0889030a68053201d8114b0035405244292114890)), (0x5a908643b36452657857113086472a8b8a0986727012743123540, (packedPaletteRows 18 0x2b8015440aa105500a6404d10868824c40861217084b8224c04a5a012c8096045ac0292116890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2157a049368a284b94b86305bab689a40a7842565631215012430, (packedPaletteRows 17 0x34081a013cc01a500f22068601c241a1091044a8211c0c25a00ac8076014a809d2050890)) [(0x0a213485627346798b6723905879a839a958b7465614125013420, (packedPaletteRows 19 0x570012a015480aa105500864403202b89034301a089703038095b402d9010b00a5401a80ad220e890)), (0x345b90427279a87b5ab4990ab2613784a18a35475621315013420, (packedPaletteRows 16 0xbd001e2022880d40829405c8082280d10808824430260250c02a5404280a92216890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02168463893b948a475b37016ba5a9605ba6856132521021430, exclude, exclude, color 0x71598246893406a549b80b6289a06b647258956331215012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035a4189364b49b07b78a8b927a48975a721953a5613251021340, (packedPaletteRows 13 0x15a003a4034a01e404d0c0684214121e0250d00b6202b02094050902)) [(0x083244817a533940797a669bb7952736a1269a875615251021340, (packedPaletteRows 19 0x5e022290114208a04148812240911048845c120e0856d00b62053020d8050b00b5015a50212114902)), (0x0a437259b9647134b658740b19ba68650b8213965623152012340, (packedPaletteRows 21 0x15c00bc0155201e8815420aa011ca01a4411104786044211e090f0447821240c118110c02b5803a8095210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x027a85946359340b486ab63396858b764ab8956112521021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09685125a473085a78a2b64792863a1324a6879312451041350, exclude, exclude, exclude, exclude, exclude, color 0x07a8627a5b520435645879435747b82387a146911263103a250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084634859b7a7909a1729a58a7638169a35b81675612345023140, (packedPaletteRows 16 0xc08560222900d28069102448122117090b8423c110a0248c08b6015ac0292216908)) [(0x023943841795b80a6b949ab787b541ba7651a7935612523023140, (packedPaletteRows 17 0x18107a4055080a8105402794034809a20490906821240c1a024ec0885805280a12210902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x429b50784048b519a763486945175635b817960312023723140, reject 0, exclude, exclude, exclude, color 0x30912408354a65716967ab4b31ab379a5b743b4215209723510, exclude, exclude, exclude, color 0x023b48479754907a1939ab467b5aa7a5193b756112523023140, exclude, color 0x01324891475820a69596865b797496974865256312573023410, exclude, color 0x4635064879a581b53578a982a7a96427831641a012021723650, exclude, exclude, exclude, color 0x01438739b6b5958689b54276347069a52917656412325023140, exclude, exclude, exclude, color 0x03b438414a8781a9690b427854ab601529ab356912523023140, exclude, color 0x3754096370857b818b34aa8564175625a1876ba412023623140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52439a90831440ab793871785bb873975a86875a0612021521430, (packedPaletteRows 15 0x2e020a8105402a9803480922815120a884241112085303068095b20298812a80)) [(0x5b44936017836079a938ba386728a737ab882a4b0612021521430, (packedPaletteRows 20 0xbe002e2017080b8105c040d202e8813420ba0424c0125009220184834121a088d0429818232029810ea80))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x43b200253989748a58747694b891366567928b8112034671230, exclude, color 0x029573493aba78481b8b07a98b547a80a385965112523023140, color 0x243a5688714705433b7919368982b65868ba556014721021430, exclude, color 0x0934a681586741036435891b72455746279858931202152b630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54790178340a7b97bab39a528b53ab958249706312021521430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61927038a37640592b896342878b75746756b4899812013453610, (packedPaletteRows 17 0x158801a400d0802601528029015c482a1815090a84224122e06070129640531029804aa02)) [(0x023a7354147878905943649a656a48796b5619375612125021340, (packedPaletteRows 16 0xad0006042f00454082a0154a026441520238825c409e0917042b8091b20218816a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x02473a98173a854b87b54905a9bab8b5a137856312125021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x91604566a9583702a31881bb8a574635a89b770212093235610, exclude, color 0x6244035a95278339a47896217a5746951764a8a021013615420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04a8516894b10369b4896ba9a557462a54893b3312023628410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a8364b95ba389041853a3bb15862a8b4b165a85694619012430, (packedPaletteRows 18 0x1f800f5007a401d101e840f4087a0124809a240510428421c122a0604c8026041300895004a02)) [(0x037897649a23634051a79a73b5139258a41b2a865624916012430, (packedPaletteRows 15 0x46802f011130089103c501e210f104788134302e090ec4056043b00a95012a02)), (0x0658b34a9a3271b041756a6bb327a28b547a1b655624136012430, (packedPaletteRows 17 0x11a009c404d2022501122049011c481e181309098423c112a060ac8086202b0221804ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09732a69295482a64757528a13a76b079481a3595641315013420, (packedPaletteRows 17 0x18108a204d08268107280691054412e10910488822340c1e0256c80a6043b00ad5010a02)) [(0x3150484929ab4357b53ab279b697a5647972a5b46a01012712530, (packedPaletteRows 21 0x7a002c401e040f01115001a040d00a260111208888444222209110248244c10aa0610c8066041300a15010a02)), (0x81467259a3944ab3b8609357726839a87b5724985601215012430, (packedPaletteRows 17 0x11c00ac405e008e84034081a0134a00e440d20278845c40aa1209044b8091b200d5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x465b32792748908a3817b1805979a4b0897a96575613245012340, (packedPaletteRows 12 0x3a8035201a880d4206a041cc00a5007102a8092b402d9014c08)) [(0x03864359294897685b9761507884721a73071a365621245012340, (packedPaletteRows 13 0x742069405c8812241508498244c11260857030b6805320298814c08)), (0x42b9023b6543307ab1954a95277a561b9a68a79b5613142012340, (packedPaletteRows 15 0x26021a90054026940044402209110268481c10aa0611012868043201d8810c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02974a31548789a7586309284572957b31ba556121a43023140, exclude, exclude, color 0x097b85a793883a454b73a574842b30a92897b56112125021340, exclude, exclude, color 0x02566309347816875937854749155b89a657919412023823640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8709076834163452a4954367418596a72a391278ba25103518240, (packedPaletteRows 10 0xa840f408a90104412a084b012b6805b102d8112c02)) [(0x0176450a599638b8ab738675a4627b98a238715b7921203532160, (packedPaletteRows 17 0x158084a800d20068809300691024501224091104882244096109304898211c0c2da008c08)), (0x02673548974710868b9b873554b6aa1b91394a568912023523170, (packedPaletteRows 14 0x2f02075002a0415009a441711048604c242a1089044b80933102d8106c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x067883479435aba46b950484b7b760392a58656112125021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034465a5828a704b97a78935126739876271645a5631215012430, (packedPaletteRows 17 0x1810aa401d082a5009220689034440a205308488244c11220857030b64053102d8116c02)) [(0xb344a52589796b46984089b512763986a8a1b2565631215012430, (packedPaletteRows 19 0x5f001f0801810bc0455400e90074202940348812404f140a89004442a210f0c078223c109d8108c02)), (0x081439a3791847695a879056b7365658a25a74915624231012430, (packedPaletteRows 14 0x2b1001840bc04450222804928038905c422a121704878185b202d8814c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1948337697015867ab296a5485762aa52693156023841012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a75452898a2863870951476239609814a7656621415014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a9458772a610938968a6a0912759a0657b32685613251012340, (packedPaletteRows 14 0x1320118084a801d2012601520248a02448122209108b8813c242e0857012)) [(0x02ab9837164363905754b3418647b5856748947bb512021621930, (packedPaletteRows 13 0x1a009c803d080a8115300a9405488224053120988234121a0847030)), (0x45082397a73516804946575b213976b8469b48266012031217830, (packedPaletteRows 15 0x5620130209808aa402d1016811528099105c808a21150c0a848442126060f012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04822453a8b737a94b8979503a18b7a906914b575631215012430, (packedPaletteRows 11 0x562012840d402a9405c881a404510828813410ae060d012)) [(0x4127903883b968754764b39675b23045ba24579b5651216012430, (packedPaletteRows 17 0x158029a804520068045280a9014c48262113104a8813430221211084082234108e0615012)), (0x09824326ab3579b04183a3a92b6832b8ab14a5685654619012430, (packedPaletteRows 14 0x23400f8400c084d201e88034209a0124c02e404f14078603c121e088f042))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0293483a8265674ba85a907137825763015479a35614521013420, (packedPaletteRows 12 0xac08150812601328099105c48221811090884234121a0857030)) [(0x0164384b7369895295649087b78549720a5b82735621513013240, (packedPaletteRows 16 0xbc0456008ea00f4801a040d009e50052206901544092121704888225410920615012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36747482893827456990647a9b5459152936b56012351013240, color 0x0478ab3971629a359864087b27a738897a4b256132914024310, color 0x038a75375269084a783a5641b356471275a46a8261012412730, exclude, color 0x07a282bb437a2b851902a475a8875095a347856313451014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0247158358a630486b4689a3b49789ab173a96b43912726027180, (packedPaletteRows 15 0x56100302178082a04150086600b28018905c4206204b0c058482c212a0913044)) [(0x95451048362763479aba475882b590675b6329816813201721340, (packedPaletteRows 13 0x13a009c085e009684114085a011ca0124417202a88854242e0855012)), (0x09877569a61640868a358a47b4283417a23a14793912325025160, (packedPaletteRows 12 0xc085e021ea0134409a104d0222404f10858485c121a060b012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79b430253703798a4954ab9319ba457468b1a4526021012512730, (packedPaletteRows 10 0x1f00554208a011cc02e501722089011c42222051012)) [(0x43230779a4b7643a9b660357927ba8a60184a2595651215012430, (packedPaletteRows 15 0x5e102e88074203a040d008a501310888825c301e109304888225c10aa060d012)), (0x09813a234b48506b89579856a76916b8715b46925624132012430, (packedPaletteRows 13 0x1810ac044d202a811120248a01c481e2207108784854121e060f012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x0a79a438229347840558659a826736a8914965a85631215012430,
    color 0x859740a3223496a4848579087a37195a56927a656511238012430,
    color 0x456a720967348a15938941985798a76368231a766501245012340,
    color 0x0a84325973428948a97a4670582637a908a596715611325013420,
    color 0x54687307649a035987398a8236128a7569a154276921014214530,
    color 0x8433490177a809786a965a48762a4539a218a6396512621021340,
    color 0x4389a51a7794048a689063812916570a983254796512523023410,
    color 0x081487a55937a39487539360189a237286024a596514721021430,
    color 0x0639497827437853aa9653a057128a980851a2495641215012430,
    color 0x04197453a9387298682562807968a57103a769516513642021340,
    color 0x032947a3758a43609645896a8619556471a56487a821012712430,
    color 0x6508393a75912467845984a647829a0353a795120112106263540,
    color 0x325404a8879624173a996758a8736564719675826a01032125430,
    color 0x431980575648076a37954986212a79112982839765a3a46012340,
    color 0x07125386369447a0839892a52a5719a75a8254616514638012430,
    color 0x079458073562a14482335467a74699a7826139788a11205625140,
    color 0x074785938489a35a9843a075123a649a065197485621215012430,
    color 0x69255068a1533821487a247921728399a87374560a14301476520,
    color 0x497a2349a85467803938a30597279087a857264a5611215012430,
    color 0x0446380a65988a762542157673695a74997532485912301213460,
    color 0x07a6945749323a71a38380655a1368650716425a6522419014230,
    color 0x548a609736325149a5878a54267580379a7824634911204327150,
    color 0x069854a395248014a78791621a496564782567946731032125830,
    color 0x9a24406985370918274a357261368a4654726754a812031516930,
    color 0x48250718795a30a4896435a93826965478439a27a312013725410,
    color 0x739a286434576945aa967385821a3406715a29865601215012430,
    color 0x41987326a2349488635350716a7931a9729a781656048a2012430,
    color 0x86a534074692a6342982a956695a8057478941535013102321460,
    color 0xa2419a25399346816833786a6987185a078564a25604152012430,
    color 0x328943a562705a449750879a2476190786a892355613165012340,
    color 0x824379a934704683a6805a6128659602a975a2185614931012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2084 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2084] treecertify1044_2084 (by decide +kernel)

private def treecertify1044_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8097b4073632a2657b51a964154283a8b47a34b75412109813b20, (packedPaletteRows 13 0xfa006c405d082a804d28048904c4426120d08498093b40259000904)) [(0x08237b374684a1a252b597a2a958745079891b565641381013420, (packedPaletteRows 19 0x5e402b010d4808a011ca00a4407202b8a05c442e21171046860342112048f012260452a00d2116884)), (0x07214956b2843394a65a7ba789a37470589ab7295613152012430, (packedPaletteRows 13 0x74408a044cc006441110828482409219014c08b58042a0152116884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x0837245b937a47a81982a8bb9574805792a3756214153013240, color 0x81574302b43729aba495b8978909754b9b34756212351013420, exclude, exclude, exclude, color 0x6397356898ba0546812ab072b89350718945641124214027530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43579638422657179ab8676248607548854399b012103813520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b594a8633942839741650787a9b6146761872495603215012430, (packedPaletteRows 24 0xbe0016022aa017480ba205d081e8117402a9804c882a2815120088854412a205104868092b2029810ac0285805aa01d4050908)) [(0x2149549838a34b657628b076a3b283ab478ab6435601526013420, (packedPaletteRows 18 0xb100f8021a200d0206805328099103c808222110908842541225a00ec0855402a80a52112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x318820a4b243998b6b4976a9b63aa5689a62856401231012430, exclude, exclude, exclude, color 0x73294036187a8a8459a7526185456a59a846365101923023410, exclude, exclude, color 0x3277a435a84b0187b9364059b697326258b3756151624024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3256780a249789146b496072a837495b818935765621351013420, (packedPaletteRows 17 0x78802a1024a02e4411140b89044441e0494d00b6405b00ad6014a80a50102412d2054884)) [(0x024b74382a85689b21b96703967659b0839715485612153013420, (packedPaletteRows 23 0x5e802b10154802a041d00926015280b90124481220950c0784854211a0886d0046405300a9600ea80a5015241292056884)), (0x024b7839a49a8a8b71b97703652954b0838715495612153013420, (packedPaletteRows 15 0x5e800a90054406a041d00925017202888834422608950423680532029600a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x041346758937a534298a7015a99745068627965123261021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53978a2b968a65a6173577b946287919783b660012103213450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b9a137474ba4209b385498391a8567425978b16812032521730, (packedPaletteRows 15 0x6802a880330099105c482a180b044a8215c0912024ed006620330219804ca02)) [(0x297a91b43834386094576076b5192784b64825715613256021430, (packedPaletteRows 19 0x56802684174089a010cc0225015220a90144240e0914d00a6203b02298056b0095010250292114902)), (0x7a321902b3474978589a6076b86316a0b14895a25625135012430, (packedPaletteRows 18 0x2b800f8087c0155202a811122048a04c44262113104b8242411220496c40b6015ac0114048902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2857a763a949430667840873815249759428656113256021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x072863ba41540646a75a97425364a5a31628439821371012670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314a789065632546a1597aba91808a9674b253767512302823410, (packedPaletteRows 17 0x78080c025d0212405112088885c4222204b09058425c12260240d00b60132c02d4052902)) [(0x74684530a6a5254b9611673a1b808746aab239759012302723410, (packedPaletteRows 19 0x2e401f01094204a0144c022501122089012c4816210b104a8215c092a024cc0866012280a12092902)), (0x410563579a47254791886bb361897086b6823a750b12302823710, (packedPaletteRows 18 0x1340098084c022600aa901740859402c882e211509098425c12260894c0895802a42152094902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258790786a31836945bb72a6a5687b1365b8706341021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014377a6b57448309a6958916293a294a6798a575613521021430, (packedPaletteRows 15 0x5e2003009748039403c5022220f108b86044242e108904228125b1009810aa80)) [(0x024a843739a595ba476b5107b316767b10a8742a5612532021430, (packedPaletteRows 15 0x56802f01134408a014c5012240910468424c121a089104288094b202d8810a80)), (0x01587a9073a6268b567a345134b29b862a99654b5912031281630, (packedPaletteRows 16 0xc205e010e8111220890124442a210f0c048483c210a085702498091b20118116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0158073a4268a54753941a469387524a5439a39612301281560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34875839a29614765964a057b952864a527a84965601231012430, (packedPaletteRows 20 0x3c401e02068817408798054a01e4405202889044442e2115090b8240c10a60490c80b620530089500aa02)) [(0x3295aa3975a8845799746b261765a631a428716a0601402142350, (packedPaletteRows 19 0x1e800f08078022a402c8822281711078483c2122091104498125c04ad9016c4096044300a15016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3629441b845759ab7503a25a768ba47936a4556101723023410, color 0x49156347853238593498091a927684a77a24865102671021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x395ba70314b82638a675b5a746580437aa72164b0b12102421350, (packedPaletteRows 18 0x2780118043c014d402690134409a104d0226804f30069102c4416120d02456404300a1500ea02)) [(0x720b3367a63194a5b5ba46a545685b4371a7582b0b12102421360, (packedPaletteRows 18 0x1f100f8408c024d1026280712038814c3022109304888224c10a20490c8086204b00995006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa933475794125a9345765466877a63162834780012102621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51038297675247b985486a79658b4086aa23681b0631201412350, (packedPaletteRows 14 0x2f0095802aa011ca00e441520228845c412a20490c048242410a60494c08)) [(0x28538a079732b156ba459b4975a70ba4314ab2970631201412350, (packedPaletteRows 20 0x2c0445402290114406a10450222805328069101c809a241511098425c121e088d02496045300a15010a02)), (0x21853a78492663b3a7995a8a9247543a8b4593860601021415320, (packedPaletteRows 15 0x3e012f00434401a0154c0165017202a88124241e108d04868225c04a19016c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38b74a352798986046598076a9721109b57b16755621236012430, (packedPaletteRows 16 0x4c801e200f01095008a04450092600912048822440aa0913042b80953402d8816c08)) [(0x415920358347ab869b7a9076386a5698b757b4155621231012430, (packedPaletteRows 13 0x98404c025510225017220b89014422a1811090a82254109a048ac80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x3259708589aa97b6836a01767135a905ba62556112632021430, exclude, exclude, exclude, exclude, exclude, color 0x0b6a726538b25a491593434951980a6463ab949812132018650, exclude, color 0x24b75898732079a6840b531925190b479178656643216012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017625498696834b238409745a2587b09a3976183921351017620, (packedPaletteRows 16 0xac015d082a804d220a9015c480a220b08498245410960489012b68053102d8116c02)) [(0x017b8523962640548596a774a635874a6a35641b3921381017520, (packedPaletteRows 16 0xc025600a6901730049105480a2211110298604c24261085048b6805b1029810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0xa658467a349b351a58207b4851726b9126ba558023143012640, exclude, exclude, exclude, exclude, exclude, color 0x0b6250467a713814384a5842158a2553a76b839712306826710, exclude, exclude, exclude, color 0x026954a638578a72709a4792473a09b3187a439121831086520, exclude, exclude, exclude, exclude, color 0x8696095a2023a9346278654647351854a178929131042815360, exclude, color 0x08b1596a3745315b60894ba1863b0a53648ab49212432028510, exclude, color 0x0766a7a95416598ba8bb48921809a6436578989221507157620, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x607a3973481934558b64569467885097a2b19867b021201512340, (packedPaletteRows 10 0x1b008f280a9011c480e2087102a6405310298114c02)) [(0x3746a82837901548546076b563a49057a17a94655621231012430, (packedPaletteRows 14 0x2f01134407a103d02224413140a8885c4226181304888125b202d8814c02)), (0x024b46a582985061b957898192a6974b837189455632315013420, (packedPaletteRows 11 0x56200300954802a2054a02e40491207848542106048ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x354b89263a98049a53067a815b40a85b7684565121239012430, color 0x4827253894046b97b8076651979074a76148556131328013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6995823580427973468943742841376956437a8102015715620, exclude, exclude, exclude, exclude, color 0x642823a57184a687456b874a30a7b5158623779031201512340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49b220a3378aa874581450796139b19840778b9a5653215012430, (packedPaletteRows 12 0xbd00561026840d408b9405c881e404510828811c301a0915044)) [(0x0a974561835a264797938107b479368a105563a93912352021670, (packedPaletteRows 18 0x2f01114802a2055082a81093008940244812221710848822440a2181109068425c120a084d024))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b2652b736a8025a3447b847a31704a6a734539612315417620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa489b823613805b9360579b4a6308a756a39856251621014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b47a07b743238a5689a6095937194807658924a5613215012430, (packedPaletteRows 14 0x2b2017480ba205d081a8049220690144482a211510478484c1206048d012)) [(0x24a460783782185947a9305992789a504b5174685631231012430, (packedPaletteRows 15 0x56800b004d500ba0134c02a5015202689034441a210d104b8815c109e0497012)), (0x3979247ba7b340a96b64a06915b8a04596b4a3175621326013420, (packedPaletteRows 9 0x118049a013c880a2411104a8484421220891024))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x645b83794835b237658b5a68132678276893470012014214350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7183294a3b96604b64807298b37406785a47b5165621351013420, (packedPaletteRows 12 0x7d005600aa8045300894044808a240510868245410ae0495012)) [(0x742983646a73104956b072a5926b0957434175865621351013420, (packedPaletteRows 14 0x23200f808bc0245402a811130029104448222211108888234212a0917044)), (0x8ba794623ba610748ba072237866058477a143865621351013420, (packedPaletteRows 15 0x46802720135004a105d022e805330039404c5026241311098844c4126204d024))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9743609736826b4ba2318727ba9084537a43b1795b16201821360, (packedPaletteRows 11 0x4e80270095802491054809a21110c088244410ae0495012)) [(0x45871605366293496a7b87ab7410ab574253ba847913203425610, (packedPaletteRows 14 0x2340018045a040cc022501122029010c48062217090a82434111a0853024)), (0x24631b093575984ab238a79784a085637593a72bb014201721540, (packedPaletteRows 12 0x6d0016022a840b402698034881a404311018811c242a0491012))] [reject 0, reject 0, exclude, exclude, exclude, color 0x0587256a6169389428a0574892870663154a739421341017620, exclude, exclude, exclude, color 0x0697683852540a15b9a4674b1684b64326795b9512912027810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x895249334a6554a8407a18b31056896358a92b9026312612540, color 0x0b763a225a8b438a9135482338049713b547a89712541051720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3b742a69897049468067b385110986a67183a55621327013420, (packedPaletteRows 9 0x118404c022600a6841540839403c482e2117048)) [(0x365790843910836496778b29754ab6573b5134960621021415320, (packedPaletteRows 15 0x46202b008d408ba0144a02e405311098825c409e1211084a8225c1092048f012)), (0x08b498354948a36165a602a1359796b0427164595623512012430, (packedPaletteRows 15 0x5e802b01114808a10450222805730039405c882e405312078823c211e0883024))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x0268743a63294857a94a27055a896a45608973866511321013420,
    color 0x2844530a6a832974576a807663958a94597182655611237012430,
    color 0x482382a47936a0598a9460575787904a867a13485611326013420,
    color 0x759a23408379153a4685749a28657069a9a162870681201412350,
    color 0x3928a05739561869a7392827a6454a376a6154396041021415320,
    color 0x428735091935a68a4860a63217597340286a94736511526023410,
    color 0x03178694495a832a65738a519a8752708494a6786512691021430,
    color 0x830275984379195365864a75926a8a84374132a60661201412350,
    color 0x2377694853a108179a835407a959038a78425a366511524024310,
    color 0x437683a5894210987a57462586a9a753872139655601241012340,
    color 0x46798503263a59a6145879a35983087267a812430112104243650,
    color 0x013526048a935846479457247899875637958216a731201612340,
    color 0x46953052234817a8598a40768a769a8970521a655671241012340,
    color 0x0913a429276a76a85875098a352183405395764a6542716013420,
    color 0x076754a935891044257a8768913253678324a6599a11024326510,
    color 0x0874205a621634969a84577849a9563872318756a931201512340,
    color 0xa087095235794267829566829324a56a498463577811301413520,
    color 0x30920837246387169a8455479a57698a315782366a41201512340,
    color 0x0378458937a2249a8a66399a726a90478816475a5612513013420,
    color 0x249aa0638756893637408a4572673590839827a55611241012340,
    color 0x5889a047352751447a863772a6904963536925849a11201326870,
    color 0x3a89429854164a757a845627895657a89a2156977001201612340,
    color 0x05789086637526478a9455493461587a4362a3964912102321850,
    color 0x73879245a5961460748932a83a269728a691a8575601531012430,
    color 0x2068078a46a13a9587693869546a39748943712a5912102421360,
    color 0x78273948639a264a64782792a511405784513a965601356013420,
    color 0x2057347a3672a64a51985745981680534968315a0913102428670,
    color 0x633920529810836a7649a428a948453794a156980671021415320,
    color 0x15908aa2484867963740378792379650824795165631251012430,
    color 0x72047827a51865948a96a8a59378064a59a562475631231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2096] treecertify1044_2096 (by decide +kernel)

private def treecertify1044_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x019a34b72657340876385873912589656749248ab821051612430, (packedPaletteRows 16 0xd0026402a6015280a9104c808e180d09038245340258414c08b58052482d2214908)) [(0x0899a37586b5b60418372754a943a925674274aba421031215830, (packedPaletteRows 18 0x340114808a200d0812811140269404c80ae280d090b8245c11060605012b58032882d240e908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37b50798a5343096a17296324b965a2a7946508112014245730, color 0x95027596463378913284683b7843724678924a6021105415930, color 0x06847a4383aa78b7358694062b242b0a3ab7856152156021340, color 0x018694757584309a76325612398656748279496321021415730, color 0x03a65973451296742a820a79748a7a05a875356131642023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a4930a970648658a974561367a556749428ab0221031512830, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02698754a583638713a69b67347b5870495a97234921142012860, (packedPaletteRows 16 0x5a402ca0064407108686034122e0611024a8092b4029840cc08558042880d2416908)) [(0x01687453b7892504534a6a71349a7982567ba5866921031218530, (packedPaletteRows 16 0xd003d202e80493004888244112204504898224c092e0256c2066045ac0294414908)), (0x07637254aa3669351358bb8694a6b5807a4825934921142012560, (packedPaletteRows 11 0x3d401e880f4207a043d00864417012a6043ac01d4416920))] [color 0x82465437b6405b737915196731a99564a792556021b32012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x01a7234987664089834b871a3627b697289a656491231012430, exclude, exclude, exclude, exclude, exclude, color 0x087a864353421972a97583967a430a869578a65114962023410, color 0x065576244a3359341aab71475a3807452ba35b9721162012360, color 0x48736b17a4b963738a247062ab980983a73a556112246021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2759aa3b38a50476631741952a872954985b98275601631012430, (packedPaletteRows 15 0x16801e9011408ba0134882a280d1208884544092109701286405b082d8108a80)) [(0x915a7326847204766b894b259178b95458729b8a5601631012430, (packedPaletteRows 13 0x15a003a8054c022501522038905c440e211109036401b080d8108a80)), (0x91572324a7890476643598a521b89654587276895601631012430, (packedPaletteRows 13 0x17808aa405d022a5007108a86024212e0911030b6401b082d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x3247b49397567b2891461504768b543ba387b56021691013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x829b349957203764713612589b48257b85ba756601641012340, exclude, exclude, exclude, exclude, exclude, color 0x78a287b2b58539a3544157695ba73487ba7380a104201412350, color 0x923803a23877a1a64b802b37ba63a6b767b8a56441162012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0153896a83455a86243957639ab79470138a97416912246021850, (packedPaletteRows 14 0x30211480ba0414880e404f11098823c2416090f030b6405b082d5016a20)) [(0x0753868514379a48b31495609282327350849a78a912419025710, (packedPaletteRows 16 0xbc1035401e880f42069805c880e404d140689034411a2057030b8122c04ad9016a80)), (0x035168476329a6342498b975b3478580796b85947921123015620, (packedPaletteRows 15 0x6042a880740219105c80aa2811110a8602c212a091504456405308295008a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa28b610430685839a4493765a3729641976a8b6171028427130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317692ba745b047685a439a1ba365425987a954b5601631012430, (packedPaletteRows 20 0x3c4046082f01055008a1014c01e500d220690144480a210510278485c1202089103086403b02215012a20)) [(0x2938a6593b85047618a64725b9735452987a2b895601631012430, (packedPaletteRows 18 0xb40058084c024d10068417408688434409e1209084b824041106060f012b6401b081d8108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0264530aa79565796496263874a954717439a84112302123560, exclude, color 0x2a89a2639b80476146538abb3785058a6549256451132012430, exclude, exclude, color 0x758a02623683b391b81a482ba694358aba37606451021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0846537943a171b99282908ab794818670bab3875612342023140, (packedPaletteRows 9 0x17808694034881a4047108a8814c0929900aa80)) [(0x074b538943b8816a92a29a5b67a491809b6a91b85612342023140, (packedPaletteRows 16 0xbd0006041ea00f4807a203d081a810f40239801c420e204308488245b20298106a80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x4932534717a8569869a08376975a895a781a556012243023140, exclude, exclude, color 0x024b33587a6716ba6790265b7a48a50b874ba56112352023410, color 0x420a3365a865769b78492861b457846ab49a609112302723510, exclude, color 0x46385b3378b2579a1710a587845a9285b2a8356021741013240, exclude, color 0x074256b431a850969895aa78461896a5931a656312243023140, color 0x623a0829b174657b3a7591465747925a7963bb9012013543210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa70b8b363594452614593487246175701866859b0621203173540, (packedPaletteRows 15 0x57002320158809c0856022b008f40289805ca022241110818183404ada012c80)) [(0x3a898907463b75691455431725748071846694a8b021203123650, (packedPaletteRows 15 0x57002a9015440aa1055021a8051300690144481e180b09028245b40199016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x483920a4652775b7463984b18b747b85a683756021163013240, exclude, color 0x3679801593aa59bba301687758b2a70529ba556128236021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05686593b3724a1387ba7894947a8280495349264921156016270, (packedPaletteRows 15 0x60416900b4085a010c8822404f14078605c242e109503028121c04a98416c08)) [(0x036b45a678523613ba2870a59458a287406a78b66921143018250, (packedPaletteRows 13 0x95003a404d020e804322048904c4212204b0c0982453402d8408c08)), (0x0a694536b85ba3734b2870a51458628b406328766921143018250, (packedPaletteRows 13 0x15c007a1055022a805330079104c8092204b0c0b84814111e0487012))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x016354159a306635879763a842a7874178a32b9221056782150, exclude, color 0x0566509379b4683142856b4968273859a278949721401817260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58174963487496832605783a56902645674a8a7021137512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x289732453804766a598a809193165109a84ba6525641632012430, (packedPaletteRows 14 0xb10114088a013ca01e440f202389054442e2053048b8093b201d840ec08)) [(0x365a8349a504761b7692a0b8b726570b2849b7a55641931012430, (packedPaletteRows 19 0x1e200f04058103c04454006840d402a9104c808a221110888813c212e090303028094320158404c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x317b6448a568b7538ba0721842a593762865b56021541012340, exclude, exclude, color 0x0198387367b689a4373b1a82936209484672856241791012430, color 0x340b09586566b7219634a21654a48b7973a4b5a172203123760, exclude, color 0x763a839740476145698205798235028b2b86956451137012430, exclude, exclude, exclude, color 0x215ab349246938b6895a16b235402875ba94256081631012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9520334277a138a5a0289729658795046a94556481631012430, color 0x7a28737089468ba136452419a6ab367994b68b9102018623710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09754723a2543769b169a2a9356b18b07a41ba5756341b2012430, (packedPaletteRows 12 0xc08460112a0154809a013c8806405110488424411220485012)) [(0x078665b3a417357b5349117438b899805422359b4921621026570, (packedPaletteRows 13 0x158800c0855201e8411280890134421a20550c0a8484c210e0907044)), (0x01977534639886a42473638051a935627094b689b921421015630, (packedPaletteRows 7 0x45101e280f11078843c40a20911044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0496734a1632a852753908659683649a798b265184512023410, exclude, exclude, exclude, exclude, color 0x04858a319894524a3956078b7397a4017543939121325027180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413823b579569608674b0731a5387079b45874655621821013420, (packedPaletteRows 11 0x26202f02158089a2055020e40451089824340c1a0497012)) [(0x29a504793842b6a76358965747a2970365a157ba5613241012340, (packedPaletteRows 13 0x15a003a405d10268055280691004500222170c0b8245c11220603012)), (0x413873b6294b9506b94a0871659270795b6874595621321013420, (packedPaletteRows 12 0xac0826011a811140279801ca00e404f120a88854242a0615012))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x3127945a9730b82a4760251859b780597453a56421391013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09162548b98b36538b638079a437967a304473927921142012680, (packedPaletteRows 10 0x2b010b420aa040c88221817090b842441216060b024)) [(0x051645a087371ab32a727b6894b68683b41a6b937912052326150, (packedPaletteRows 13 0x178204a802d0816810930089400c8092240911048811c300e0915012)), (0x03567512192a478347a47b61a47369804b2b84636921581085270, (packedPaletteRows 9 0x1810ac041d102e804b28059014c41260893024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x50870396aa7b821a377829b4653981069b561b6123562159370, exclude, exclude, color 0x078652062a4935a617a9854987289367a891449312051371250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01873b72396874b596829081a36954826979ba675641531012430, (packedPaletteRows 12 0xbc10560203008f480aa0444808e2415108a8245c0c120485012)) [(0x498726a98204763819410b76b26856b04877b4985631231012430, (packedPaletteRows 11 0x56202a90134409a043d00aa5005102a86054242a1097048)), (0x0a173472488b09b439629867638b5489b759267b5651132012430, (packedPaletteRows 12 0xbc10060403008f480aa2055081a8113402191014441a0909044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x321a994320476a9648620758793505877856956451136012430, exclude, exclude, exclude, color 0x06a743275a41436a2908793865487a657482656851132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x472a83056673487a956142a95813a859a87845275601132012430,
    color 0x486785329a7544061a9280273693a304875973686521156013420,
    color 0x017893a2546a7a959837462071a3568570a4928a5621831012430,
    color 0x247a98437a286a0918539067938a7052684764585631951012430,
    color 0x380650897749659a712543a81256449a87673849a621103213750,
    color 0x3a9506788a57460964132983277135a25967a4650712014245630,
    color 0x892193682a3404763487565081a71950589756295641732012430,
    color 0x720619854367a3455a936967a245635097487a350812102421360,
    color 0x4732925837940476a58140a918a359a058682a975661137012430,
    color 0x0a12837449375698245370688a9529685a778a656514213023410,
    color 0x02789357a53467649123809a12a857a9805945a75641123013420,
    color 0x4617a0263249078589357285719a8467538165965613942012340,
    color 0x4139285687a40649a29a073162735350674945a65671821013420,
    color 0x087234975a7406983a66a281a328519a784268575641536012430,
    color 0x369a2585a90476183767092aa7235240789972a65641136012430,
    color 0x3745089159678a547a28320719a456761a8056459612432021830,
    color 0x3a986532748a047619564a0928785420587894a55621631012430,
    color 0x021845373984a49749a2a05863a85876a0595a275671132012430,
    color 0x0316372a58a4939a67472863a98568409a52586a6541152012430,
    color 0x02682587a4840714a9379a25a37954765a896a485631132012430,
    color 0x07a857295676a484a196a28513285420a87982475631139012430,
    color 0x24893794738a45066a15812597a5368a479976285601631012430,
    color 0x4689501a239503976783294785785783a6935746a512014264310,
    color 0x289435787a46460513a79a85a236767298485a465601135012430,
    color 0x247540633718879656a09852a3915685407984765612312023410,
    color 0x9507501226864723a59387a6a48654639a7748a16912091381250,
    color 0x18799a9472047687a642a08162385402a89a28695631631012430,
    color 0xa230598537746a138a428795679a80984579782a5641132012430,
    color 0x622063a5747a831398a39786873960856479874a5641251012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2114] treecertify1044_2114 (by decide +kernel)

private def treecertify1044_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x47a6b2063b45139aa357407681b579a7b372a8655625142012340, (packedPaletteRows 16 0x4c0445021a50170c09842441206085503098124308258112c02b5804288254050902)) [(0x814374038a56769b2ba950769ab626a98b29a1855615241021340, (packedPaletteRows 21 0x11c003d0046021e880728029101c80922409108b8813c301e090f042b8091b40118408c0896013a88094056920))] [exclude, color 0x71849b6869790488472a209a270743364a9b850132516326410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x293a8043b656b9834825076495823b8a1b63556115246021340, exclude, color 0x1647a73ba79895442b8963b81728b5982146556030126021430, exclude, color 0x36289034a5bb69ba160754a159b932249583656115426024310, exclude, exclude, exclude, color 0x4683057959a36a24980762714889a33a7862556115246021340, color 0x79430842965a278b57866a921a5689414635736120517014820, exclude, color 0x588721747a3a954453607395a898564a2b935b3120312062410, exclude, color 0x43b581524367526a7ba08697427a65572a68398120413034510, color 0x7a28034353687825a40769475a6983a38762556115241021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b82394a935285b634ab7a019b5a869a65456a85614231021430, (packedPaletteRows 18 0x23400f8106a1044a022440d12078881c421e12050482821340c1e024ec8076103b021d5004a20)) [(0x2177a0b99b3434a7649378031ab3a62a46b482b95619261021430, (packedPaletteRows 15 0x160823020d420790104502222011048848542122060ac8056102b0215500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2488903735a2637165a489275a989478674a556110632024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0172a9a433587698537301aa83628567267a556414261021430, color 0x8a230713698538aa547997613698374a7646570121205652a30, color 0x2984037a5413a966759a7a5833679472476595611062a021430, exclude, color 0x0a75346891476685a912037978a5a572492a556214691021430, color 0x87296ba38783a9b6343a078a237b08674a72b56114261021430, color 0x077439a1b3a06693ab13a72ab26789472964b56412691021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328ba048a4717a6367b3a92b6846587b51b5732a5610142021340, (packedPaletteRows 17 0x7c009c0815081a4401110984844211e091303068124c04a19012c2056012aa0254412a02)) [(0x238b90a8149572ba6b4a59a6b84658967a5b17625610142021340, (packedPaletteRows 19 0x1f000b04075003a401d100e8407402691004441e181108478244c0c26024ec8056011aa00d4406a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x963370521bab26956a944b762a93084345ba370125106431520, color 0x4921739a5432b873985480b97b751b781b59256013548021340, exclude, color 0x08641057826316a9482371a6a4a8469a32486b4127903732810, color 0x4122749a5316b7956a807616ba9872387a52b56013a54024310, color 0x32a904394b77963627baab76946589a373ba256110142021340, exclude, color 0x324505a87796369874a796246587939a3682556110142021340, color 0x0195b8a633a946b42a74098285a5b3935862a56418269021340, exclude, color 0x8b94076219b38467a58167a895b9a64962873a6120213032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x892a46473589479679358126b713502742a615895601536012430, (packedPaletteRows 20 0x8d001e20230113408a98054a02a4405202b88424302e090904218185b200d8404c08a60122a02d4408a02)) [(0x2197a35665420a97873949a1a3625b7964175a6b5604231012430, (packedPaletteRows 20 0x8c10160086881142089102480a2241710468485c21220611024980943202d8410c08860142a0294410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x471833938a4045b56927a1329b839b747258b65102871021430, exclude, exclude, exclude, color 0x123a7b84873a9b542a9573a19773b189547ba56024815013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x438690988745167a25ab3a679a748a51872a16985610243023140, (packedPaletteRows 16 0xbc081d400e90034403a0114881e4041110b8485c0c2e0256c80b6045b00955004a02)) [(0x23765b4874a312a849708795a3896931889516725610642023140, (packedPaletteRows 18 0x2b01175001a201d00ae600d28069105c50022217108b8825c409e1094c8076045b00955012a02)), (0x0137834ba78489064269273bb976228976ab29785614613023410, (packedPaletteRows 16 0xc085e02069003408a9401c40aa1815090a842441226060ac8056041b0095500aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x70153a26437948148a925a95b6408653984a608212103653470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a37385a952b1b9a8a7340267569428b78929b385610145012340, (packedPaletteRows 14 0x1310114206a045500a6501122008881c41261203048b81243400d900ec20)) [(0x74ab397aab56965713b7405826842612b3a692b75610145012340, (packedPaletteRows 14 0x1f01075004a4045020e600714008881c40a61815090882443200d8404c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x937248a5ab784767268301685a38129461ba756140236021430, exclude, exclude, exclude, exclude, color 0xa428587379b27357b65498062456b6896398b56110142021340, exclude, color 0x039847948a6685724a2a397a758970389162856131642023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a80389382b276194a947a8157467b92a168356470613013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4699273bb286845a7240583613a9ba6493854a175610125013420, (packedPaletteRows 18 0x2f10174806a203d081a810d40299401c80822205108b8485c2122090f02476804b20298112c02)) [(0xa3242ba8839a685295704658b9431794a15624975610135014230, (packedPaletteRows 16 0x8c4056042b01158023a105d020a2401110288234301e108d04898185b401d900ec08)), (0x28734935a46b1b7875205876934bab65a6892a535610148013240, (packedPaletteRows 14 0xb8005880aa4045080e500d202489004442a120304818213c091d810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa699470a3427155b123048677536ab57a12a79658610234b24130, (packedPaletteRows 10 0x2b020b42059105c41122057084282443080d8110c02)) [(0x98a4503a3401766329124857b896419787652489a712035625130, (packedPaletteRows 15 0x2e402f0111480ba043d0092440f202b8845c121a060d024b680530829810ac02)), (0x57912b5034028647ab39675163b94a476b8196748021035615230, (packedPaletteRows 16 0x4c102e008e900f408491014480a2085102984854212e0853030b8094b080d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0266481b4705b3869125734958b769758396a87123041532640, exclude, exclude, exclude, color 0xa5866353492757269a9781398a8964257a18647010132021530, exclude, color 0x41a28373456967b487b52a5867657173251b65b012043623140, exclude, exclude, color 0x0671319380689427a28739526a29a678a952656434157021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12780874b64a93689a7b92a49a468ab833269a185630172012340, (packedPaletteRows 15 0xe082f02038082a401d009228011107842340c1a049701256402b0815810ac02)) [(0x135b08a4978145794a3679812375a9ab848a97b55620231012430, (packedPaletteRows 14 0x2b10038023a405c88124041110684844121a060f02468092b082d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x436a598798b89274037b12b165784b92b534865110523023410, color 0x2418968399574a36750765b392a67b1457a2956140a35021430, color 0x194ba2834475937ba9708a4a9148b185237a956023517012340, color 0x04153386aa8b9269b5970482a486bab958a2165143269021340, exclude, color 0x0739937a14856268a5649894a2609a281a79356141273023140, exclude, exclude, exclude, color 0x691363408157932ba78618b247b97424a873948102046726310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x670953b847922406185a282a37b4268a786354769a15013613520, (packedPaletteRows 9 0x1a00bc043d0212500909048425c12060491012)) [(0xa698b2478954496331865078a42419a136772a565630215012340, (packedPaletteRows 17 0x15a00bc8056082ea00d408b9801c88264057140b89004442e2117104b881443022108f042)), (0x7a84236a4ab714535623905861627b8975435467b810321017420, (packedPaletteRows 8 0xaa202d082a811128089104480822213084))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09254813684754938a3594778962607527398a7161203526140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x937b02b62758845a45893b3796a871467687a9b55610215012430, (packedPaletteRows 12 0x4c101d200e880d40229402488022215108b8483410ae0603024)) [(0x93b862798b92a5b345863038597a8146727ba5965610215012430, (packedPaletteRows 12 0x4c1035402a88094204910345002220d108a86044211e0903024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x03583494a17870597a4871562a792a8595a2865124931021430, color 0x78a8497256453171a7b2b3816456853621a85690124035342b0, exclude, exclude, color 0x075835a47b9289a2ab3ab89a8590588b3247565114213023410, exclude, color 0x128035472a54893653b8a72849a58b6aa96b556340162012340, exclude, exclude, color 0x532b687ab28741475979836456a29b632845b96010513413270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x560720787893a465364429b5b62a7152794a23b78b13014512360, (packedPaletteRows 9 0xb8085c0135202e8113202b8845430121213042)) [(0xb7a4639b27533a844650578392ba614678a472b65610215012430, (packedPaletteRows 13 0x17880bc084e0223004d5003a203d02228045280a9104480822207048)), (0x7a3b24394a6887ab16b05827b8162673891875365620415014320, (packedPaletteRows 13 0x7a007c403e022700554089a0114c012500722008884c10860493012))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x08256a5b29a5b98364a38459872a0749a813b7b114203432150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x947b170a3468355328404867b2769257685b3971a810321921540, (packedPaletteRows 9 0x138209c08251016840940859105c422e090d042)) [(0x8a2307413446856598b9b562748a9b97116253785012306723140, (packedPaletteRows 11 0x4e0402a015440aa1055009a240110498485c21060853012)), (0x79a504573668958b49118a474263726755973816b610321023540, (packedPaletteRows 8 0xad004d022a5011220a9010444120905024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x607925765ab9853487041346a7496253ba146a1120321436570, color 0x237696b48987b849230ba75a378654677b42965110231021430, exclude, exclude, exclude, exclude, color 0x762089635b71a84389742b4218ab6796384ab43012013729610, exclude, exclude, exclude, color 0x466783729455234a8a647b54187561182ab75a0013012526340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1829b5657476434a17904695a742597ab325ba1756302a1012340, (packedPaletteRows 12 0x1c0845202288114208a0445008a5007202b8a004442e210d084)) [(0x1828b367957354397480563193528a78542179685640291012430, (packedPaletteRows 12 0x6a405cc00a5017140b89004442e2115104b88134211e0915024)), (0x472b09824716a931ba6ba7699724ba23769a1b725630146012340, (packedPaletteRows 11 0x46201304114809a0444a00e440111088604424221083048))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2376809457523a7941892a3865a9693868461a595610127013420,
    color 0x07819436a748a57691345520a836a988a8a962176524135012430,
    color 0x4a8230135967859a374980765a9427a35921a6756516241021340,
    color 0x4315607819486a2a574a396898a6285a9729a3856510243023140,
    color 0x03a5635449188206924a8716a5a78952a56869a26514931021430,
    color 0x2a1874953624456a597a3708941a4797198362756503612012340,
    color 0x7a2893465a912376485390658a46598363175a896510142021340,
    color 0x376487452937a98694a132561a897524881596476500136012430,
    color 0x03978a45471a27866525368a9487aa05882a63576511243023140,
    color 0x391472357642a8a9536807a12a6975a97187a4656504291012430,
    color 0x5928273443a506a88a479a0526315676075678597914132012430,
    color 0x87050619579325342876a4893465798644326a95a911302426170,
    color 0x2a65470a349815819630486739567657a7a129655810234724130,
    color 0x12572479864a536a948037a5987a6a94184196725630612012430,
    color 0x26970126689a45a379a258592453872a856453673a10314048620,
    share 0xa93227395b6ab54371a56068733b7859b987ba656510216012430 (packedPaletteRows 5 0x9a004c4026082b0209802),
    share 0x288941a6a6523659453750366a728984757349a8b310213072410 (packedPaletteRows 1 0x5802),
    color 0x189a04a3395278859766257a4712678a1a3649585620415014320,
    color 0xa40896853665747529381054579a3247642631873910321721650,
    color 0x024597285a98541763a8469571a46a0686a198725633712012340,
    color 0x6502461a3a988204748929872329a85591a45376a013016356420,
    color 0x3865502aa96307854a173269755469786729863a8714012412350,
    color 0x7a193748843a460595876291a395729746815a975601536012430,
    color 0x356a06744792789645393586296858a575817234a410213012790,
    color 0x04a88371366a543724676058956a8247542859735a10123921460,
    color 0x327a48a47219758164347285685a4256795836a15603a61012340,
    color 0x9840a262498693a1546073587538a15a9291a7565634216012430,
    color 0x8430a74395786a9731405286a1785657a186a9475629132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2116 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2116] treecertify1044_2116 (by decide +kernel)

private def treecertify1044_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a37468523b646b5174832908598a8706b5214865621135012430, (packedPaletteRows 17 0x15c00bc0155202a88154209a0455009e500f2026884243012089701276105288294052910)) [(0x496871940b86038435b1aa3759672567478245962021023536410, (packedPaletteRows 19 0x560406a0134809a045ca0224403110b8605424160895012b6105300a5600ea20a50152482d2216902)), (0x8690b34819a64508b51a21a9b6a27567423b9a647021023453810, (packedPaletteRows 16 0x6e0046802304118023a8035022e240711048600c242e048ec2036015ac015440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75196896549b8a4835851b6b19203738b426906312406241350, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6708305979ab32644a3125472b8b4a396175a3b6ab21105415320, (packedPaletteRows 15 0x37001b400f4807a203d02225011220890104412e0492d0086104300a54412a02)) [(0x305166097ba396182918354748a7489a6a8395768a12205425310, (packedPaletteRows 18 0xf0097480b94014882a404d108b8603c212a0256d00b6105b009d6016a20b5015a48012096902)), (0x90423608759aa7231a29345686937a65bb5364977621104514320, (packedPaletteRows 16 0x9c025e00aa881740219105c809a2817102a8215c04a1a014c20b5804288214040904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x847739826b93968a431b69a72ba3071628375ba021146012340, exclude, exclude, exclude, exclude, exclude, color 0x8b5a02916796b4b698071a75693a0524ab98656121452042310, exclude, exclude, color 0x8a50095b39a68a5463417768b6489595b8246ab121032462530, exclude, exclude, color 0x891643369a16725381457589708a96934278667012204524310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015976b534865749a364726019b38783502492858912431021760, (packedPaletteRows 14 0x2b0415420998054881a281512068843c212a0615024a6402b081d5016a20)) [(0x0a4827396581b94a4753a3809616829540897a825613157021430, (packedPaletteRows 17 0x15c00ba2055021a500922078a03c441a1807090684214112e0845024b6405b082d5004a20)), (0x07527a3684655b7a93a4836017b1918b3054836a691228a021570, (packedPaletteRows 15 0x3d2026840f4084a0114880a404b14048214c0c260489012464053081d5016a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x075274a13a44607a49b8369b7b8786929283a69512051321470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0668313aba498849269704341835470123a6bb9712219027680, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a487269723697b43a5b405387687ba694912a565603215012430, (packedPaletteRows 14 0x2340038209a2055022260072204901144226180f084b6404b00a9440ea02)) [(0x4257939513b6876558341b2a966aba83b976b2410601402142350, (packedPaletteRows 18 0x2f02054808a201cc01e500f22088a01c4086109504488212c0c2a0496c8086101aa0214414a02)), (0x24539782873b579693a8664157b95a9811867b490601204142350, (packedPaletteRows 13 0x58802c0125082e810730039013c42221215084a8222b08295014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x425899313a567b978341286b673789978624106501402142350, color 0xa2768a483494895957057163b69a6872635a856101325023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa91736b83b824675854b2279b79074681185439b5602315013420, (packedPaletteRows 19 0x4f002b4015880ac1056012b005348069803c881e404d1206884344092180104488182308255008a02)) [(0x2179346b6825b89484b72a96397098b517b483615601326013420, (packedPaletteRows 15 0x24c02644132024882542402088f04288183c049d900ac2056011aa0114414a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x073a74a189485072a4935a831748a7918254765192235021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x51430b768799b7324524945687934b9ba2837a9012051821350, exclude, exclude, color 0x8659576433215924baa734ab038675218a39b7a106142028540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063b597487194ba6a42396571ab780496249637a5612213023410, (packedPaletteRows 14 0x2f40018108a403502225015220b9014c42221807090a8121b201d500aa02)) [(0x083b5a64471a649895639b5a1787806b424b93765612213023410, (packedPaletteRows 18 0x2f4001810aa804508228057280b9101480aa2815108788254408e120f024364053009d500aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0237b38aa691948a7489012619760b9842ba356412a63023410, exclude, exclude, exclude, exclude, exclude, color 0x4752364389b187564991891880369ba73894556012265023410, exclude, exclude, exclude, exclude, color 0x0a355378a147b86728015b1a64b5a279b265356412763023410, exclude, exclude, exclude, color 0xb32445639a19b6288706aa6b08a56b95b73a256112953023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x187b24a9953a05743847ba03856b8490781765ab5623215012430, (packedPaletteRows 12 0x1e005604269011402b9401c880a21130c09848540c1e0254d00)) [(0x187a2456b53909846843a30ba59174908717a9585623215012430, (packedPaletteRows 14 0x2f10174806a1045022e500711028845c302e108d03068123c049d900ec20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x630a458519b92a4ba843859322764b0a6945609123105621430, color 0x4508a36954a264363a9579184a7b76511978a3b021203127540, exclude, exclude, color 0x248a06b345767ab924057168b3b7460a7a54856131325023410, color 0x1249a5b35829669a8478295a634067818195656032315013420, exclude, exclude, color 0x038399756764a894a715a86a264a02816189256241735012430, exclude, exclude, exclude, color 0x24a30788762499153a0a937695786a044a27156193261012430, exclude, color 0x8695749a52743574a33418969810675873986a3021203126540, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0428a756237b7b9a1a23905763b983405b56384a564112a013420, (packedPaletteRows 9 0x15900bc01254022501308478223c10a60497012)) [(0x137b602725467689a850398289b9847b149183575642513013420, (packedPaletteRows 15 0x1d202a8405280b90134481a220d1086882344092085503098125340299014c02)), (0x1679702b25438a6ba85038a23bab8460149183575642517013420, (packedPaletteRows 13 0x178046a101d021a805330029403c501e24110c0482154091d9012c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0689835bb97a306371796ba779438525436b856121256024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39a75434a38b79a60b9256728706a31469a3756221164014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a95205a3402867a19443672839b635786b837459425014713a20, (packedPaletteRows 14 0x1f04038041c0155202a880d402591034808a2117104b8425c112e0490c02)) [(0x79b40645b7237aa38623a81562a10945784571b95821603134720, (packedPaletteRows 16 0x9e0005402690134409a104d022a4411202b8485c2122084302438095b402d840ac02)), (0x492a5036340146168ba83759b6865178228a7b567917023523140, (packedPaletteRows 11 0x26081302135009a404d1026811340258902c42221214c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6203a4894b7519b2b856a95b07154879a56818a123306136420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385a0a4938945a17b4370b58b2764827a28714ba5621135012430, (packedPaletteRows 13 0x114408a04045002208f0906842341126084d02428094b2015840ac02)) [(0x3a078b274843a9958b362754b9559038718732590641102512340, (packedPaletteRows 13 0x15c002a4055082a811540299100c80a6240d110888434241a060d012)), (0x0b1a2934729458486178506215b67450a79846a15632378013420, (packedPaletteRows 11 0x5f000aa017480ba205d082e805528088884c301a0894c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x071b3a943297b928a6380178ba4796ab6a24965143261021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04683587849b7b631374a26958b6197014252487a912315025460, (packedPaletteRows 10 0x30207300694034880e210710278604421260893024)) [(0x0b26356a63458579a49381807693b57480b789b34912241021560, (packedPaletteRows 13 0x15820ba4045102a840522029011c5006220710468600c242a060b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3794058a94568a77ba057168ab2a4605436b856121327023410, exclude, exclude, exclude, exclude, exclude, color 0x237905ba5824b876935408397681746b7829556143219012430, exclude, exclude, exclude, color 0x318522936b90887ab3906b1a6804ba566a94556421839012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4057308a2659849ab65a97829766a17b913682747812304243150, (packedPaletteRows 12 0x5d004d020e601722019015c480e210508468220c10aa0615012)) [(0x037445b987919806a27638b9b7619a57628563175612253023140, (packedPaletteRows 14 0x302018044a801d2022501522048a0244812220910818824421260855030)), (0x0689239aab4348691457a068b5834b80998b14535621126013420, (packedPaletteRows 10 0x1f02154806a013c440a21150c0784854211e060f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0725759391b9b46b46a1b7569348057a467a956132231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94702793a6885126a83276a58047ba7351a4956241163013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab6156364597a7342a984754b93708492457b368912215026310, (packedPaletteRows 13 0x17a000c083d082a8115402b9405c8806240310858604c240e1093012)) [(0x0678b54a84a76313a2756874981370648245638a4912215025310, (packedPaletteRows 16 0xbc8006042ea00d4206a045cc01e4057140b8905c44262117104b8815430161215044))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x586734534872451990a56a6248065717a964369021123713420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x271493a5268643634784a579b8738697557382960601102512340, (packedPaletteRows 12 0x2c0855202e8113300a9400c88064053108886024242a108b042)) [(0x0a8462254bb879175a478a3297b49570831978ab5632153013420, (packedPaletteRows 14 0x30205480ba2055021a6011280191034501a240d110688434411a2049044))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72539b1a39ba4583b249127a9664b93a3745606102501451320, exclude, color 0x792688b6349ba47331a46ab506478528a691bba103201412830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x078a649313a485a7274865108a39847099a125476512235021430,
    color 0x0147532769a36398a35948a74958a0571972a8515621642012340,
    color 0x70421609365a6598154a91473a845a87253287468a12306723510,
    color 0x041293685a848549763a9a701839598a6044a5696512231021430,
    color 0x379a50385829957614a6562a48869a38927816490641102412350,
    color 0x741a50693a870389289638456759675a1537246a6912214024380,
    color 0x4839a5032795368aa957121657610a693682497a0671402142350,
    color 0x4a753064389a9586a280671528989540772493a86511326023410,
    color 0x213867943829477461a9a3655a2a0546949576816501723013420,
    color 0x21856723493a9a07345188092aa6403a859a95315671742012340,
    color 0x7548206a9234a948987063758253a860443769586511127013420,
    color 0x432a90a7340985675915647378628567aa5783698911024624a10,
    color 0x29054589a6a8655371947a267686a039418372490631102412350,
    color 0x0937260aa32848577562951498958687594453678a12301413620,
    color 0x277630529438486759648a8953a0a469181497566513215012430,
    color 0x0957285a9248476336461375869340687a6827197a15201312450,
    color 0x73420a4639878a1698790362562a8957484a15676521153013420,
    color 0x0594614336a6878792a3974548978053626385915a12201721640,
    color 0x5719263648937a8497328a75465a385067a839566001142512340,
    color 0x758620919427465353a98683a2a870745a635a843912103461520,
    color 0x379264582593047a7864380a79a89069a49172855613215012430,
    color 0xa37a2594692345078142678a9781734893489a655602615013420,
    color 0x045883292613451762a697859857509683791684a012304743120,
    color 0x69a643a0350287325817596a9178764592a795345014012426310,
    color 0x3895431a762963742a85978146583a576a2571866701042125340,
    color 0x2a0536498a8793a4518902636977845061249a685631152012430,
    color 0xa3703647989a56145723985668a08437985619475621125013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2120 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2120] treecertify1044_2120 (by decide +kernel)

private def treecertify1044_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3071586bb97493252a46598763a68975067759826012103231540, (packedPaletteRows 17 0x9840ba40550222600328048a044482a211110448605c24120913030b62023082d8114a20)) [(0x70b8a645b143582743ab814b82a82745067953b72012301731540, (packedPaletteRows 15 0x354026804d300890134481a220d10838244c109604930129620330819810ca20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x304b8b91782935b5977849ba782450789578a60412103231540, exclude, exclude, exclude, exclude, color 0x9b14275568ba56487936a72a7348809a7a32b60412106231540, color 0xa44676b815584b328a184953982a50676a39720012321731640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x063a4246b187890a168959b8538a5576435279ba4912013532610, (packedPaletteRows 16 0xd003e101a900f4406a0114c02e501522028883c3026120f04838211b101d8408a02)) [(0x3157b02ab48846b7a78352076b6ba980448a26355612315032410, (packedPaletteRows 15 0x560806900342049014c411220510489822540c26048ac4076104b00a54412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x97408562b94360772535748a9568b45637419b0121023139620, color 0x463b5912a9846a92851078398a849b371465956021526031420, exclude, exclude, exclude, exclude, exclude, color 0x302857484a4761961b79a981359084748963506125203532410, exclude, exclude, exclude, color 0x086404a57619b13685398175949a54a5397828a2120a3732610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b8978419763708a246b9b3b723525b7451b6985614621021430, (packedPaletteRows 17 0x11a00ac101d202a8411220a8903c409a180d04848214c0c2a0494c40a6042b00a5440aa02)) [(0x98610a386242740938956b8773145576445b91860421032751930, (packedPaletteRows 19 0x5540228115300694054502a2415108a8825440ae1205042b8182404a98814c2066042b00a94414a02)), (0x02a45983a361b5073869169a79ba3576487916a5b621082752130, (packedPaletteRows 16 0xd001e080a90034402a0124c012500920298a04c410e060b0244620230211804aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x083a4249b16487059a5698a73726a1793759ba125612538032140, (packedPaletteRows 16 0xad0006042290114208a0114c01e40490c0b84824121a060d012b6205b020d8056a02)) [(0x0937424a61b487058b9b98a43729a17b3a582b175612538032140, (packedPaletteRows 13 0x1810ac01352026881340269403c880a22090c0684824120d804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa570b064673645b89368724b314a78055248a20121312837560, color 0x75015266188a3453949657b2468717438276aa80124037321b0, color 0x827045676553b0894836741986a845653741840121023137520, exclude, color 0x638a9078ab5147924391814657589497254860b212703436210, exclude, exclude, exclude, exclude, exclude, color 0x039464789a3865475629058587a904478529356112713032410, exclude, exclude, exclude, color 0x042a74613810a9b686b93b92861675637b29a7ba12043932140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x926043487abb98a3b75827591b3955674457a12b6a01032521430, (packedPaletteRows 15 0x4e802302138022a100d022a24170444821440c2a04910126610330219804ea20)) [(0x61b07b3497882b729353a86ba4819567428517644501052621730, (packedPaletteRows 18 0x1b04078106c0455022e6013280a8845c412e2047090a82444110a0252c2046045b008d4412a02)), (0x42a10034657a8b9375ab274638196567476b812a8b51032621530, (packedPaletteRows 16 0x4e004e081301098022a104c882e22150c0a824541126061302476105302258052a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7480034ba72b632769ab185631845674427a686151032521730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0923b45a1698549728a73470a56971a78b9a873b5613125021340, (packedPaletteRows 14 0x2f2001840ba804d00ae60171206884443012120d04848181409298404c08)) [(0x0423748ab9585a9698623270a519762657aa5b365613148021340, (packedPaletteRows 19 0x6101290094204a043cc02e501322078900c421e20510c0b8484410a60613024280953102d8416c08)), (0x0249379a485b870a85326a94711365968197a2585612534014230, (packedPaletteRows 15 0x5e100302054401a044ca0224417140b8605c121a0897042a8185b402d8416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0255642987873054378938516a417695698a779112043631240, exclude, color 0x087b316497783062953458764ba237981a85656921245021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0678253ab9696807547384597416549b8a3291471921013583260, (packedPaletteRows 17 0x15802ba4035082a8057280890114500a208709098245410960495012b6805310298116c02)) [(0x0874143b34ab85096a7759b8239a798aba9b85215621235021430, (packedPaletteRows 17 0x178400c08560086a0114806a10450206600920268900c421e1217048681834091e024ec02)), (0x0476153b3b4a680756298a6784265b71873184b52912023583160, (packedPaletteRows 15 0x561012880942079014c442a1807090a82454112a085303058124c049d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x067a5343898450a7499a87523167479a8a72656121235021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0822734696875aa345b1908237a62ba06951a8465641538021430, (packedPaletteRows 14 0x2b04114209a0114809e240311078823c40ae0893042a8185b10298104c02)) [(0x094843b6a3870572536a957b67ba2176925a7b965613245021340, (packedPaletteRows 16 0xc084d40269013408894044880a404912048845c300e085503086202308118114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x39684b460712579a15592215a9a763543768a68102034234710, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7261963728989562384b794b8356744578b69a0031052451630, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02a93375879739b519082b71858b0425891a756441532021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x482930a75681874a6734995671732b6b598a68520612031512430, (packedPaletteRows 7 0x45020a601520298485c111a0493012)) [(0x0b68a32b85a39804164352493875a8b5467946ab4a12051912630, (packedPaletteRows 14 0x3400f808ba401d102e840f408694054482a220f108a8821c12060605012)), (0x9204468937bab608534671526867b357b49b25978012031512430, (packedPaletteRows 15 0x56102702138083a4055100a8115140488154302a090f044a8210c0c160497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x607208a568b571a45338596429639b87a294789113205372160, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0183a7543780926435a49389537a54678614749621052721630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x098342892757a309a846339b656a51569b52a6485614a12012430, (packedPaletteRows 13 0xf8400c085e00a6804930089405c809e280509078243c111e0843024)) [(0x4723b0a86873796a183948a2369710547a1249875652156012430, (packedPaletteRows 14 0x2f20175006a405cc006441520238a05c482e2217108b8825c408e0901044)), (0x12b4354885667904a871b702b59610a8649627585632135012430, (packedPaletteRows 11 0x5e802b04038028a4055082a441720238904c421e1215030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b98752359a264a84696784a14a63a09783524793912315015260, (packedPaletteRows 12 0xc2006041ea017480ba205d0222804f30049103c42161209024)) [(0x0698852b3a7764abb471708a24b38a406538a6124912351012670, (packedPaletteRows 13 0xd4807a202d00a6600728099104c80a2241110438603c122e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x49a03595a706b7976a28461374616ba956427b9121032124530, exclude, exclude, color 0x0a475639851649386a8a53428a5b04637a25129712321017680, exclude, color 0x0a9652b738874234570b684673430b135782439612815015260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437903b867484ab7a15207b89182ba9041842a755652135012430, (packedPaletteRows 12 0xbc101d200e840740869405c881a180d09098244411060857024)) [(0x486923b797a0a837619a0568b1387706a18426b75652135012430, (packedPaletteRows 13 0x9a004c8026082b02178082a804d200a220510898604c24060855012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7a3841993a2374a7268075962ba963139758a56051245021340, exclude, exclude, color 0x724865989307628590456a378550893967a1865141326023140, color 0x314074aa365256836a8b798b1656747651b828b021032721530, exclude, exclude, exclude, color 0x4993ab3a0b637b24a07597269a604a281459b56151235021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x961084487a8206729652a1983ba955674b6187950731032521630, (packedPaletteRows 15 0x4e8012900f420ba015c80aa281110888825c40921809090a82254109e0605012)) [(0x0873486a938705a29b5b9317273a997a8152a9485614521021430, (packedPaletteRows 13 0x158200c08352022810930069403c80922417110386034242a0617012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a57ab675ab89453239863b2419547418b237091021083125a0, exclude, exclude, exclude, exclude, exclude, color 0x49a018a30896b87a324797619a5674196874aa7231062421830, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x23895715498806a743a797086a7320695a9128455614231021430,
    color 0x80936608445572731955a962945a3419a216a748a712308236150,
    color 0x035924977a48a459478a36805923167a8069782a5611235021430,
    color 0x9805a4734a9276137392838a511236956a6579846501204124730,
    color 0x27893a354a7079868462950687945a035365a7216511246021340,
    color 0x037824964a9984572a543569a317668077961a285611235021430,
    color 0x028564924a7374a596883097a175978049a347826512513032410,
    color 0x437925968478a62964310897a31726a787a814965601235021430,
    color 0x58703614937a24057925824986435a86574897650a11032621730,
    color 0x34590a87936786454a9105876213aa60887941265621235021430,
    color 0x0849319767a549953a6680a7427582a08a7238695613126021340,
    color 0x473a9836705974a85931058627a1880a79241a675661235021430,
    color 0x308227a59237869a5687441682a97826049463570a15301413520,
    color 0x806a9237578348124123826a155467056a7645980913402567310,
    color 0x09622867a4834a163547a3968679550879581a744711204352160,
    color 0x920a13877a4609a739525468389a55674647192a8041032521730,
    color 0x092841295638743754854a69a645970569a736218512301631740,
    color 0x491034a369280487a59658723816a57647a681590621032751430,
    color 0xa42590873644893787165092837326a640979a565612518012430,
    color 0x460927a89143a90585371534892686574748a962a812013532710,
    color 0xa31485769672854a37429a85791364076628a1975601235021430,
    color 0x0627402878635169795983a664a98a7438395a21591250131a260,
    color 0x9530047968a3a479a8528396a328956744a672818612051412730,
    color 0x67913a3187348548a35a59671a276210982574915604825021430,
    color 0x93a0586a928794354260915a17835870972154a8564123a021430,
    color 0x89a0727846894514a73516a92568795a847269180632031512430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2180] treecertify1044_2180 (by decide +kernel)

private def treecertify1044_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a364b8981728b54372541099576a497a0874a985612531031420, (packedPaletteRows 20 0xae0055402a8413408b98034a01a440d20228a05c482e2217108b88214121e084702478095b100d8116a20)) [(0x08473268a76982b437524109b5a96495ba86b4385612351031420, (packedPaletteRows 15 0x6102f01018048a404d1022810f300a9403c808a21130c098213404a98114a20))] [exclude, exclude, color 0x01273097ab457a6ba79b654963a642938652a68213501351270, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05688935617235949a76372137489a0765546a6214102421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9741a638a932365882a9407645817b79338129a55601246021340, (packedPaletteRows 16 0x7e004e021e840f402688154210a0917044881844092d8816c2056045b009d440ea02)) [(0x1724893ab468596a3769b075a981367b224518765603125021430, (packedPaletteRows 15 0x56022e900f40849805ca00e441311098814430220894c20260453009d4416a02)), (0x7451237889a9b85629b64067a4612b7a86a1b9755601245021340, (packedPaletteRows 18 0x1f400f8083a8025202a810730038a01c482a2107102b8424c12260886c4036101b008d4404a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34a628576861549a97b30755b36a957642986b5102132012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x341a79393575a25a94067495a2a693827613556601247021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9278574aa97360b564135507b5a0a614943892761012312632450, (packedPaletteRows 14 0x234013840aa405d02226011280891024809e2087048b6104300914416a02)) [(0x304ab459165769ab85a4b5069b2b824032a316476012136231450, (packedPaletteRows 15 0x3e101e8811420a94044881e281112078603c121e089103096203b081d4416a02)), (0x39bb86571a40648b271a4506879a4287b4563ba77012315235410, (packedPaletteRows 15 0x4f000f0807820ac024d402690014409a10450226804d30068820411214410a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x283a745b71502787a9b32456358a9414a893b98019142021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014a32797964850a6849a7b5a8389546a37284965612312032410, (packedPaletteRows 17 0x15a00bc04060106900d4201a043ca02a405710878603c212e0913030b62053022d804ea02)) [(0x0b3746299164895a86a1aba58b139087427458695612532032410, (packedPaletteRows 20 0xbe0006102b0117480ba2055022e804f30079403c8812280d1106884344112181103038121b020d8056a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0463a16898564a3b305b518a495a06879543a56212812032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46719a37b8595a321a806578a4123598785249b75601426024310, (packedPaletteRows 17 0xd4806a2035081a8043300b9401c88224055110a8825440ae108f04888095b08298112a20)) [(0x153a726832648b781399a6629bab4589a89a53610605021415320, (packedPaletteRows 17 0x15a00bc023d0816811528028901c300e108904848213c0c1e0491012b6105300ad440ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x628793a39487a53164b675464ab638a7632b404102012572310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x349b585723ba892407649b87653987728369556101241021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x485630a1ab77839523495076b714219b307978a5562124a021340, (packedPaletteRows 12 0xbc0445202284114089a011cc01a5007102b8244c04a9a00ac08)) [(0x98aa103947b685492b938075326abb7680a725a65613125021430, (packedPaletteRows 15 0x4e022700894808a044500925003108b882343012108704878211409158808c20)), (0x0a69253814757803b32474a56451278b546874b33912163061820, (packedPaletteRows 14 0x2b80178200c0255202a8815420aa0455008a601328099102c10ae0616c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x324575a7b8107844836baa6835894a67b62a765012132012430, color 0x4286a4b36975a089b4056a29818094629564756131325023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0836587a651897356aa09946171745085a73849212342032560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6a25347956720454b89a94a81486ba3137ba543912137018620, (packedPaletteRows 18 0x2f8001804ba202d082e8105300a94014480a210d0c09824341096060b02488092b4029810cc02)) [(0x285b043aa6910a9861576949217978362389475a5631425024310, (packedPaletteRows 15 0x1600a28411408b9805ca02e4041110088254210e084f030b68053102d8116c02)), (0x057a15376b99610a39b8a6b4a827895ba238b6794921256028710, (packedPaletteRows 16 0xbc0406011a900b4205a042d0086601520218900c421e109304838181c09198808c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x354789583a2a7099a4076a783540a5879684565121231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07958b852640a89b39414b257814ba531b48a49a21573071820, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073915697a863427486b0945a8b39780582139765641251021340, (packedPaletteRows 18 0x2b080f4088a0134a00a4415140b88854300e1095044a8215c0c0e049101286201b08298116c02)) [(0x08237a1b7983642746bb0a6573a498605a4685275613152021430, (packedPaletteRows 15 0x5600a290134408a1045020e441520278a024412618130489821140c2e024ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8432a7569085aa275307837b826908745684a56141231021430, exclude, color 0x2a33578a902644896a89764a078935591738265141652021340, exclude, color 0x025a981b31ba438790bb9a8547ba09784329a56142382032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0279433869763a85409b596aa97802271935856841521021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b47257835a16409538198a7649389817a479b34a912352042150, (packedPaletteRows 12 0xc0215402e9017440ba1035020e500d10828810c301e0851012)) [(0x036885a958a76403a3b57b38146282746a192b5a4912513012780, (packedPaletteRows 9 0x158200c023d101a600d22069013c301e0853012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04375a27b6267b4a384710584635850bb543659612381081720, exclude, color 0x0717523b96a680393ba7834a81489a7128a94896123b2012760, color 0x4697043358851769a40562386a78a402a684756121325023410, color 0x079859448664313526b04a42396785095378939212351017640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1345a06878168a45b74630759b3895a02245a1765623127021430, (packedPaletteRows 14 0x2b20178207a405d08125017220a890544426210d0c0682434112e0611024)) [(0x1265309a458937567831407686bb92385a7628155642147012340, (packedPaletteRows 12 0xbc025600aa8047300b8821c40a6181708498244c10ae0495012)), (0x02b93b7a9857350b48935547a898793ab14372866a12012412350, (packedPaletteRows 5 0x1a00b9013c301e0909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b594359a8b044a823076659908b6584a16255613123a021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0478852a65416a4725790ab4362573a04a3769513912831018520, (packedPaletteRows 11 0x5e022b004d480ba0425008a4411108888134212e0913030)) [(0x09b7256a6b946305a5813b34a7278b3a6537691a8912581017620, (packedPaletteRows 13 0x17a000c02154012881340829805c8092280512048603c21120889042)), (0x035885a6a4b1692323773bb42956709a4936a4b14912841018620, (packedPaletteRows 11 0x6102f010740859401488164051108888134211a048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2638409694aa3784325076197a67a1609b3a18955651245021340, (packedPaletteRows 14 0xb010f8042c01450806810d40239405c80922117102b821440c1e0497012)) [(0x237940a8b4a638948350761a69283690aa8761955651245021340, (packedPaletteRows 15 0x16800b04058023a404d0806810740279403c8812210d0c0b8425410a60615012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba31548b28a376752b70a9578b3975088237a5b5641241021340, (packedPaletteRows 14 0x2b400d4209a0454a01a441120268904c420620470842824340c0e0491012)) [(0x0983b7a8b286536752376a4578b3905a81236a7b5641241021340, (packedPaletteRows 13 0x18409a404d102684134081a0154a0224057120b8820c408a090d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3758ba5494526a1446b64b72072685a56b13781102103237540, exclude, exclude, exclude, color 0x48938b74a09257542b928b53397a48173598b56012571031420, exclude, color 0x0782aa56938236186079587638670547935a856141254024310, exclude, exclude, exclude, color 0x067845287aba43b5b6775a8639074813ba75856421531031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x65985981046074a1342476346a87a652923a75910712031235940,
    color 0x853790463952a784a482307697a5646980526a956511231021430,
    color 0x93a820437656589a43598076a4952890a271a6355611246021340,
    color 0x4837875aa4530a89926346059720a985725193675611246021340,
    color 0x45396a81a933067572485628a4919678367129a58501245021340,
    color 0x35a8904aa84461978970752763a72690a94238566511325023410,
    color 0x27983435689065a7216075451899a037838549a65611426024310,
    color 0x03956478843985362789a7064a152a31905269755611246021340,
    color 0x06974573a398316782a7052a51992850334859a65611426024310,
    color 0x982aa015508624743696724578937465813a86745621031431a20,
    color 0x438a0569879635a74980762574a83970592176855611246021340,
    color 0x68953052573a1279279a8416796a8049a65364578a12301463520,
    color 0x08537906a37427196a21384745636a48925a98369711502425310,
    color 0x9a03702557a865934634676734a31a4752597843a812012412560,
    color 0x0a6745983693758921a70524716986703a2543965611425024310,
    color 0x09935126535a74278a9485845a67806246a72491a612301431750,
    color 0x439596a5830859789340762768a6a037582a73655611241021340,
    color 0x958720645a90683173165a896479a48167a23a963912352072150,
    color 0x954319788a7678432a493306726a965a7a4165275601251021430,
    color 0x2483609aa39987344781504957a79850335a72185612152012340,
    color 0x78470529346a06455868a753a87643789291a7369612012312450,
    color 0x43a5901875695838724076648a7896a0517693a55621241021340,
    color 0x5390183a76a7094726384978964a9743514639870621021451320,
    color 0x6a13473560589427395704a278680673a9815a2656412a1021340,
    color 0xa32a7883647a09985730167526860953a34895675612451041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2192 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2192] treecertify1044_2192 (by decide +kernel)

private def treecertify1044_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x034274958149b768ab215094b978473b509a29875612831031240, (packedPaletteRows 15 0x5e020e84074083a0144a01a441520268903c212a084d03068125404a9840ea20)) [(0x0a46592841b83ab8924170a37985b23b80a3ba585612541031240, (packedPaletteRows 15 0x57002f040f408698034a01a440720298a04c441e211310478245c0c11810aa20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0aa72641959397b5b30a464b75758602952a756412169031240, color 0x37084a568969a628257415932aa495736874976112031435820, color 0x086a8a47739437568501a9457617a50b3928756212643031240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4326317428bba88b4a608a43a76b496317a182695601b72032140, (packedPaletteRows 13 0x74083a010cc00a121308498225c10a2048ac2056042b00954406a02)) [(0x4271994a7940b88537b621b9a3175b87438a52475601532032410, (packedPaletteRows 14 0x2b01054808a100c8826280d11098844c409a121504868183404a18050a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x967434838b85942a05796281b7a468729654856101325023410, exclude, color 0x42a903479bb686348aa0b8736517940b872a685172132061430, exclude, color 0x906a5284694345268375941897265778351a6a5102103731240, exclude, exclude, exclude, exclude, color 0x097815436aa872192405665378a9b59215b7356431892023140, exclude, color 0x24378425a39698b40b5a39567b8b617351b8256101742032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03794792a41450852a62a869ba663498b19b6a755612135031420, (packedPaletteRows 18 0x2304018100c021d080e8107402798044881e240f110788254212e090904276104300914408a02)) [(0x0b7941a726a450a93b56b9718177369843a42b685621235032410, (packedPaletteRows 13 0x18100c025d202e881140819804c8092280d03078123b081d8050a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa3925088567a6678149854a4780672454695250121103432680, exclude, exclude, exclude, exclude, exclude, exclude, color 0x938a40948a5a42b6b386565420756856b823a0b112103631240, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3024864998647315589a6765a9054885964a306121203532410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7921546727a6493814a896ba815032487a4385725601536032410, (packedPaletteRows 17 0x13c007c044d0826811340229405c4222121704808223410aa0256c2026045b00954412a02)) [(0x2b41a6757284693814aab98731503248795a24765601536032410, (packedPaletteRows 18 0x2f80058089c015d402e88174208a044d009e5013202689044421e120104486104b022d4416a02)), (0x987124692ab6473514aa967ab15032487b43a5985601536032410, (packedPaletteRows 18 0x2380138209c044e012f00515002a404508228117102284804111a0857012b6043b00954404a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x41a726864b0958b349921a9b1839ba3829b4656201836032410, exclude, exclude, color 0x74a808125a698364547697a83468711327946a6021032932150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86309a249451507ab479a636178ba5769549a6722012032734510, (packedPaletteRows 13 0x11c008d00460423008b8026a4054502a2117104b8425c112d8106c02)) [(0x3a9075246411508767869294178459b63b6358742012032834510, (packedPaletteRows 19 0x57000f0117802aa8035202a8815420aa045500ae405710278484c122e0851024b8095b02198054a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x306947a8972306b88a77a869a9827147a29b350121463134260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a6048185bb294b185a9632954a670365916ba55631b42023140, (packedPaletteRows 15 0x3e010e810d22008a004441e209109078425c121e089503078123b401d840ec08)) [(0x7b23483aa676901984580697237150493a2947835651526023410, (packedPaletteRows 15 0x5f001f0097500aa405d10068417408ba010c8812281109068210c0c298414c08)), (0x0867653434859723598a7951b47a2180b349a1844921206126850, (packedPaletteRows 14 0x38015810bc045d020e500f22068885c421a20470905824540c2da016c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02378a46974749a538a91821956907a24a38756151523023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x307b801556a254497a69811536878b9656943a759a21204823710, (packedPaletteRows 13 0x79003c081e012e500d202889044409e10850482821240c2d8108c02)) [(0x3b09756869525418ba834646718590864843697b0721203423510, (packedPaletteRows 19 0x5f002b0217480ba200d082e810f30078903c441e20950902824141086060b024a8095340298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x03b9a47a567a92964508197682390a642ab3756131624024310, exclude, exclude, color 0x570a95832b849194ba883b691809ab674935106221304143520, exclude, exclude, exclude, color 0x708068953ba62b9a2348598b576519b3473563a12170a578120, exclude, exclude, exclude, exclude, color 0x67538859264b153914714978706b5948369759a021203423610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a261839785ab54a9780512713949ba07937854b5641325023410, (packedPaletteRows 16 0xae005e082e8415408aa011ca01a440d20278882421220911044980913082d8104c02)) [(0x062a8749374a251691908a37518986a04b3a95625641352023410, (packedPaletteRows 15 0x5e00a2a00d4806a045d00ae4051120388444409e088f042b8095b082d8114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x083652699a67541848059a79249803321895656141235032140, exclude, exclude, exclude, color 0x8a5573846961756b154472657086421246987b4031321023850, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a806639b198b470186ab798348ba298b4a6356431926023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x092715708b94635326bb6917345a76823a97a493a912051361250, (packedPaletteRows 9 0x178108a40251026811128029014424120897012)) [(0x08a745297386a72365a1806934965968a07b639a5912531018720, (packedPaletteRows 16 0xad0025401e9011408498014882e40491404890244412208910298425c10860617012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x20a858657962337519967844654903768749270131102428350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74a21a0987098b8786529596ba689b7436457a0124012b62410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a84173594b79845b79390816a5b847022389b475621523023410, (packedPaletteRows 13 0x178041a8055201e8815420aa010cc022440310838484c211a0917044)) [(0x039765baba6263845311805a78ba64302534b7a24921745027610, (packedPaletteRows 12 0xac02450826601328089104c809a240d102b8485c21160851024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07b753aab63842453756071497830b93641ab19621421026370, exclude, color 0x083651b632549a39578949434735b1147968579221678086120, exclude, color 0x0a78514842b3465746a72b3a670b5a537a84119221831068520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04643751a7328a98b19087b518778450a83a79425621352023410 (packedPaletteRows 12 0xbc0425202e810d300694034881a4047108a8485c12060613024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x067b843a748962a7370b8948ab429801a287456131a26024130, color 0x0a9478264a8757642803915269986a43659a756312517013420, exclude, color 0x0834749a6829841597865137780469935764256121352023410, color 0x46730b2239a874589b68793b398725967b51301125106563240, color 0x95b03243b8462aa896b269871469584a89b638b012013613420, exclude, exclude, exclude, exclude, color 0x804509723196a3644318776428613475a5846a712502a861520, exclude, color 0x620376848a4a6583952145277906585834a6795012413713620, exclude, color 0x0347a956268681180798573a796a05a38754256421352023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b3974ba37a85a6118029a716b69570b7259b6a5641352032410, (packedPaletteRows 13 0x17a00ac04450812501122098a0444826210908438241c10a2048f012)) [(0x0b63177289783584928091a715b496b078259b475641352032410, (packedPaletteRows 12 0xac044d102e8415408198034a01a440d20228885442121093048)), (0x038297b9a27a75a4118039a71b9495708635984a5641253023410, (packedPaletteRows 12 0xac045d201a805128069013440ae1209084282414109e060d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07a21629485351871805987b939b0493548b256241375032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x031894934767a6985a7560a3a265827a906a27496513821021430,
    color 0x0723548969a85a49687a76529a437870523a75985611342023140,
    color 0x78369a05963274389a752974456a0853645213860611102425370,
    color 0x4931a5473780862915809762a15870a9478249a356a1523023410,
    color 0x382a40984a6654947057969813a27680a7a635985611325023410,
    color 0x36210736485424981895679518776495aa8549635a01023723410,
    color 0x813530487a9a76942150918a629752a964776a935641523023410,
    color 0x423a651834908a9a490768a2695870a92789634a5611523023410,
    color 0x4798062945a86237115a699a852374568831a794a021031634720,
    color 0x482a547a6098386596029aa31659708a42934a685611532032410,
    color 0x7538206782a6899a75142a965398aa94758463750611301453720,
    color 0x3497703aa9547885a140a17926528940769245a35611523023410,
    color 0x431a95643960a79786018a721a5870a94a8453695621523023410,
    color 0x0729143a3a559a56863081a517878690482649a55641273023410,
    color 0x45a6804259753a24621a4963a9808764557631a87912301831520,
    color 0x431a583490a78927460a717281527089aa8753495691523023410,
    color 0x755820a93464639421669873a6971034587845728a12102315460,
    color 0x3449851aa67789287141309692a65786967253a85601523023410,
    color 0xa548502937679884327276956a5063849938a1646912137041820,
    color 0x98a3153764546079148a368a29737498224796585601526023410,
    color 0x9425307686975a8a40827963298495a06a7138955612317013420,
    color 0x972a2464946715a76821797319a39a204a4385965601536032410,
    color 0x83306aa762a4125897918a9715808756465428735641253023410,
    color 0x733069954287127a8081a98715aa946056598a425641352023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2240] treecertify1044_2240 (by decide +kernel)

private def treecertify1044_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013934aa8b52b5646a57a018b568984b607486a95621231021430, (packedPaletteRows 17 0xf81099804ca012404712078881c421e1215084282444110a084d03078091b201d8806c08)) [(0x0b6857a931565207a56178a374a38284637347a24921041321650, (packedPaletteRows 17 0x17c00ba804d202e8817420ba045d00a2501120258882c4226181309098423410aa0494c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x02659a935b1540641bb74a6a4b5781296a4b28972109672a150, exclude, exclude, exclude, color 0x01573a832464ab849861a34759a786596a58759221031671230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a4b789194720893ba428b676532a39a4b88749a5621137031420, (packedPaletteRows 11 0x5700030201804aa40350222404d1086824140c2d840ac08)) [(0x07464291987a0b938a529a5bb538238ba54a54985621137031420, (packedPaletteRows 16 0xc085e0203008f5007a403d082e810f402698034881a40491408860140c260488c40)), (0x074b429159785a83a4728a7b653823908b5ab8455621137031420, (packedPaletteRows 14 0x308018109a2035021e8057300a90134421220930c068244c108a0614c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x074ab9958794b4328597b15382b80459384a556221137031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a78b9145275138938b628061b49562304495633921741072580, (packedPaletteRows 13 0x15a004a0144c02a5015220a901444216208f04878214c0c160485012)) [(0x09468a91367b537a2458638057ab967490357a697921125021680, (packedPaletteRows 14 0x2f0811500ba204d0806500920288a01c442221170c0b8225c108a0487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5304867a98497057458372b9422851bab573aa0112013238540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b6743474516b83a1ba70265a718250728a3b39621384082160, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0736594638725189987b764584637180546a49624921302523170, (packedPaletteRows 11 0x5e042a8047202b8882c422e1203084a8214c0c060495012)) [(0x0496b6363872517478558496a498617058937b928921302523160, (packedPaletteRows 15 0x56022ea0154084a014cc02e2817120b88854422e2083084a8243c0c06048b012)), (0x0796364139a65b8448927a86b487a58071aa43298921302523160, (packedPaletteRows 12 0xbc040d201e880f40219401c4216208d0c058423412120609024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a8796436b25741b8607ab483697a8033b7a959121432028160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0915346a4672b5672897208ab95a88a590448a655631192021430 (packedPaletteRows 17 0x178088c0255202e811340239800ca012404712038881c422220950c02821340c1a048f012) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x21b4a6a79357569b4956338297604b929b76a56031725024130, exclude, color 0x4877b9183603a5182307b396a8b0591769b7856a21a52024130, exclude, exclude, exclude, exclude, color 0x09264334788a58674506329856a781057652856131274024130, exclude, color 0x08569a133766457313082a735272a4082a457564816a1021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x312805467a4b288943b90712b5897478a057ab385621351031420, (packedPaletteRows 10 0x2b08078087a0134a02a280d0c0684824212a0913012)) [(0x4137975b483507294b660817a5829084965798455621321031420, (packedPaletteRows 12 0xac04550226600722039014c442a21110c068485c212a090d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3217457689312a5827586a19658748b9b68594b012703936210, exclude, exclude, color 0x530665ab4950634a278459b8426472ab8a4b1b0112031237650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4982b46a7380b97810a86a519607614b8a69b56321923031420, color 0x31805775789293a490a868572a649a08a893756421123031420, color 0x57951437685487b99427563ab180769129846a6021302132850, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x432159463a7804a9978632a785a96878564759265601132021430,
    color 0x3479807721669a585683415642a6704852789537a021301231860,
    color 0x432658913672057487943892a97587a4895948655601132021430,
    color 0x417a8079564364523a67268569847508714823a40a21302538160,
    color 0x093487334155a7294a5170a37a86362a807a27485681521021430,
    color 0x015a34897632495a6832a83019a289379650478a5641261021430,
    color 0x0238456148985a9794aa70356a783927a0879a485631125021430,
    color 0x065aa434383a0947826297833875272854a9247a5611156021430,
    color 0x014579a3832a87689a583017a783979a504267495641261021430,
    color 0x8a73078a681975633469a423781934a6594876455021102421630,
    color 0x08677681453437a939a45950a8a38a24807849575621125021430,
    color 0x05a884974a143968a67970381923a62a9042645a5631125021430,
    color 0x039738414a68a3296a5650738a596a268547259a5641921021430,
    color 0x2a657648a394059352a80936a79380459a74792a5611271021430,
    color 0x091459768352846253a8a739a38677805a42a7955641162021430,
    color 0x1a89456983a374866423973018a2935a495284a95601621021430,
    color 0x25a808964a750749836573652496a473861916877912012412850,
    color 0x897a346135995604a234878628a57649785478295601231021430,
    color 0x405679a63a93514757327589a476998052a834a10912601216370,
    color 0x18623a4947596a274a589016a53987a86494692a5601231021430,
    color 0x648598426409a73719628095a37160978547a3865612312032410,
    color 0x72935134a2087985a74690523758a08a759a98675641132021430,
    color 0x89634975a0278638a677a012a315910a845265a85641932021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2306] treecertify1044_2306 (by decide +kernel)

private def treecertify1044_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4782b299ab8051363745a698718ba49a3791978a5630541012340, (packedPaletteRows 14 0x1310074207a045cc00a5017140b89034442e205504468183404858810c20)) [(0x742898a137464a35a9537054862ab17b692395875610125021340, (packedPaletteRows 17 0xd4404a1025020e805330089103450262213108b84234122e088d042a81854090d9016c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2796a53758974b6429718538953646353812b05140201321470, color 0x17836817053ab34ab62b7a89a2867382a8b7156420641021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2088a7465124b36a345531761a6899487749a258b610203532410, (packedPaletteRows 15 0x16021f005550069403c80aa241511068420c121e085302486405b10298112c02)) [(0x2b17364879b0548a9a56495849827a3911852b375630215012340, (packedPaletteRows 14 0x2f80058803a805d102e8417408798044a01a1211084681834049d9002c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x427554364108b35987a2984b648765713b82565130172021340, exclude, exclude, color 0x413776a892785345258769a24bb19759b81a38b012043532140, exclude, exclude, exclude, color 0x94638926a8a7619725852344b9625b48374560a110703573120, exclude, exclude, exclude, color 0x4986453728a94368a61549a53656397189a5305120201321840, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4971758a1052363a49621a9769a48b79282369755630645021340, (packedPaletteRows 14 0x23005140219800c809e21150c0a8425c110e0491012b62043081d8116c02)) [(0x6978a343502864534ab295681a6974756b42679a7b10132021430, (packedPaletteRows 16 0x5c105540269013420ba0144c0164411202a8a00c422e0845030b80943101d8414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x25987634762a56a3b8874a38b4460717a54869b015132021530, color 0x437962280817aa45a356876a4585675298a3765110243032140, exclude, exclude, exclude, exclude, exclude, color 0x2b3479637348b5a27306284465b7a1a19b52797150512016340, exclude, color 0x5341903694568a95708438723a27849248765a4016125721630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4095a425b6a2376862ab7178237a23987a437546b610501315420, (packedPaletteRows 10 0x13400988099804ca01a4413202a888544086060d024)) [(0x80539a214572b87a79285b218a4ab83a94b364576710301431520, (packedPaletteRows 13 0xba009a803d0826601314098884c422620450c0b84814121e0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x463aa5289109386749a39758254a7a139275656110246032140, exclude, exclude, exclude, exclude, exclude, color 0x9837922a5464389374650537826a4671a745656180215012430, exclude, color 0x219483632b798859760b2719857ba5137856956310652012340, color 0x72364894917388a317b81a4a689243a2365470b120607926310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8692a9b35a404156417831927ab8972892a854765630531012430, (packedPaletteRows 13 0x118808c083540128405402a9804ca0264055140a8845c12120483012)) [(0x192431a79a1428568a45907856a6764a7b5674915630239021430, (packedPaletteRows 11 0x46082f004f480ba0114880a4047120b8815c10a20497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5b44825877832b37a959a2465140882b37a49b013712014350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4978a623b5a74695a305261356a754716249a56120931012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x809b78a536247a6b36414385a29b3645726b4917b910201712630, (packedPaletteRows 12 0x8d002e202308118088c012d2012880b28039103c420a2049048)) [(0x5084a622b8667b5435413b96b64794537925b3147810201312560, (packedPaletteRows 11 0x4e00aaa01340289804488224055140a89054442a2113102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34785998b60184715b627585692467a96825156740931012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71890242836a8965879907b441765b7013265b785643512012340, (packedPaletteRows 11 0xd008e4055140a86014242a09150443821340c1a0493012)) [(0x897223547633a9654ab097b1b476515b7a3519765610a49012340, (packedPaletteRows 15 0x46802310118208c0846022300455009a105d021a4405110288414408e088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0736b4481a27546951097a239186ba97a264365193285023410, exclude, exclude, exclude, exclude, color 0x2187346aa987943b0127a9ba648b766729a1b56430961012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a484736985b42a98573956b783247631b726380610201321450, (packedPaletteRows 16 0x5d004e100b040b8086a0454c02a501520218814c3026091304498213c0c120483012)) [(0x452a1b83698a54624b9b6a57a394687357b856290510201321840, (packedPaletteRows 16 0x4d004e1013020f8026a102d021e804f20218880c40a6180709088424c111e084d024)), (0x50ab6733697b542467a16453823b6473573a412bb910201521760, (packedPaletteRows 13 0x15a005c042e00a68811408a940148826281110898604412260893042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42a5769317a0957883465a286968a956a7891a256510142021340,
    color 0x231784985a6078649462397aa378949a86a947285610231021430,
    color 0x4285a59367107685947a27968394a9a1571a86256510342023140,
    color 0x81250363457a98637249186aa5894496879685140627031415230,
    color 0x7354865a29601278238799625458a39674597a584a10132016730,
    color 0x4027a93983551a76354852766a4583a97297a8347610102812350,
    color 0x46277353431a95985a6058675a71887622983a74a610124024350,
    color 0x124679851538a747a9509836a239674928a976456530125021430,
    color 0x72a19362a83649a1496818524356a82368a374560810709457120,
    color 0x53a992647a838749615380275445673a926973588a10612012340,
    color 0x76623572478983a63545193649a65a94785932140a10201412760,
    color 0x09278a473654985a4639602731865a401482a5616512539012430,
    color 0x24793783587a94a652441568589a367539a861230510201321740,
    color 0x172894a630394852467a4879895a79568768a5216530251021340,
    color 0x0728581926735928634974a63286297756856347a910104341520,
    color 0x083a49756486732a2574384a26654735aa3268179210102518340,
    color 0x64213547928a58041736896593a768a7448796125602135012430,
    color 0x08495272475975a6463836a535691a347629a4377610102312450,
    color 0x15372466285a8349387710a584795a76198215765603942012340,
    color 0x05a984135579646423723a687685a378a4a683279810102721450,
    color 0x3729568520986483174a18759563779a612487565640231012430,
    color 0x7814394510368a453a66a782a785936588176a255620142021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2308] treecertify1044_2308 (by decide +kernel)

private def treecertify1044_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0258a451489329b7493b878052b78973b056b95a5631142021340, (packedPaletteRows 16 0xaa801500aa6003280a8a054481e221510468811c301a084f03068095320298814c20)) [(0x4a7608b184a932653957485a72b672079a67b5865621145021340, (packedPaletteRows 16 0xae004d100e8415408aa010ca00e44011403890044426091304288181c090d8812c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4790a43776954654385836a28a80753936981a9121206521740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a1b4a948709736736825ba465607a8ba75b8265651142021340, (packedPaletteRows 16 0x3c4046040f0087802ba804d200a840328019010450261213084a8213c0c219012c40)) [(0x08ba3a7b3195720417879ba445625479a943b2856a21013453210, (packedPaletteRows 13 0x11c008a40450226805520238884c40ae1805084780933202d880cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa2445871966710aa09756563986457367549185132321034a20, exclude, exclude, exclude, color 0x423616859075451778439a96659784375682b8b021013423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32968091678b5496a72ab684456054728548b739b721103431260, (packedPaletteRows 15 0x1f000f04078100c023d100a8051300590154442a120f04898122c04a58814c20)) [(0x780602a1534796269b79ab73465b5642aa9314865b21103431270, (packedPaletteRows 13 0x11c003c2045402290114208a045500822093090b8425c112a0846c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0294587a3b609376987b58b5a5687967854135a112123038620, color 0x504689768353614b875494569068472398476a9112203732150, exclude, color 0x064425a7273653877809685b39860b1596b8356921147031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0768859a493953a85367417058b84263109317694921425021680, (packedPaletteRows 11 0x56201e900f4407a0434c01a5015090a8424c120a0487012)) [(0x0536ab9432185947248a56819b97a170539b536a7912428081520, (packedPaletteRows 11 0x61003021550049401c882e404d110a882342422084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4203658a42a7b096a4b876298539814b7846360112016738420, color 0x042756839586b14a9ba69486b59501a37a895593122180a2360, exclude, exclude, exclude, exclude, exclude, color 0x0a7876138975ba643598b4743826053ab139a3962112b021670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0698a73238a15906b593749a4a386b7a374365815912521017820, (packedPaletteRows 12 0xc0806011aa0054804a045c881e4051104a88124122e0611024)) [(0x03a7b96834525a879241602a48978a60b64b95185912541016720, (packedPaletteRows 13 0x15a003a8015100e8107402b98044a02a4057140b8883c4126060f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6805ab4896271059948127b95a9b463158467a0132031438520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b246a84577563576b290a89a8a8730267843a55631415024310, (packedPaletteRows 11 0x5e802b00834801a104d02225007220b9013c122a0485012)) [(0x0347b79a845863138652406796769470275a23985621518024310, (packedPaletteRows 15 0x56202ea0034209a045cc02a500920288a05c482e2217104b88154302a1215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9ba09575324716b59226381a6950a967364573412140376a520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09644b8827361438796a7964b5919078525317a85612253032140, (packedPaletteRows 10 0x308018104a804d009a4055110a8483c120e0603024)) [(0x038448772b3618954a6a7048674195a07285ba735612253032140, (packedPaletteRows 12 0xbc2056042e880742099105c502624170c0b8245c11260603024)), (0x34698b4b2043797851a97043a981058a9257b9185612253032140, (packedPaletteRows 13 0x78028a80250812810d300694034881a4043104b8605c242e108f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2148a39a87539276679345984a57081a5935168a5601642021340,
    color 0x027a558586763901a84346a99a88679a571364584912023137520,
    color 0x6129a3623954783987a87265456a8945675684a95001012472310,
    color 0x8635048a47670239329752975a45697a386a89565611142021340,
    color 0x013846a74a535789a97a296882697082369835a75621514024310,
    color 0x024aa37893270675864698a246597538a83596a75611142021340,
    color 0x024a319787250438976859a4689937685a7618325641162021340,
    color 0xa695092547878a326924542738284308197374568711506361920,
    color 0x031a40256488276939845789a2595a746a4698356721103531420,
    color 0x057848a84739325aa5362097a9737950829347855611412024310,
    color 0xa069083136759a387a68679245674a539923147a5721102421360,
    color 0x06426a7367583427485a185995259076338751a68a14201321740,
    color 0x09a4313573579872a95680a426487a9039a217655641125021340,
    color 0x30679455374756388451646829a91280697297430912103812750,
    color 0x129a3458476238a965a37780194569578a9386525601642021340,
    color 0x791365484a948273273a9a54a893587069a673525601162021340,
    color 0x90264386387a54926a737a52871780a6954a16380912103518620,
    color 0x1473465983a987a27638a0492a63796a86982a375601214024310,
    color 0x34a3769526015497a144806589a0917362576a935612275032140,
    color 0x62853a386207a9753a40874694839056817a86325641152021340,
    color 0x936577534074963a7541409249580a139a91632556216a2021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2312] treecertify1044_2312 (by decide +kernel)

private def treecertify1044_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x148a368b4730314879b6a6a1273958579a49ab785620291012430, (packedPaletteRows 15 0x5e2012805728079101c480a21170c068485c2102088f03088123404a18410c08)) [(0xa32494525a7085a413768b95679315978b47829a8b10132012430, (packedPaletteRows 16 0xac1036022b00874806a044cc026240d1082848341202088f042b8183c0499900cc40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x9284b5a43764813768795356918075946547857012132012430, exclude, exclude, exclude, exclude, exclude, color 0xa562899138539744733567861a0647854a56889120213062410, exclude, exclude, color 0x64451796b927423871a899b681786a048b4a65a310132026430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x769a239825b95a17345597438ab0471861b7284aba10235042130, (packedPaletteRows 17 0xdc008c403e021aa00d4806a2035020680512802884442426090104498212c04a18112c02)) [(0xab798a7251a5941b354497129b703578674329ab6b10234032510, (packedPaletteRows 15 0x56022b0091500ba1044c02224111088881242402088b0426640331019810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8270489514038a8967443567795a63369574a5a112092632180, color 0x817632436b314baba7a53295870547862ba5856740261012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa24035a79691031539886b43765b7958496851a75812042642130, (packedPaletteRows 17 0x15c00ac1056022b00854802a011cc02e208f0c088485c211a088302498095b102d8108c02)) [(0x2649a868a3972447985723b821605478613547a85610153031420, (packedPaletteRows 16 0x2c105e021a9007440ba043500a66013202a89054422a209704808225b102d8406c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa248709803638954ba64356756938b691b3580b112042652140, exclude, color 0x427a953a01678354b27694ba8537b6723b65a58160142012340, exclude, exclude, exclude, color 0x574365830189b37475696a2564897529487a1a8120231012430, exclude, exclude, color 0x7a48650349a948a22763b652a164858593a6156120359031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x654529a126803487ab2358b69a8b6746a9836457b810321031420, (packedPaletteRows 14 0x27010f8045a405508168109280491014421e20830900822540c1e0491012)) [(0x6458a6323541578684971b167289a074895365479a10321073520, (packedPaletteRows 13 0xd8086c0255400a9009408a98054482a2095102b8480411220617012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5280ba1b4538aa65b8463b4a166a48b13465798012013634520, color 0x8593757386029141437991865b87476985456ab210231026430, exclude, exclude, exclude, exclude, exclude, color 0x4728796348a05175ba023a82369027482ab8756315615012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x938b2a7652a039475649379846517938aa273865b810612012340, (packedPaletteRows 10 0x27004b42069402c88162401044a8213c0c060495012)) [(0x4b2776939250145885a63a61986682794129b4785630531012430, (packedPaletteRows 13 0x9a004c403d402e90174408a100d00a2440f12078845424020895012)), (0x379a461a9370859662485157832b5714924958765610236021430, (packedPaletteRows 12 0x3c105e012a900930029015c412a1815090a84204112e0483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92b7186524945a763548b76b5930457867364295a610312032410, (packedPaletteRows 10 0x27008f402b9801c882e404310888480411220611012)) [(0x2a79198ba245347936468797b5a04678548732698510312032410, (packedPaletteRows 11 0x5e202aa00b440aa015ca006210b0c068485c2102088b042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5981a6683a264594a56b46984082753a8921409123103543260, color 0x62707858a3459356847a98469b56a41594b7647012012612580, exclude, exclude, exclude, exclude, exclude, color 0x0896805a4ba5b39364467ba613928598a2543b4212014312560, exclude, color 0x80a23bb953906354647b586a9483b646b3985a0121021651320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86733b5923807519762b682b586456783a78b9315610921014320, (packedPaletteRows 15 0x26012b00454086a014ca02a4049104a8814c302e120908408225410ae0615012)) [(0x9a2446935287868ab35679b28350824b11b95a425630516012430, (packedPaletteRows 17 0x138809c044e01070049500aa40550206804f14048905c420e120f04808223c109a060d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3849753a67448695a27917a50746811a4569356220513013420, exclude, exclude, color 0x9a7694423837a463867287a40187957a4928353160213012960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7b9a4a63553094652b317a8467a0256872653179a910321721540 (packedPaletteRows 11 0x460212a0174408a045d009260132809910244822210d030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x257836344266783187a4679810a539a395b72b9015612025380, color 0x496a4837735642783516b8973a0275868b1976b510321021540, exclude, exclude, exclude, exclude, exclude, color 0x9830473670624498475683952135875a82b93ab126014513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x328577949130a4676549a281935a4568772684956510312023410,
    color 0x2319026495a7931863a7645a894a3486964a53190685021415320,
    color 0x023789a76494260594863a8731567697a85874965a15132021430,
    color 0x6a8752972589314a9684973476501748a25431788a10362032160,
    color 0x958576834340952a94387561a570246874729163a610123721450,
    color 0x742863419038479a36826765a39a158648974a2156109a2021430,
    color 0x2405961587a318767a9824366928aa73901365478610524345120,
    color 0x85a92a46738039743647945846571398a927386a5a10612012340,
    color 0x264898a6129350743545877951a045786a7432968a10312732410,
    color 0x198a2605379084a82349a1625a774386947859160635021415320,
    color 0x6557968360285421947a7639746741598482a3798a10312023560,
    color 0x19346421707685583a48a79a753a3784676451a36520521031420,
    color 0x8237249567403568459a3a9898a71748396365476910125017320,
    color 0x688243a14567a40327a36378a37567a8495148265601251021430,
    color 0x2678876a31509324328414764569436875a934726710512095310,
    color 0x873821995a26a974354467725a3035786a6478535410214032810,
    color 0xa88a7346327564254983879175214057a47169855602613013420,
    color 0x5439487350265463921874971687836952578936a610214027510,
    color 0x2376437a60485948593657a97218294769547a625610135012430,
    color 0x74489695a1a67395413376a376807549a8196a425620152012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2320] treecertify1044_2320 (by decide +kernel)

private def treecertify1044_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0139386a7487924649a8a532b2a7828a907659a75641613023410, (packedPaletteRows 13 0x1810bc040d201e8803408b8841c40ae0911030481244049d9016c40)) [(0x413b687784990a56268870a935942093b1aa79865621246023140, (packedPaletteRows 10 0x69003402b9805c882a204f0c078421b2029880ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08543653b8714a2798463746533682046498119221751076250, exclude, color 0xa3725692041784a9709a563ba9920453b946256151637032410, exclude, exclude, exclude, color 0xab3097468265a476b98359836283a9145739420112205453160, exclude, exclude, color 0x06a883a6451023746751a943677845a254a6819221031578230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab416597130a488949b0632567109846b483b29a5621253032410, (packedPaletteRows 17 0x7840ac0456012ea00f480ba2045082e810d300891034409e180f0907842440c1d8806c02)) [(0x397b659a150a484871805a2567104897589452377621263032410, (packedPaletteRows 14 0xf80078109a204d08268117300491044809a208d102a84253102d8116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74882459536a6b396782618764589793a6742b0021013732410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0847536631a15a4b9652805ab4576a6840371b863921732027150, (packedPaletteRows 11 0x5e022b00914808a104502124409202a8820c110a0613024)) [(0x06b64095342a59267848761534ba828594a983141921301583260, (packedPaletteRows 14 0x2f40158400c0255101a840d408b9805ca01e4417202a86054108a0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x047695a3585a963a980255483637810989a2729112632068150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0368431a259789a5674528473aa8091717a4879521302423150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0148749b47362a85957a53988a7370a94296a5475631215023410, (packedPaletteRows 14 0x2f10018400c080d20268417280290134501a1817090b84234121a0895030)) [(0x0b1384668577415a4a2a50179362974063764a8256213b5023410, (packedPaletteRows 13 0x158108a805d201e8817420ba0144c0222211108888234241e0905044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a8450139735864376a5467997362a84769a259221015427810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0792ab8153a65789b3809ab719249780523a64955641213023410, (packedPaletteRows 12 0xbc043d081e804d140388854422a208d0c0484234121a0889024)) [(0x0693837451a758b2829037178a6a8670432754a85641512023410, (packedPaletteRows 10 0x2b008d4806a103500a6600928099104c80ae0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b293aa56426b8963901a7b84859ab635749b56141253023410, exclude, exclude, color 0x09486853197796a3012891b6375408258b74956421652023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a44896737a0b8632968ab597678a95493465875621312032410, (packedPaletteRows 16 0xad0006042f01018041a0454a022441520248a014442e210d08438244c109e0485012)) [(0x34182b4a704195b73705b8956786784b5895b6725621362032410, (packedPaletteRows 13 0x78403c041e009284134084a010ca00228150c0a848342102088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x329876a4b05953601a7b56a807549a184a93556412321031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4839594781327aa4720869196353a7486672854a5601512023410,
    color 0x043835a8495926717a965078a9745179a05a16835621243023140,
    color 0xa138760628706295494536459a737294559743a88021016543210,
    color 0x26983a9570416845a805a7a72857a049893854a65611326023410,
    color 0x0293a87461478a35a62017a81957a5906958723a5641392032410,
    color 0x0567a94748a92481269436978a75618057a927a85631253023140,
    color 0x0347679748aa25498623805aa5795a60729a53675611213023410,
    color 0x6932407784154a2948a365a789603827695386171021105653240,
    color 0x03277451468289896950376a59748a705397465a56a1213023410,
    color 0x0967845a2345784392507aa826972940893742685611613032410,
    color 0x3984918a60a26565270538a218925a48997853425641613023410,
    color 0x65273464328903867810675384951580726a5978a912143015240,
    color 0x258234714866890a47973598a9162975297358425601613023410,
    color 0x70650595491a384234726385a7949837687241699812102361450,
    color 0x3279498854117a0925453aa3168643a579863a425601862023410,
    color 0x1274435a596864968379822978568072483427965601513023410,
    color 0x24a5714a83069468908a979378549078a87936a15612321031420,
    color 0x18a5963a50a7892978201579631907856352864a5641362023410,
    color 0x92367139880a94a74690a82718608a679758a4235641213023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2336] treecertify1044_2336 (by decide +kernel)

private def treecertify1044_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x23a4025894778b13768a0925b793a9b7a046ba975814132012430, (packedPaletteRows 14 0xe900d40289405c421a205109088423410aa061302468092b2029840ac08)) [(0x3b5a84748266791794302b78293a1942ab57864a5610138012430, (packedPaletteRows 14 0x2f8007880ba4035102e8417408ba01548826208d04868222b2029840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3a714891037294b390ba5148a27103a8b578156825245021340, exclude, exclude, exclude, exclude, exclude, color 0x83074a95621ab863248b537a947648919568a50115032427130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x974013482a3354a87b7293436576587a926b79845a10062962130, (packedPaletteRows 15 0x46202f02138081a801500a25015120b8880c41062051090a8183409099016c02)) [(0x467873ba5b43291a9012872a56b9357abb91a4765620451014320, (packedPaletteRows 15 0x26022f004d4806a2035081e601120278841c302a1207042b8095b201d8110c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x670397928652b7b6a92785468b534a213987548130012519360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68401747a215b9278a7283436573b948592583a45810062364170, (packedPaletteRows 21 0xd820ac0836011b00574208a044d00ae44132021890544406208310228601c210e0893042a8184c04a5840ac02)) [(0x7980174a22a362179b52734365736895a8a593145b10062368170, (packedPaletteRows 14 0x2780098089a20250222405711018825424120905042b8184404918410c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7a8b1637943197025866152429a385942a36756850417042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27055a863b913494832489a1a72b88a357b37465b910021415320, (packedPaletteRows 10 0xb100b5006a403d081a500b108684834212a0913024)) [(0x8a0553874261739a632467812756863954737465b910021415320, (packedPaletteRows 10 0x2304058088c0255402a90154409a105502264409030)), (0x54092a36a84165742a886731a235893674536475b710021513420, (packedPaletteRows 9 0x118107a103c88262093084a8244c11260491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1729368942a4a6a8917b2a768970728946a874195630136012430, (packedPaletteRows 10 0x2f020944029011c482e221709088245c0c2a0497012)) [(0x29b5769a637375598348a24745614398a6728a490810012412350, (packedPaletteRows 18 0x2f4005880aa404d10168417300a9405c881a405111078843c412a181109038212c0c06048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5942a36a85793376198619448a09548a37465a8120726075320, exclude, exclude, exclude, color 0x1380259786a948626a541a4757a643493561806723021415320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4268783a7b585437459b261b653061875957426aba10412062830, (packedPaletteRows 12 0x4c04552026805528099013c441e2113102a8605421220847030)) [(0x8ba46532695763374592761a79507849543297a89510312012460, (packedPaletteRows 14 0x2340058808c045d402e9017440ba0425009a6015280a910344212084b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x750916435287a52636a749834a6945637427a953b610012324510, (packedPaletteRows 9 0xfa007c04550806240310898424c112a048d012)) [(0x5404b6a36287962846395bab516895431129534a7a10012325460, (packedPaletteRows 9 0x11804ba8055022e601322088825c40a21095048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa564b537936b5789681438b9a42985a44a3b973110023421560, exclude, color 0x57495764543a91a92458a169384617263a87101120032632750, exclude, color 0x40b23734957574a6a845b86ba4715638568a26a120012812740, exclude, exclude, color 0x960258b7a4183958746756a837486b843567106123021415320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8624245439797a318670762556a31798654a5968a510132012430,
    color 0x6420279789a0847a39a43834567a581365913a678311052652140,
    color 0x4785956346172794131a68a26388a459656287a90910027325410,
    color 0x1230762579834a962a758185a6758946379658140634021415320,
    color 0x270156a984578649562a49718a279658a3737456361002491a520,
    color 0x7893267a6358a43146a629784560a8937592837a4510512012360,
    color 0x563429a4135759374027a689a136837a5a7295439a10412062510,
    color 0x25a808789a5474236579619a72636479841365786013021415320,
    color 0x57864953434521a36a28797961808769494873266a10512027410,
    color 0x4305892731948a163a698779a4658a63931675846027021415320,
    color 0x86752a9682a374429850469aa7518938567364575910124071320,
    color 0x92392476a74415753a8a10941469a637987a15925603562012340,
    color 0x2304369721a873a597156a984569875a36a832574710012582310,
    color 0x5168920a2371a924938a564a85685764a39654810673021415320,
    color 0xa607216739835a3544982654796653497982374a8a10012452310,
    color 0x240761336485826493957a5a987a3746595784267810012523410,
    color 0x1736a654849289264a32979857a04576171349865620813013420,
    color 0x605282487816927347195a486a73579a6173569806a3021415320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2368] treecertify1044_2368 (by decide +kernel)

private def treecertify1044_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa398b4268270176443ab710a58739270a59b15865654b38012430, (packedPaletteRows 10 0x2b08058048a801d2026600d28068425c10860609024)) [(0x14b072839b474896a86132067585b9b480769b185632136012430, (packedPaletteRows 11 0x56081e88094204a0154882a240509078243c10aa0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71293a4a8964180537560b718a376098476b769a5645531012430, (packedPaletteRows 9 0x3402298014a0262413110988454302a1089042)) [(0x3ab25476735015641a3709b68a7b942097596a855694136012430, (packedPaletteRows 13 0x78082a8055202a881140829800c880a220510828813c0c12048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0362794837a964a459318597b58a74906a8748565612231012430 (packedPaletteRows 13 0x158200c085e022a8407408894034880a21110c098244c10860603012) [exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x8b52427a7461ba730a93631675a70b84918a256634512012430, color 0x0a47929245b3a35ab829071842a518b30958a56713547012340, exclude, exclude, color 0x7984a337596428a1067453a5642905866257aa1108321623840, color 0x0876425368714b9339087a57917846b59854256231152012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07935045826a74b39a818a36a4819679b848463949122036217a0, (packedPaletteRows 15 0x5e082b01018043a803d081e804b280b9105c4816180b090584214122e0603012)) [(0x09315342ba67b4836975769b74b25480791b89136912286082150, (packedPaletteRows 14 0x30801810aa204d02066007280a8a05430161215048a8225410960609024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0182674b3315a64869797051a94b7658903b79865632241012340, (packedPaletteRows 9 0x15808aa040d009e500912028843c210e0857012)) [(0x39b06483575a49678451097a2963884a109a48655612237021430, (packedPaletteRows 12 0x3c103d10268057300b9405c881e28050487821340c1a0483012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6a268795416534733896593587057486574917a102201812430, exclude, color 0x7a84472695395b3641357583970376486718b39102201821650, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa98436a745251306649072a582a7920837a375866519145012340,
    color 0x3012076987431a6894585947974a54a85915a483a612203532170,
    color 0xa324593752618a198675794a7893485a1944a6726001032425130,
    color 0x749482aa3920683519a86209658a5715208735986531146012340,
    color 0x0284309576321784763a1a861245669a834387a49a15502425310,
    color 0x0854520395493a67473a7865869a5217846679837a12013612450,
    color 0x24489a53627045138676809597536056a94a92875a71132012430,
    color 0x298610937956744a72357a697854a0485363a521a016201421370,
    color 0x28aa037295064a947637924563a8945768a859760611032452130,
    color 0x4123289a76375a49839566408719758753193a655608216012340,
    color 0x65407852816832479a371309544a5a62408596a87912713036210,
    color 0x93264a738294580617483876a97518294757629a5601136012430,
    color 0x7658026938a0513298438576a459627a493647894912041317250,
    color 0x817a2492a53364937a51936838679450876698175604251012430,
    color 0x4258360370a57425839641577895137a681a74389016024126350,
    color 0x3244525a6785041367880a95a69310768a4582976a91132012430,
    color 0x8407592a765194178630165a295a77a8609a92875634231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2562] treecertify1044_2562 (by decide +kernel)

private def treecertify1044_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x0b845a6937526974643180277429aa7b809348595912531018620 (packedPaletteRows 12 0xac025d202e880d420ba044ca00a28091104882542106060d024) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x025a536bb65249848702ba478118670a64b8549712435017620, exclude, exclude, exclude, exclude, color 0x0a6443a62590868a78954147368729a197b3a39512315017260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36405a7294397246a5880256798b4670118963575612315013420, (packedPaletteRows 8 0xbc022480ae2091090b8424c112a0615024)) [(0x498735428bab5804a723097568107a56819a5b785621129013420, (packedPaletteRows 13 0x178404c022600a690134409a103cc01a2107090b8245c112a0607012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0345063857619a4779a419b26a954b2674385b4112203523610, exclude, color 0x47024b3896a5684873907256511795069567156231832012430, exclude, exclude, exclude, color 0x0648a95785a942677308516797b308487351656321125013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x98b3a2678a307426515068a27b56045a7435a8675614321013420 (packedPaletteRows 13 0x139007c404e042701138049c01450212804f280b9011c42060603012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x344a275309ba87b028195b3a790a8b189b54a56812351013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89b604a37097545877385a17a382a1634a4289614b16029321670, (packedPaletteRows 8 0x2c023540168417300b9405c80aa0845024)) [(0x046157b8736b0aba428357948a7a76483532489a7912015325610, (packedPaletteRows 12 0xac02251026810b4026940348086240310838601c122e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a3645698059a7a507839b98a39108646892b455643215012430, (packedPaletteRows 11 0x16200b01034201a040d0092501520278905c121e048d012)) [(0x1b6a82597907548a70798539821420a8978514a25634135012430, (packedPaletteRows 11 0x15202e8817420ba045d009a6005280690154442a2113042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x728914035301a48634a761a978662579a54976830615024327510,
    color 0x08237594847602196a89627a1899157a836a94876524316013420,
    color 0xa83906253267691a2a7425786978205a986473568711304543120,
    color 0x7aa2983456280369357930862570147586895a475614216012430,
    color 0x32807842873a16945106977a52854a67849a73586596321013420,
    color 0x20706783489a36629854a743657a917855843a299711302a24160,
    color 0x548a07937218549a64635139546078634786419a6a12201327850,
    color 0x20389596467241987765a443765a4078585473920a11302523160,
    color 0x76420a9531805237348871496437898524683495a912061561270,
    color 0x91382392758a584367573068196a7746148a26955604215012430,
    color 0x360a9172378952047984835a546572984648a5798012013463210,
    color 0x42a24789364689057593768735135a8741a876455601126013420,
    color 0x712426a64379329a5189a78527a370568a9548165603451014320,
    color 0x2603756375290448183967981a77485696973482a015012423510,
    color 0x4672619a593718354258368495aa8965752183676a01042372140,
    color 0x93067843618495a7407a256358749570875842695621132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2592] treecertify1044_2592 (by decide +kernel)

private def treecertify1044_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0697541b71650353876472ab34ba728b4a186345a912385082170, (packedPaletteRows 9 0x18100c0235201a811330099104c80861809030)) [(0x04b25836956ab78359a370a6a436918930b9a7357912215012860, (packedPaletteRows 12 0xac0425401290094404a1044882e404510828812c30060493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x509a63435278148216b4976ab8518076573625986041203723140 (packedPaletteRows 12 0xac802e042aa013300891054502a2115104a8811c240a0909030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x6b207aab748928ba4691b823564a86b9984a603125501615420, color 0x6a90674b8534739a58127b510729652476b9379121403532610, color 0x94a74637534546987896b256160583639827580012217512340, color 0x87a7680394a32459601589274a0957148a56756251326031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x056358a4b9620a28bb798a74923a846b313496858912015315620, (packedPaletteRows 13 0x17810ac022d201e810d22038883c4212180909078244c110a0617012)) [(0x0b62547a61620894348a9284a9337659873598415912051317620, (packedPaletteRows 12 0xba805d202e88114087a0134881a4045108a86024240e108f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x792ba2607a8374258361369b863745498673b5b014012362410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x215643a358149a42778065b3697068751a7865244501234726130 (packedPaletteRows 13 0x138202c044d082e810340299105c42221811048a8214c0c260495012) [exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x423a35984154b758976a795b82467979b41a3ba001123823450, exclude, exclude, exclude, color 0x7964902344152758a69897150685733267584a5103214826310, color 0x5486376a596b842796aab6178054371a9b74879021102a21460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2460bb2a3749389529561789a757095b4175a86b5614321031420 (packedPaletteRows 13 0x158402c045d20228109402391004500222150c0784244122a0893012) [exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x06a282a45489a7170923975693a876753689a56214531031420, exclude, exclude, color 0x8b295aa14393749783539ba80458764b9a7617a102201812430, color 0x6836952745a271084a94375679a8042463987a7101352423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3a4781308794925438a056719a640675829684a76556132021430,
    color 0x08941763627a046524a73258a6958598a61473568a12013593420,
    color 0x733507a6a2a917492638469a546068437a2659879811502425310,
    color 0x8453580a9405673749a765672a821983676a32980912014612350,
    color 0x23414903656489a6350874672a9a675329a735867801128521340,
    color 0x0448126367546a53995762596a87805242385491a712301931460,
    color 0xa93248270a936458306a9743756970581258671458113520621a0,
    color 0x05620757656918a3174478a99486738a4053a9468912231432570,
    color 0x7695a073585264a1482489632798337a613864976402104317520,
    color 0x357031949802679a852698346455478962876a45a712013453210,
    color 0x7549418342380562a35a788a6741836975932671a601265021340,
    color 0x06a3084472516996a982a5542736795a473a95818912301517620,
    color 0x687435034195562411976a279a6a2674994768358501025327410,
    color 0x92314a41639784576658234367558a30127a534979017a2052160,
    color 0x893a536604751836405827a9861470a95715a2865624132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2688] treecertify1044_2688 (by decide +kernel)

private def treecertify1044_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x5ba4282910657363859983742b718148597375467910026361520 (packedPaletteRows 9 0x9500ba405d101a8411280a9105480922113012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1a26658303b574819b870239789084677594656324512012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a4538910469a65a9890a53763b7048229461585623125021430, (packedPaletteRows 11 0x5e010e901520248903c422e209708478245c111a060d024)) [(0x0a63195b127654b2978190868694896057142a85563423a021430, (packedPaletteRows 14 0x2f0415480aa2055081e8053280b91034808e240f10228245c0c12048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x79859a306a2235480861969b190486a41659356421a53031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x546288b940ab3537494526b86a4a3b68512a36987610012512340, (packedPaletteRows 9 0x138105c042e008aa01128098885421260615024)) [(0x6948728560a654374523b675863b4938513452b8ab10012312460, (packedPaletteRows 9 0xf8082a404d1026811340288905c411e0917024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0ab2792578a3153467906a37691485a09612a4785643152012430 (packedPaletteRows 12 0x9a405502265003220690144500a22110c0484244121a084f030) [reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0xb565a59607331ab24392727684764ba5473569a120013416520, exclude, color 0x25899843476473ab6256375901478676b423837150312612450, exclude, color 0x2a58274a317869b584a89ab7735a9464b978106310021415320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2854737093b4765b31b568a4b869365826728153b510021621740, (packedPaletteRows 11 0x160212a0154083940244812221510898824c212a090f024)) [(0x47613370658493286a89658b65729753b5a83491b510021921460, (packedPaletteRows 8 0x4c1016011e840f402590154440e1215030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x25783751484516184696729b963582a94856343010724627510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a568312496037879324918a754980876a437456a410521651320,
    color 0x62824387a0397445a3957a984659a3587a1395627910012612340,
    color 0x8a42831280546737472965a65135734a694657836910012352410,
    color 0x2745a864240a1a6570963871825a08594981a4656533216012430,
    color 0x569633702874219388745aa47153a56977826a394910012526310,
    color 0x23964957960a857a230876a72530a784918a46595641126031420,
    color 0x63291a67807249528a748a29359287985a3475368a10016536720,
    color 0x4738579a8138a6941632105768245729aa5396785602641012340,
    color 0x326a929a308735841a54a789546578493938724575100124123a0,
    color 0x93847a546278593824961a7963a1487066215a475601532021430,
    color 0x2749132588460a47378a45a39575a8136658a2930916012372640,
    color 0x6897aa2984564971235078215898463a517359865603127013420,
    color 0x560684725903a27618a7639813643a57837259847014012324510,
    color 0x2a3789a40896346870765193a2789045a62574185615231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 2816] treecertify1044_2816 (by decide +kernel)

private def treecertify1044_3074 (α : Type) (reject color : Nat → α)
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
    color 0x045726359879840a6758aa3861491165379364578a2102a913520,
    color 0x75302879a5810a3784989645654a846539736457a421021916320,
    color 0x28608a53a24397543767026817645a938019376a6541512012340,
    color 0xa05908a3759a744793681465763582435686913a3812021421970,
    color 0x759381a5386297259a4a218394623607958365474801401761520,
    color 0x737486a943813a068a453295a6a59277259619875602846012340,
    color 0x797208654a305978836a9683255a44657a1a54693912012412780,
    color 0x78a62a54387146053594892a98237274a96a27865601531012430,
    color 0x645781057939a036326a0985865a2235a84374560912719a27310,
    color 0x5132509a27491386a7474a896837a978143463753901625865120,
    color 0x8a65047a8359879374a081962436a479602793646912521021780,
    color 0x473826894172352478a5a6219267aa64785365478901301516420,
    color 0x82038695273a64314a505478926a8187306a39565647215012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3074] treecertify1044_3074 (by decide +kernel)

private def treecertify1044_3080 (α : Type) (reject color : Nat → α)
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
    color 0x28773545a861076495a08927a8994075146912856531632012430,
    color 0x0298375569aa487436a91078365a7240948a79656512631012430,
    color 0x045819637a870457a93367547a92456389a684516912021321870,
    color 0x26738a46318397597a196a144653a794685a94627001502452310,
    color 0x398705a84a6057832365956174469673948874a3a912021421850,
    color 0x8729876295447938a34953506862a47611468a575601215012430,
    color 0x8a9326478426598343a65a5929a1406789a587465601215012430,
    color 0x397608a736225148932489a65760634a884a6531a912701417320,
    color 0xa81483a23466591954237056697957a4874956185602123013420,
    color 0x8082074a6a5634549713769a9a7769283635a8924912015352810,
    color 0x7a985341747265924836819a1a9819a0725a14875603532021430,
    color 0x30295234a89a656a793978657a3a04871156274a5641216012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3080] treecertify1044_3080 (by decide +kernel)

private def treecertify1044_3104 (α : Type) (reject color : Nat → α)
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
    color 0x017326a652487a28579086a358184970a9a834615641326013420,
    color 0x0a89a463767904598315644657a243587798413a8512021321960,
    color 0x8732964929743a3645a837293a640678516a4759a501201812430,
    color 0x937206853a4751a6867a649164839085724729454912301513260,
    color 0x7823569245397a8645a63078189734859a9872455601216012430,
    color 0x727805954a195623a8648a27938064873638a1493912105471620,
    color 0xa851829924a76043463a873795a6407852a837965301312762410,
    color 0x7842739a39548741635068918a66948a518a65975602123013420,
    color 0x976204559a578434a6813784639479a35531a7640912021361520,
    color 0x4923a24685a867374179a5a978378594665942188601201512430,
    color 0x9207a32850164a6988769a79a38a5967418465925643132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3104] treecertify1044_3104 (by decide +kernel)

private def treecertify1044_3136 (α : Type) (reject color : Nat → α)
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
    color 0x605a1983787527534786494a63952064894a65313910321421570,
    color 0x1726a38940978463590357a97282706495a198626543815012430,
    color 0x80742912968784a5467580393426a63a798743569610125351720,
    color 0x787628a4593376a8153230769125898a41a624585604516012430,
    color 0x949351054382a6738698269a645687a35a6238750710412524310,
    color 0x9a2687923484597a214268876321407863984a615601375013420,
    color 0x868294a5214763673a30854571907568436928579a10213572610,
    color 0x205396146475a87955a874635a197038282974a37410124823950,
    color 0x5802a2a93a0842369154687968468549a94a56370631021415320,
    color 0x9026a387568925847a796179a31804a5943195a85614326013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3136 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3136] treecertify1044_3136 (by decide +kernel)

private def treecertify1044_3200 (α : Type) (reject color : Nat → α)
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
    color 0x6935637a25747a824179565873640863524651838901201a21470,
    color 0x6a30594369058489a5327a565617a486731392687a12012812950,
    color 0x89463083626754429a71745858493a796a9671837501201321640,
    color 0x694207836039545643aa935884a456781781a9628a12012512630,
    color 0x8a8169735536044729347674a899256a82973a816a01321021540,
    color 0x4062015978593454aa8637348976745a353a87627912012382510,
    color 0x67817a0348452a75646379842979256385346891a901021321570,
    color 0x674853623574897a415a7657938486593a2481699601201321470,
    color 0x9178a37785045639449567652392465388245961a301021621870]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3200 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3200] treecertify1044_3200 (by decide +kernel)

private def treecertify1044_3328 (α : Type) (reject color : Nat → α)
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
    color 0x42695649882a655381238a29a92310a8396674357510104314620,
    color 0x67a2497431590a8419541957a2784763a395267a5603265012340,
    color 0x4643179288692a9a837a8542645578306257a9360210172561340,
    color 0x39146784a638958a935a26a973124860715627485602175012430,
    color 0x4399225967318467368435823560678545784691a410201512730,
    color 0x760384567a03a8136875942a847539a4794357610612021415320,
    color 0x5264847a96536594338a5782a97037648748a1299710201321450,
    color 0x679349780765a542808a1927a194906a7921a5475613235021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 3328] treecertify1044_3328 (by decide +kernel)

private def treecertify1044_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8552046a9827207936a987492a37318637568146357a61014314520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6146] treecertify1044_6146 (by decide +kernel)

private def treecertify1044_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa998628a23547435931674450781a476968a87123a6560215012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6148] treecertify1044_6148 (by decide +kernel)

private def treecertify1044_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x98733a06a6754729324615692875465084a98239714051102418360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6152] treecertify1044_6152 (by decide +kernel)

private def treecertify1044_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x9579374863a21a60481349256a825942a8752481657560136012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6160] treecertify1044_6160 (by decide +kernel)

private def treecertify1044_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27a06219365443608473984255a9878459a67986a53051012372610 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6176] treecertify1044_6176 (by decide +kernel)

private def treecertify1044_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48a427697a239841256436058593a18356a991a5367650127013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6208] treecertify1044_6208 (by decide +kernel)

private def treecertify1044_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7a86486045078136397594378a527929a6513254961501023124670 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6272] treecertify1044_6272 (by decide +kernel)

private def treecertify1044_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x76492a32858195aa35142786958a379467081a48965650132012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6400] treecertify1044_6400 (by decide +kernel)

private def treecertify1044_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8672a5a9723056893164180372a93707964a51478a6654291012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 6656] treecertify1044_6656 (by decide +kernel)

private def treecertify1044_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3702856a34809651368498375795a3a17849251a976564216012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1044, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1044, 7168] treecertify1044_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044 : Classical.choose (branch_form_goal 0 4 [524, 592, 1044]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1044] [1090, 1096, 1216, 1282, 1288, 1312, 1344, 2066, 2084, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1044] [1090, 1096, 1216, 1282, 1288, 1312, 1344, 2066, 2084, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1090])).mp certify1044_1090 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1096])).mp certify1044_1096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1216])).mp certify1044_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1282])).mp certify1044_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1288])).mp certify1044_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1312])).mp certify1044_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 1344])).mp certify1044_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2066])).mp certify1044_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2084])).mp certify1044_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2096])).mp certify1044_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2114])).mp certify1044_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2116])).mp certify1044_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2120])).mp certify1044_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2180])).mp certify1044_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2192])).mp certify1044_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2240])).mp certify1044_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2306])).mp certify1044_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2308])).mp certify1044_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2312])).mp certify1044_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2320])).mp certify1044_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2336])).mp certify1044_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2368])).mp certify1044_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2562])).mp certify1044_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2592])).mp certify1044_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2688])).mp certify1044_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 2816])).mp certify1044_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3074])).mp certify1044_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3080])).mp certify1044_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3104])).mp certify1044_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3136])).mp certify1044_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3200])).mp certify1044_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 3328])).mp certify1044_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6146])).mp certify1044_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6148])).mp certify1044_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6152])).mp certify1044_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6160])).mp certify1044_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6176])).mp certify1044_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6208])).mp certify1044_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6272])).mp certify1044_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6400])).mp certify1044_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 6656])).mp certify1044_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1044, 7168])).mp certify1044_7168 ht

private def treecertify2192_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x710942659186a04a4b6ba7346570537a91425439b831252732160, (packedPaletteRows 10 0x6881330088a044302209110448821340c020294c40)) [(0x0154836689264937655b0a947253724b089b9286a831271071350, (packedPaletteRows 13 0x138081a400d042260092804901444422210d084b8215310298114c04)), (0x085726453817934a184a5b34795b6401857925b86831262072130, (packedPaletteRows 13 0x1840bc0245022e808f202a8905c412e1089030a8122404a58816c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b47466194850a976a219a585b92a5b7403a8975631231031420, (packedPaletteRows 12 0xbd004e081ea01140879805c882e404f10848603421120853024)) [(0x078325491768374472681893a5b62b0695739ba65641251031420, (packedPaletteRows 14 0x308158086a203d021e804530089404480aa2117104b8425c112e0497014)), (0x0a15726814b4806674a54598387459857162b8a75631232032140, (packedPaletteRows 13 0x17840aa8055201a8415410aa043cc02e28170c098425c12260893024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a72468b11579664198560ab58769350b89a3474821324073120, (packedPaletteRows 12 0xad004520168215300894014482e211704818222c0c1e048b012)) [(0x0b57a549182547674a3619858ba3602489767a344831201231650, (packedPaletteRows 14 0x2e9017440ba105d042e808d40259403480aa2215104986014120a0847014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x07465791a7ab3429614956a5a56479b0b954658231231031720, exclude, color 0x06729554a857314a6714bb8a4650b91a92b45a8331262072930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x934984216a296137521a84655784b396a968470023501514320, exclude, exclude, exclude, exclude],
    shareMany (0x0417239968a5701ba88a69745a65684a9103968b6821323073120, (packedPaletteRows 13 0x158404a402510128209402b9105c480a210b1045842541096048b014)) [(0x4738b199378057a658a407259a407a5b349184955623121041320, (packedPaletteRows 15 0x5d401e810f402b9801c882e280d120b88814422218110488822340c1a0495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b78a552a7641b347274aa46b3150348968ab48612302362170, exclude, color 0x077a38135426465186984a97960458a75649a68221301571230, exclude, exclude, color 0x057359a1325a4764818758492660932494b8648731201261350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6848325219075925b416075b96470496835ab368b531421081320, (packedPaletteRows 12 0x6d0036081f00914208a043d012a804920278425410a60615012)) [(0x017325468a9078729aba73a598248769350368a95641251031420, (packedPaletteRows 15 0x56020690034103a0114c01a500f20298a05c441a1809084881824092e0297012)), (0x586ba24317075285361407b2754706398454b5689731621081320, (packedPaletteRows 9 0x155008a0454c02a2815120a88854422a2097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x02374892466a59758a37465967248065719a89356511203134820,
    color 0x413956869220a478724974a53957887a639a87965602131031240,
    color 0x837540749893a56158946583a4809265174a62477021203132980,
    color 0x9132526867387594a987a55648267845019759a6a401213036720,
    color 0x574a30892426158782357a6934a8096a7344a7360812101634250,
    color 0x043347a16798467295810aa596378a45036956735621251031420,
    color 0x023446587a18a0537169a97565819795864a04765692132032410,
    color 0x014379a6a889324785a7093528a985470a3469785621251031420,
    color 0x365a28049836554a6980737624a47156089a95760911243731520,
    color 0x014788949856773294670aa569249376a583a6495621231031420,
    color 0x04984a5863263853754978365376965904782645a912101271430,
    color 0x032494aa61382048796267837586a9587a04576a5611253031420,
    color 0x0463459867387249732a180657a79a65043a94675621251031420,
    color 0x03244696a5894a7372a579a57827890456a987655611231031420,
    color 0x6084496942753863753276a861929807145571480712103532460,
    color 0x04a37598149a6479261803657239834a0563a6495621251031420,
    color 0x05416956983142347a8a71598277a085269378a5a714203235410,
    color 0x04a349a8397144716526981537a785a60936978a5682152032410,
    color 0x738429718a48509672949165a56824567383a5675601231031420,
    color 0x508763a1a935896a4658714295446705298946a50821301271630,
    color 0x50a73652988641a764628a748a9051943879a1744812302372160,
    color 0x9364729168a8527456a158857a24850a93738a695601231031420,
    color 0x8327671a902a865a741508a769508459736395675641231031420,
    color 0x9416739a078a6784328a066a794403859a7a18545623121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2306] treecertify2192_2306 (by decide +kernel)

private def treecertify2192_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x429813b3750769b62845b48795b647583b6a17895630121021340, (packedPaletteRows 10 0xa81054042a0134882a2055042a8095310218414c08)) [(0x2478739a86089a369a48b6479521b3176291b678563012a021340, (packedPaletteRows 12 0x4e00252012880940879805c441e211703038125c0529840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa56767a465923b251014723b5a4357689ab65b7140231034620, exclude, exclude, exclude, color 0x93875926b6417979802858b76aba8537ab28656150132032410, color 0x50697149a73b6325b389414b358524977149ba8220106461230, exclude, color 0x9731589372a8846a201752a8654a5698a439656650241041320, exclude, exclude, exclude, exclude, color 0x79804a67120638943786a3829a4a9720a8b4756121396021430, color 0x9845697986a4834733276a67218a47512345807110503512460, exclude, exclude, color 0x287b9b5097836b325a29887965358b971672556430141021340, exclude, exclude, exclude, exclude],
    shareMany (0x5468617a8307526798239a342a997534813a6587b820141041520, (packedPaletteRows 10 0x128055280689034440e21150c098425b10198114c02)) [(0x516a42338907385746659a84ab997a2b82398167b820146071240, (packedPaletteRows 11 0x2e021700434081a0254c02a404708498125b10298112c02)), (0x51634a679b0732a8b367b92459692387ab34a792a820151051360, (packedPaletteRows 11 0x2e0086a0114201a0124c01e5009140489024442e084d030))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x23856994603a4872ba5898695b4756abab85665140121021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45671ba4706732538ab83624b85a7317935b638220191061720, exclude, exclude, color 0x79354a6a5364872481663a78b652372158b7306140201231540, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52b77a94760635a938a6698714637a598138329a3810212012560, (packedPaletteRows 10 0x17400b8204a405cc012501722089013c40921809084)) [(0x693524a4360a8b553b48b63a87a63157468ab5647b10212012530, (packedPaletteRows 11 0x46020aa0134809a204d082682134089a021440860497014)), (0x58672531a9a679393b583617b496873852a48a290810201271560, (packedPaletteRows 13 0x158409c105e0222820d280691024808a2109102a8242410a60487012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x970418356a260496a3578459465357a26a716932b520171921340, (packedPaletteRows 6 0x2a80551023842440c220291012)) [(0x1b978544a52a768684a20175a1979143834819565630236031420, (packedPaletteRows 15 0x4e802ea0174802a2035082e8217404ba0144c026501322088843c210a090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43672a589a7878619091aa6584a935932a74856110232032410, exclude, exclude, color 0x49272487b68459a3697157923850471935b7656051236031420, color 0x98476bab57415857802866793476b528564b756130132032410, color 0x356b488350baa5193085b46527b3649463b8a7612a121024350, color 0x285374647a72189b16805625947b5648865b449130132025730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb895763437362b55420493a3b8915607828965476914212018530, (packedPaletteRows 12 0xbd0056022f004f5008a40550226501322078a004441e2115048)) [(0x529737ba3506489b6589631489765738b43682577810212012590, (packedPaletteRows 11 0x4e802a9007300a9404c88124047108488154301a1089012)), (0xb865793437372a55420463937861560782869547a614212018530, (packedPaletteRows 8 0xbd005e102701178028a403488022213048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x70954b5988465762364467893861576b57928a9120102123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x827931564b075ba964456896a2456a83b148396aab30121081320, (packedPaletteRows 11 0x3e802301054802a103ca01e440f202b8904c12160489014)) [(0x42b8315a79075728a9946586a2459b83a1953a686a30121081320, (packedPaletteRows 10 0x1340098204c0115202e600f220b90154301e060f024)), (0x278431652a076b8574465a9a8246a48391643958a930121081320, (packedPaletteRows 14 0xb040f480ba103d041e810f4047a012ca02e441712058424c122e060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa07588274669a235a6731469a4246571831849569410203138520,
    color 0x32a58749470985a74932a395821a74653a775a486510129031420,
    color 0x2438a899530523a74965a6727a83786a96915a785610142021340,
    color 0x4a375249612047a37829951978585764a681a5375601283031420,
    color 0x793865924a48165a67027539a87587a36a4752986510132032410,
    color 0x4197375689827254860589a26459a563287321965630141021340,
    color 0x362a13747609a4574958a496958a685a732816355620181021340,
    color 0x793a451a696519897804751286a2a73688425a765630124024310,
    color 0x349713650a7286283aa287986747a3694841a9365620191041320,
    color 0x2398a4570725873426a6989578a8126976a857935610143031240,
    color 0x36a59724a868249524782953798a3853796463570710101361420,
    color 0x37651844390453872689a95498462795689137625620171021340,
    color 0x45a73819a3236975876282596457948366938a470210102461350,
    color 0x3a2713679a042a36984752a874695873a82639575640181021340,
    color 0x4759a2879491875364356785a3626345868425310610201312470,
    color 0x4719865a878199213a047565a97253a7873284565630124024310,
    color 0x4378546586974675499a133982a2763a5a1698570510201231640,
    color 0x2337246a08a4764289a4879a8767983a68976a235610191031240,
    color 0x267395a3460a765a7193438585a7369784a852975410212012930,
    color 0x24479357a903564389a768457a9865a17a5162795610212012340,
    color 0x754362534720695a9489369438708635758167a4a71a212018590,
    color 0x2367179354a38896540957a248798752675136985640121021340,
    color 0x291454780538682a76a695948a765a23878163a25630141021340,
    color 0x431873a80476575362a6989745885634768153a45620121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2308] treecertify2192_2308 (by decide +kernel)

private def treecertify2192_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x025b738a874715264ba137029a8864a305b564981832161063520, (packedPaletteRows 11 0x4d022e601728078903c411e20490c048244409258412c04)) [(0x02591863974735864b57a638b4a761059348796b5832128041720, (packedPaletteRows 15 0x6100a9005420aa080cc026441511018815c12120855030a80a5404a98414c04)), (0x0329481647287a5b498775021a9a76b80598194b5653132021430, (packedPaletteRows 16 0xbc1056010e9007420498034a02e4409104686054210a0855024a80a3c04ad8812c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x045a2073478a346718a75b74260491831985498623195152670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034749b1b8278a9a15850962595a84072b87934a5621313023410, (packedPaletteRows 11 0x4e012f004d40849803ca012240d0482821440c2e0254c04)) [(0x015b6787864761939a9258a3883402a7628a94575642135032410, (packedPaletteRows 14 0x308034201a045cc01e500520268904c441a20490c0980a5b102d8094c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x56071b429b63a73a4a90b9b574b096147692508223141561230, exclude, exclude, color 0x3146297a88358939765564405739682683574a5071212042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05973967a42684964728b205a65154760988b5744812313013720, (packedPaletteRows 12 0x9d001d4016901741089015c440e20450c0a824340c060497014)) [(0x0a4713675285294948572786b6a564087193846568123130a3420, (packedPaletteRows 10 0x308138209a1055042e811540499102c41220905030)), (0x038774ba8625964146294507528967ab08363879b813214013620, (packedPaletteRows 8 0x9c021d202a5005140a8604c21060489012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x932ba74280a1b7894a7036b88064a9b27a63b56142163032410, exclude, exclude, exclude, exclude, color 0x067014835a69a426997185847695a8348947348213201371620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x509b2861744697a89475a50636579601b6725419b0312321324a0, (packedPaletteRows 10 0x130811820aa084ca02244151104822440c22048f014)) [(0x3196762a586504b472a55806ba808123728b4a718041235731460, (packedPaletteRows 10 0x27400780299804ca0264413202686054211a090b012)), (0x0a157688344280937594625bb169b576028761595643132021430, (packedPaletteRows 13 0x15500aa4055102a8415410aa0455009e600f110988244212e0909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0267a4b851163549464b1557b7560b983b4832793813282072610, (packedPaletteRows 15 0x6102f0055500a98034a026440d202a8a04c482a2215104a8810c121e0489014)) [(0x0a673485941670b8b54b97954756b8940b4396822812353073610, (packedPaletteRows 14 0x2f0055500aa4055102a8215408aa0255009a500d22018a00c30060911030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a95160b27378237a958a445679386a5064183970702121451320, (packedPaletteRows 11 0x46081b0055480aa045500a6500d20238605c2112090b012)) [(0x01a8436375709239788596564958763406743582b621412025310, (packedPaletteRows 10 0x2b40138041a400d08126015280a91054809e090d042)), (0x390676aa725b8671482305b811504b6a848215368042173532470, (packedPaletteRows 12 0x3c104d402690134209a084d0226809340218822c30160905014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x05145671467923968a835198a7809562423a7856a614203234710,
    color 0x597640848a78a562a6343578843031652746374aa012109231680,
    color 0x3540768985160a4893617a026785972a82814579a042131235460,
    color 0x48315a62747918a674856a956a0948532382a7455602137032410,
    color 0x376a9085849746aa5723794a804259186659243a8012103132570,
    color 0x306a79874283549756980365724a58017852974a5012163132460,
    color 0x58240a53472798578361a64295140178a59a79686913132024730,
    color 0x9a6a014758249a6529548783168054739328965a4017102728610,
    color 0x9268795a048275a4966108835130a69753751469a041232731480,
    color 0x38456957160582918a79066a907392458587912aa042131237460,
    color 0x35a90a82966a843487267259569803957a4473569612101471320,
    color 0x591aa48819048273724665089356549a143a57692071232631480,
    color 0x56971a869a047987842682055430752a9291456aa032131531480,
    color 0x5230975198283076a178694568743695a7384a52a901412624310,
    color 0x03562714283894547395a68616980375472a3968a715102462310,
    color 0x3a95497a144671638a570926a8752694a79465236001213235410,
    color 0x6954068628314318a9a5747498074562943a92769a15203235810,
    color 0x65047a96380644769898028a72374895a79485235012151231460,
    color 0x608734aa852591454729928a4a776509814395a70812303173520,
    color 0x2974159a466a345957a686033891a984743a18755602125031420,
    color 0x408736968aa63429387a54958057a496224167595812301217630,
    color 0x1a8439a5293582983776044569378645aa5461786802121041320,
    color 0x0624561918967935785a06a758937504137219487041232832460,
    color 0xa5174792042965946a250886a9a08453646195876032131831420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2312] treecertify2192_2312 (by decide +kernel)

private def treecertify2192_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x095242aa3967451875160974a32368950a75189ab831281063520, (packedPaletteRows 15 0x4f00268109300291024441e2109104488154301a090d042380a5b10298116c04)) [(0x04332658a76874179a1578b518a9780456aa29b65641292032410, (packedPaletteRows 15 0x6102f01138044a105d02225007220b88454409a181308468241b100d8106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5704493b77a9861093b641b596374058a25b428132162563710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a7496169254089a267b8841a67682a940b83795821313073210, (packedPaletteRows 11 0x5680126015202488844421220450c0b821340c1e048d012)) [(0x0a47938856368746435207b495a15647098756242812312015630, (packedPaletteRows 14 0x2f0115500aa4055082a8217408aa024cc0262813110b8844c408e0903024)), (0x0139896a27678a5935450825674ba7580497813b5642121041320, (packedPaletteRows 14 0xf4017804aa405d010e600728088845c411a181708468223410ae048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x087b3a65b26978a52971475375609b1a956aba8312312015630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0184247a7938a06693786bb568949b78097265435631212032410, (packedPaletteRows 12 0xbc044e0086900340889404480ae210908438243c0c120493012)) [(0x06a328571448706b3995b8159633a596087b6453564121b032410, (packedPaletteRows 13 0x15a002a8035040a600f280a9104480a62205108288214409e1093012)), (0x09632a971448709837a5b615673365ab7b72a4535641212032410, (packedPaletteRows 11 0x5e00a284134109a044d009a501122069015c10a20611024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01674825b436597a4587a675825608479b4387a29821313062410, (packedPaletteRows 13 0x1840bc010d202a841522069011c502e2045084b821440c2a0497012)) [(0x0ba74a96548697a98b510735b7548902624756181821321025430, (packedPaletteRows 15 0x56802ea00d480ba085d012e804d280a910548092280710888603c210e0913030)), (0x07472355a6156b484aa806b6a965a107434918756821323073120, (packedPaletteRows 11 0x4e0106880f4104980448826209308498224409260295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28a431642b0769486597789245670a8341963458b735121081320, (packedPaletteRows 7 0x56802a6013220a9012c211a0613024)) [(0x01a4482b759088477b5a652a728a79b50375b9a85631213032410, (packedPaletteRows 11 0x5680069003408a940448812280d108488224409a0907012)), (0x254a315a47075728869ab872465a0384717834659436121081320, (packedPaletteRows 7 0x5e0216840b408b88454301a1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x29384561707552478895244560387a718a365a7136421081320, exclude, exclude, exclude, exclude, exclude, color 0x64b097b8a851258742a9476a5a0876b975346a9121501647820, color 0x02447bb4182aa299803785ab5980ba379851456131253034120, exclude, color 0x0a32546959817389a85a7648607a953729a5856141272032410, exclude, exclude, color 0x2683b2407584996a5a9b245a90683b34a59687b136121081320, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x308845a946a94467756395726602758912635879a711203132840,
    color 0x96437082898a957576427378543053641896a425a012102134670,
    color 0x0148357296387046a97893a5289938670976415a5642121031420,
    color 0x06594075462315778143897a9a876945236954878912103236510,
    color 0x61453264a93784585a93a57899a65804728347657901212032610,
    color 0x71489853263a5a936794256744053896a98346755602121041320,
    color 0x0243a798a619804738916a6598738547690765385641252032410,
    color 0x839767a968102875045a75a294a801539a3159685621236034120,
    color 0x72365844801a5679069aa59673a50694798a72654911232032810,
    color 0x02431759396a86788a59a5897983745a617958435642121031420,
    color 0x54783699530a376691480a26a818071a53636547a712124048320,
    color 0x036476217998406a873189859a195876047589365621253032410,
    color 0x204907138651289a6779655466749538a96385728a13402524310,
    color 0x046325416548907837a695a8339874a50a7286595671212032410,
    color 0x768aa066a44159852756983765093724835874a10912301213460,
    color 0x05948a6478971682a4097362a1794a038381a9655621235034120,
    color 0x57438056984a5a5778132a3973097428a61a82390914201231450,
    color 0x036478a2297564637205a5893985470a33795a4656121a1031420,
    color 0x206793556935a42483896aa47897650819448a720812302176530,
    color 0x947362515648709384a6878519337869527a84535601212032410,
    color 0x608753027446871795059a28a954a806734a6158a812323163420,
    color 0x23697159837a58544a96a59643740a69514683975602121041320,
    color 0x730288611094aa899a7667153385a974025479835641252032410,
    color 0x391969287035aa850786256746a507934871a3695642121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2336] treecertify2192_2336 (by decide +kernel)

private def treecertify2192_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9264175ab7386b2368793467a2b0846397a819a65a30121041820, (packedPaletteRows 14 0x2704138082a4054a02e441712038245c0c2e048101478092b08158108c04)) [(0xb3641759876a223568726487b390a426879a19785820131041a30, (packedPaletteRows 11 0x5e082f0087480994054409a090d042080a2b08198108c04)), (0x516382993a7462386767b4a4b69075342a9b913a4820151051260, (packedPaletteRows 13 0xb8205c0455022260111108884444122204f0c078243c10820296c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41367419588b3b930897a27b5372869a528695745650124024310, (packedPaletteRows 11 0x56020688034201a0434c02a2111048b8185c09020286c02)) [(0x48ab21373997a359a45615674079653a8632a8595680212042310, (packedPaletteRows 16 0x1c0426011300514808a2045022e600f2806901544426090d042080a5302258096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x278a12796586a546765a840634875947153689a340121051320, color 0x03296545b789a98870628b96694a80537a83956134121031420, color 0x5a60182ba7233478529b473a7045831385a6748620141351620, exclude, exclude, color 0x8763875b94172a596239b8093486b7974865365140125023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38b912865393842a59796b2567408b59634a63585640121041320, (packedPaletteRows 15 0x5e8006a0114207a0845022e60172804910548086205304898213c0c02028f012)) [(0x927887a436b575a69b086717956a649581b652a93510212012470, (packedPaletteRows 12 0xba20550112501112088844440921815084b8245c10960601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x371098437605564a2a531b48a2526178825a628017243613740, exclude, color 0x23781a9736584729b9885a24a98750341b97a56043121041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94381973897a283a5742576407358a9b16a7856640121041320, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x765a4282849438513b1507b29a806574838765a4ab31621076320, (packedPaletteRows 10 0x1f400f8086a0424420e20530c0b8240411260843012)) [(0x0a85619786359972a34708b895627506a1263a755634121021340, (packedPaletteRows 15 0x4e082f0115480aa2025042a8111300794044809a221710838605c12120613024)), (0x8743389a6764827356054914a59b1358795187365620126021340, (packedPaletteRows 13 0x118089c013d101e8113402494024882e20950c0a8425c112e0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1582893b49578736bb74145604679358714b6856520621014320, (packedPaletteRows 11 0x56802b0415804ac010d100e500f20228904c12260841014)) [(0x8156b386a73482a73670144560487359a9164a78a720921941320, (packedPaletteRows 15 0x2e802304175001a405cc016500b220590114482e2217108b8824c409a1087042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x465992b4652b7157146a1b07865439359472bb6130232039510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a8a29b437786b930468657a91807536996238a75710212612340, (packedPaletteRows 8 0x9c0155202a8215404494024302e0617024)) [(0x561723a35b84aa877b14b4a8906847b3a9324b564810232062510, (packedPaletteRows 15 0x2e802f010b8049c0135101e820d4089a010ca02640531028860441082028f012)), (0x53671248ba793a399678b4a36064a9873237984a4810212062510, (packedPaletteRows 12 0x5d005e0217008b8028a4044a01a440d20218843c301e0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa477512394524698685782a740634875953189649830121061320,
    color 0x847342758695472a98a356296a30319a748a98676510125031420,
    color 0x41327957489a3856910842a276192687568537295630164024310,
    color 0x8634a53a9501692816748597a25a4397034279565617126024310,
    color 0x812477a935658794626a2a89434a87059a5931745603121041320,
    color 0x8375659284416a47a275936a804a65739729a4566510132032410,
    color 0x2354695a874a99826376455371806185749947528710132021a30,
    color 0x420893a7968656a86579354670715a9485a89243a911202742160,
    color 0x941825a938a74a51a786156740a36798487249655660212042310,
    color 0x432988927a5271860475956a16375a298a8574965610134034210,
    color 0x58498239a8763a231604752679134916a78374566710125059320,
    color 0x43971a66838153a6180475a895753967872584365620124024310,
    color 0x839427575a5a93a9780865546a763481961289374910212012350,
    color 0x826716a79393834852572a574037865a9a9143765640121041320,
    color 0x3968824583954475a436413760671983527659387510212062940,
    color 0x95461852936542797468a8724036487a567183598a30121071320,
    color 0xa594245637541389068a678a486074259539a6847910213236510,
    color 0x42378a7685379342986a2567403458a6768a93745610121041320,
    color 0x25a887434646763875593a793a507165398a32879a10212012640,
    color 0x239518a75436947a6384096275a96a527a8139755604121021340,
    color 0x367867a9a485357938a246456031967a829863a74a10512012350,
    color 0x8a452733466572847395536a80918547aa497528981021201a430,
    color 0x1572393568a837a50a86a86143a9685472749a355640212042310,
    color 0x6991a38773a8a237068525764a8536947139456a5640121041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2368] treecertify2192_2368 (by decide +kernel)

private def treecertify2192_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x14b805a7a89586ba364b0175689473160782b9a65627425021340, (packedPaletteRows 13 0x13840ac100e021e900944088901c412220530c038421c112a0615024)) [(0x79ba0384566549a8469b027539a27249078175865612315012430, (packedPaletteRows 15 0x56402304114209a084d00aa600928068a054482a2215104a88114210e090d044)), (0x03824874b97540367a4395ab1875bab7950b29a75613212012340, (packedPaletteRows 8 0x6a104d0422500d220689054211a060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1498a65b8a65307a8943017531b705914282a4965627326021430, (packedPaletteRows 11 0x25201e80913009940445022211110268605c212a060f024)) [(0x1398b65a7b64809489a30175b13705a1b282b9a65627326021430, (packedPaletteRows 10 0x2a900942089802488122411108888134301e0889024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x89443675865804376980175a930769482457656121325021430, exclude, color 0x147718675386948236485b3aa02587b62b65756054321021430, exclude, exclude, exclude, exclude, exclude, color 0x76209787435b429435804a25b846539078675a8123191051320, exclude, color 0x03675a47694b35a53b402b962841907676b2956121375021430, exclude, color 0x08236b9b6583483a575ab69737805a16a276856141242012340, exclude, color 0x0459b423691514b6a93258b427609a3b654ba58723175032610, exclude, exclude, exclude, exclude],
    shareMany (0x06b25791974736b84aa48b34b1576a04895924a65813212032710, (packedPaletteRows 8 0xc2035201a811730089104c109e0493012)) [(0x049258779a17a08546a39834615b67a439082b956813262032710, (packedPaletteRows 14 0x2f00895004a2025042e808940259100c302e1097044a8182c092e0295012)), (0x03a45287851750924b84a9b4a92569348a0976a16813261013520, (packedPaletteRows 13 0x178083a401d040e810f2802910245012204f084b824440c160491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a375996828773b62186a8524a6870ab54b3a675614251014320, (packedPaletteRows 10 0x12900730079101c500e209710298604c21060603012)) [(0x02645a184a79b12893ab07987ba375890a4b97265634152024310, (packedPaletteRows 10 0x2701034202a0834c01a500d22048843c300e1095012)), (0x09b256887949b184737a49a4176675031b83ba765631252012340, (packedPaletteRows 13 0x158082a8045202681134049a015cc00a20490c06842541206060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x964a4553717634b6127a378227a6405b71b458605213102a430, color 0x07b9463ba6845a7280ba36714753608a8357656124152023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0398a45867a39a24361708b569878246095287565614321021430, (packedPaletteRows 10 0x2b04178083a045c4212180f084b824540c1e0483012)) [(0x594152670847579a64638537569a670438981967ba23121031420, (packedPaletteRows 8 0xc202e01269011402a88254212a0895014)), (0x934a52471b906745615863b678408645397819746723121038920, (packedPaletteRows 11 0x6010e8115300a8a03c482a2215108a882544082028b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x031549aa7893218860a957a128a350976275456743124024310, color 0x0319b28479a3925ba074578a9753a06471a3956624151041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42358067468a4675a90154798a536715089a92689a11232032640,
    color 0x042a7963a8236a778524538689135968054a278a6514197021430,
    color 0x570a7892a41653883974942a342a7869413431966902105152870,
    color 0x4629906a97573488675328745463058619a7a2960813102152340,
    color 0x1a768524897924623986659537a304958a781a595604231031420,
    color 0x7a442692985017a98a0286837563a50684793a456516132032410,
    color 0x510a7a448782a63498769224769869034a5951640932101321870,
    color 0x36245a79858016373874052971a0a596728a93565618124024310,
    color 0x036781648a2565784a450663a94a97450381927a9425131031760,
    color 0x5208186aa6547734964a7594752673098a219a380932101821650,
    color 0x58a6307296863279753a37184a6897029a4654560912401451230,
    color 0x07373988342564a49a7564a894217807362a56875612195021340,
    color 0x287630937a493258765a9a1454604951837527a8a011602481360,
    color 0x07819353842490778534a29567863285a90a16375642161021340,
    color 0x2668041329943a85735726a786178095643495780913102572410,
    color 0x4996381a530a6823a97405256780a2593683a4565618124024310,
    color 0x6a8940564786579342378628613039a42815479aa011207231460,
    color 0x068794a5a5739638a52489743629850342a59a833912161021560,
    color 0x41124763679580a67a5375a8a8957385196829615603242012340,
    color 0xa002597568762849482a430673a375490188165a6813216413520,
    color 0x70205283a5561484a98936a4362975a6084687914813271613520,
    color 0x32a94176a99848756374a24865725703698186295603151021340,
    color 0x6391aa458524337926253878a5642876059178965604171021430,
    color 0x93a9747670489813a56a09a76230514a672186a75624318012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2562] treecertify2192_2562 (by decide +kernel)

private def treecertify2192_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x084657aa972640852b13983452797685340b84977813251031620, (packedPaletteRows 14 0x2700954808a0434c012501720268900c441a20550c0a8425c10a60497012)) [(0x0892537798576a464b3b09a47631659a074b549a4813212012530, (packedPaletteRows 13 0x158082a8045102284114108a0445012e404510258605c109a0603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07650a1a936475a94961554b6a73496bb492348213201231750, color 0x4087432375318a68ab7246547a9046353a678a0125102652310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4867348b3790158a2109a712b96309b85285b6745675124024310, (packedPaletteRows 9 0x13840aa10450422810d28078841c11260847024)) [(0x07a456984737806953ba78689b418397023b8a565624125021340, (packedPaletteRows 8 0x3a203d021e805528048880c41260617014)), (0x129056b65a703ab8b2a78648172b386a037a648b5643215014320, (packedPaletteRows 7 0xe00a2841330099404c809e180f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x09783a34b47b0928bba9683752a47590452a756125131021430, exclude, exclude, exclude, color 0xa860b53a80514797395287ab9758a0435789a56124123023410, color 0x26853a7a9083a5907464816990862a372485956143125024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24095769a7646a3581275681a453963695a2787101302325410, color 0xa149968608732180756789b180753443576b856325126024310, exclude, exclude, exclude, exclude],
    shareMany (0x08a457b19567508961348bba426b9735054362977813218032510, (packedPaletteRows 12 0x8a101501228049300a94054809a2809120488234301a0913030)) [(0x2b1354a7a68069b9716508a710728346948936575634125023410, (packedPaletteRows 11 0x1600aea011440ba105d042e809740279401c441e1811048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0479a8a822a70b9568b27379639b78a073b4956124131031420, exclude, color 0x27409763838157a26068b989b340759485b6756153126024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb4087a6372148b9285676960435879529846796151302325410, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x029b5a23b4678a7614087864b49387056845b3a75613251014320, (packedPaletteRows 16 0xbc803e020a84054088a014cc0265011202b8905c442e20870c068210c0c2a0483012)) [(0x0ab37981b36a89612758814694850973673864595625412024310, (packedPaletteRows 13 0x75001a4055082a8215408aa025500ae600f20238a034300a0605012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0275abab969595883673267a48107369b9a8556173125031420, exclude, color 0x82537039879441aa589645b934785095832a404107212652310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x783ba63840539a980a94146579a40563823746855615212042310, (packedPaletteRows 11 0x3e01228105402b98034a02e2817120b8885c422e2085102)) [(0xa3b2a7b9076839836a0715764409b6a5883267945614212042310, (packedPaletteRows 8 0xac0446008e808f28089014c481e108d030)), (0x5291734aa764b87b4826b4a827635804963b4a850802131561720, (packedPaletteRows 9 0xb8405c04152026601328069010c409e1095044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x64a7b563b22a55361b12a7086145973b954a885104203136420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x59878075466a242aa1673a51907345869236a9756911232035810,
    color 0x0397865a595a24894387962317646a0795248a756512138021430,
    color 0x03516174a557802a7464a89423189743083645a77922136086510,
    color 0x027aa06659486375a989766457938a145348729a9513102142360,
    color 0x3129a7573667a898524a258944893a075a9671385604121041320,
    color 0xa3567989847960144126217480826745a56a93278412353053910,
    color 0x0956684837874a195a07346722743608973285644912135025810,
    color 0x07884964a53a25865326a9a541793107685237985617142021340,
    color 0x523071944a73665889a396a58a804527614876927032101621430,
    color 0x58065a9847193163638494a1238204a7923764850972105425710,
    color 0x8a596023986321724a48597968aa0571983573460711204345120,
    color 0x0587435497327686492608a78199a30759a218575613142021340,
    color 0x0283805a37478696492a75645719a53865a791289513402621340,
    color 0xa8704756598062a149a639a87971384a0413a6985622316013420,
    color 0xa64357675a589024042624a87810946576735a489012313813520,
    color 0x928635436a089a7104a6748954790532828397655615126024310,
    color 0xa5747086263159865493847a96092475839645870811203234610,
    color 0x075699a3782a5865230964823a5936078435879a3912161081720,
    color 0x2067519894378464a656a9a432996705a84478530813201531720,
    color 0x739146a84537809693258745a72257689a8179565602141021340,
    color 0x2047569a4157a1991883049a43654807964852370813262732510,
    color 0x177249a3895869a546078926a6537a918a1463755603214014320,
    color 0x184283756753a8a99465256747a359068a4961875603121041320,
    color 0x81a593a460978a1676099528102839a54293a4585643126024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2592] treecertify2192_2592 (by decide +kernel)

private def treecertify2192_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x52a699758653ab369443751485737086419762980810212412650, (packedPaletteRows 10 0x2f0417420a9103c80ae24110c038425c0c2e0489012)) [(0x53b2a69186594437860619a4b8217058a249a4b878102792b1560, (packedPaletteRows 12 0x5c1056020ea0074803a2025080e82074083a0234a0124405102)), (0xb283943704675768b4946a697b817506398a6897581a212012340, (packedPaletteRows 8 0xc205e010aa00928038901c40aa0843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0987526445709374a8a892b8a12148a956419a875632137031420, (packedPaletteRows 9 0x178082a404d021a405710868815c121a084d012)) [(0x193b847560a98a7b630175856a770654828571465624321021430, (packedPaletteRows 14 0x2b04094809a104d04268113402a91034502e2217108b8825c40aa0615024)), (0x01a4b9a738704275688679b489a7a8930653812a56231b1021340, (packedPaletteRows 11 0x5e0212a0134809940148812240911068811c301a0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b6375387a2381aa48645712804b57379856256124156024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016a749727846836953207b8998b1504674a16385652153031420, (packedPaletteRows 13 0x138044a401d04125011220a8a054482a2215108988214300a0913014)) [(0x739188a309534a84566ba945625906a38b3189755624121021340, (packedPaletteRows 13 0x18407c103e012f004d410994054882e405710288605c108a048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb2a6743707a9696886ab769b818405379398b2475a14212012460, (packedPaletteRows 8 0xc205e010f005528099101c808e2047012)) [(0x37a92437259366480543b745814675098598ba478a16212017630, (packedPaletteRows 9 0x7808ba0454a02a440b20208884c422e0905042)), (0x529b5493873266baa0437483a3678a04b13687450810215415620, (packedPaletteRows 11 0x5d402a820540869104c80ae280d120b8845c40a21815012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x569bb5a762a8267098a84a2b7890b61378645a8410215415720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b612677a5453829a07a85763475a06817458365623141041320, (packedPaletteRows 11 0x560222901341029405c882e405311038424c0c260293012)) [(0x02b356a3198958174b0278412827b4069a7628b55634175024310, (packedPaletteRows 13 0x13820ac014d081a5013220a9011c480e208710268605410a20289012)), (0x0973865a16783b1a4a92b561aa830495b27495385624152024310, (packedPaletteRows 10 0x2f01158049a404d0826810d28079105c421a1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2913946497b2564872ab4b65387a018439576b035121071320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x59146a469588435170492387436795028a8675210a10231237540,
    color 0x096a2571874a928a95780639172413980753576a6514236031420,
    color 0x09337a677826427a658409458a9958036621a8375614152021340,
    color 0x062a578398736234674a0859a3918a0578731a265614152021340,
    color 0x4836279830a65974286a285a71975a468a5149835601293031420,
    color 0x8923aa870917457663092756a406253a7734256a5614159032410,
    color 0x072884a3937371a6690295476a86390572356a845614152024310,
    color 0x04213798897a6a38656a74956842850a379719585634121021340,
    color 0x0329184aa9867768270965a71789360544357a285614152024310,
    color 0x015249398a7673259a08a82957468509183796455641263031420,
    color 0x243428546379aa8367098579658568a3047573469710121a61420,
    color 0x0393648728476672398904a571995308772518365614152021340,
    color 0x6492a37603689473a950785648193a75478234a9a910212812360,
    color 0x0261aa822836594687028792a395860a7751a9465643191041320,
    color 0xa93629467854347308565671a4709865323648978510212a72410,
    color 0x02a693a89768736174029568a4873905a2357a895614152024310,
    color 0x733966680454a7918975295a356a24930a4285730510217432610,
    color 0x02a7861938a631872409856174873905637596285694152024310,
    color 0x2965734780596a813693077a6830783549aa52784314212012560,
    color 0x1323a9534270678296648aa587965a837879a1325604151021340,
    color 0x2370a37a485799a13686944566793508aa9852375614212012340,
    color 0x59642347a03658439706846970317649827a38947615212012350,
    color 0x1a76293868a8549145a7a1754378065a9249a7385603212042310,
    color 0x67a36aa042594728890625896083579a4475913a5613271041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 2816] treecertify2192_2816 (by decide +kernel)

private def treecertify2192_3074 (α : Type) (reject color : Nat → α)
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
    color 0x57283097a5738634a505189462aa624807383a944911261062750,
    color 0x864909574a56a38a3574237835781048a59166459a12102162430,
    color 0x0247546753163098369198745479889147668273a931252082150,
    color 0x349750625871389689a7572146509a3764883a49a012602142350,
    color 0x02487a63477689563954579473a15609483a92345981212012670,
    color 0x475636935aa0478897038687a512a80695798a656512123023410,
    color 0x093762a45986aa3865843714a856570391a249355971212012680,
    color 0x5281046974475a663a52a638348598607a3499840971201381720,
    color 0x6259058437a39764638a67798a437045189532840811202412360,
    color 0x09865a9776305534788549a462817234a602674a4931215012780,
    color 0x078623974587a83a49a605943861753406926a946951212012780,
    color 0x56810a596a0672573849458a24973768420a34878932191031650,
    color 0x0a35167735864924978295038a36783905236457251241408a610,
    color 0x038254a8591789a539410a9438646a31087a67387961252062150,
    color 0xa79519864a04a675479502263a9407392a8364578712315023410,
    color 0x78520a695797a632981695a24560894357a4a3875631421014320,
    color 0x8099243667a85367a5a9085a3791586409778a454021312512630,
    color 0x0986353665a47438a77685847592740836a37a84a912121021350,
    color 0x7a725396a34650983657548a14863947a1696a733801212012750,
    color 0x84730a1248a536964739758a92706147829597419812325051430,
    color 0x657204a85636194a86a7859485705931874741594812302372160,
    color 0x83928054364976a2745769746a517935a80a87239501212a13860,
    color 0x478193256358984732a8692567497358064143755609121041320,
    color 0x567254378a69538a649805a5984140a6397283747901212412650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3074] treecertify2192_3074 (by decide +kernel)

private def treecertify2192_3076 (α : Type) (reject color : Nat → α)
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
    color 0x3257057246438a198496a3798624159788a549716810203135420,
    color 0x2847036a7303a95785a46953391769a67205294a5614125021430,
    color 0x04a39858a7387a927394750a94175305965913285612148021340,
    color 0x98a42474a9315686a98372a556458197428359710710602152360,
    color 0x6534826219897037298546a589407564841673599a13721041320,
    color 0x48695989a4704a5875037623561308645a7634985612127023410,
    color 0x281406a94379848765027969584a1502875189265633157021340,
    color 0x849359a934208467a582076953a19605748427a5a711232081430,
    color 0x96a43a88593081a796740528157097638a4357965612124024310,
    color 0x185609aa29647a726801759872575904834571a65643231031420,
    color 0x4970874a027482854a8a791965a615970a5189325633152021340,
    color 0x5892150a8546789923477a98689a3367a54473560710321641520,
    color 0x287108a7650453938a67694595a96a820a5139785643121021340,
    color 0x06914954a32a5389374a08a587978905a87126495632171021430,
    color 0x75305243a8416854636375a8563294a789682a718910201712450,
    color 0x03864a5a86973827a174052769893706843278565615124024310,
    color 0x541047a53985483a726319a856178624526489a79a10203236410,
    color 0x0638a487a930537954259674a588736a095713285612149021340,
    color 0x4a80463356931a48639268717a986257849749235910201217460,
    color 0x87430296780845a47a3696455a7a7561025168375613212012340,
    color 0x47a087935686124654a368649a5957a2125813745310208219760,
    color 0x7a5149786338547863650a98a57367a582318a975602121021340,
    color 0x474688a350139382511506658a4075648a9765849a23721047320,
    color 0x1045943680a792a486a635759839a8670697a1485632121021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3076 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3076] treecertify2192_3076 (by decide +kernel)

private def treecertify2192_3080 (α : Type) (reject color : Nat → α)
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
    color 0x073498255678aa5674541946589a04317219874a6a13202132850,
    color 0x0478482a692a904897a595723a863a98740734585612131031420,
    color 0x412879564a036a889534980a7650a9265a5361925632141021340,
    color 0x60a4a3947221469896579821558901746375648a7012303153420,
    color 0x327a836965548978549756456167480396794238a901212012350,
    color 0x94370347855819667906858572497a083a3586476512126023410,
    color 0x058539493798567238a4054563876401914a97387621212014350,
    color 0x7a563843970a2769236125988a156108974965474814132025630,
    color 0x83594786477023a3820a57265a79031584953a815611294014320,
    color 0x60490289a834585a7614794567a8369152359a185931202612340,
    color 0x3194948707a539835a6407a767053a92825731895682121021340,
    share 0x9a44072796514388537626913566a08b7956ba970b12301512430 (packedPaletteRows 2 0x274011820),
    color 0x07814a384527903496a59568695589620a3167825632141021340,
    color 0x068a1428577490a952a67829647a59830397485a5613231031420,
    color 0x0766a5994a497055833849a78586123a0843521a2712124086590,
    color 0x89304616a57393276aa49578a20873596493a5675615124024310,
    color 0x93081076653a4468a30a97a57247650987a684915712321421630,
    color 0x0834995a257a379863698a45637a06825a8376925612141021340,
    share 0x567a08971a2574684956341797a4602593a685390813201231670 (packedPaletteRows 0 0x0),
    color 0x3981495473236086742375a8a878765a9851a6925602141021340,
    color 0x687203a574a6149a67049595875986041348967a4812323013620,
    color 0x9872473a85a937532845066a2136597a8384a6575601214014320,
    color 0x27a398919347a568311689456a906584738762546701202542310,
    color 0x108573a6604379568aa89474a2a765830873a1565642121021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3080] treecertify2192_3080 (by decide +kernel)

private def treecertify2192_3104 (α : Type) (reject color : Nat → α)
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
    color 0x0638257a45730724159a94a6256837a90a3948174981261015820,
    color 0xa28248749330457756960865732085a69427a68556131a1021430,
    color 0x0958542867162a43a778042473873a085435687aa961231015620,
    color 0x09a86355a6472183271408469758a304663748a98921231046720,
    color 0x091867343567201a746934a1875496380835629a2951242085710,
    color 0x4a960877636a79452356839a558039147395a4280512102123460,
    color 0x059867419574a7a33a0864813853a7046a3275844921212085710,
    color 0x54860831370651939779a883a2797258a4047931a921241042560,
    color 0x04885947a317304128a33416aa6738594936a7256952162028710,
    color 0x078a592646219368140724a78978640a563574a88951231035620,
    color 0x048608591765a374593a948a265a74398a3748917921201318620,
    color 0x729056883a469353645497987a264017a52a4783a312103521690,
    color 0x027859634956328683180aa42798a604393654174971241017520,
    color 0x54860a3935195843748476457037286597682931a721201612340,
    color 0x03825479611650776a34a471967a95480532468749812a2082610,
    color 0x5a8401725476935a673994a230639758413695487982121081520,
    color 0x07a62946987354385a063567a168540978759a64a921312012830,
    color 0x0a86468925734579845a349719708a6434365a927912102328610,
    color 0x3872053a84469727a60149546139578104a49a826812352091730,
    color 0x867257396aa650345a748954397a45863132469a3801212012670,
    color 0x687301a4569638a735274aa9705967481a4817255812302421630,
    color 0x257a5926344758a4160794a624673a95873568143801231016520,
    color 0xa275a7364529839616849487a5643a08783754196801231017520,
    color 0x545a714976903642a6938431227035a94937a8453801216265710]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3104] treecertify2192_3104 (by decide +kernel)

private def treecertify2192_3136 (α : Type) (reject color : Nat → α)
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
    color 0x19458a23a8032869a417275640965374878194656453621071320,
    color 0x842a95639894776248a7035287a071a48524a7296513159021430,
    color 0x41620879437a885796029aa9652795028285a4975633154024310,
    color 0x9268370a978433a19846a745657398a6076832590510212462310,
    color 0x298504a4a7075792368a58624675938403174569a413621081320,
    color 0x8423974637a0979806a235a817085a46394563875612159023410,
    color 0x06978a43986a513984727486a4953a780237a5895612152024310,
    color 0x098796545a3496a84324a5a471883107a967a8695612172021340,
    color 0x247982a789506493a568356470637185989751326a11342052140,
    color 0x32a6874489654861015a953a179605a38a6982574710232532610,
    color 0x47808649978859a30a56291a5a259307837654a95613124024310,
    color 0x843a620596718256870354624953758a496453679a10121743820,
    color 0x017781a4a9968a596387026489a95708423584795632152024310,
    color 0x894308a65871aa7319074256949a7305823475895612152024310,
    color 0x835703468992aa39258142a960946387a1768a395621471014320,
    color 0x583792034764546396574798a018a9354263419aa810212562370,
    color 0x035987a960583a7216594256779436a50a7364985621421014320,
    color 0x59705254076482368a476a82436497850a4763597913121081320,
    color 0xa8423603577a657964647a967830a154983259484810212312560,
    color 0x873149aa6897335a16240867581739a2648325675602154024310,
    color 0x297703aa980834376556488953816579086532976514212012340,
    color 0x9846a20357546a657693a64730513478a23758a44810212312560,
    color 0x75869213075924734a0865824305498678794561a413621081320,
    color 0x3104665a098a31877982857a198a3475027895345642152024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3136 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3136] treecertify2192_3136 (by decide +kernel)

private def treecertify2192_3328 (α : Type) (reject color : Nat → α)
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
    color 0x564619a8750a947387a62a96404376859731a4659832121051320,
    color 0x0927a67145289a8647810939a677189403a359a75614235031420,
    color 0x016297632830947985958685276978520a3856725634141021340,
    color 0x49593a3427849382a98564645036a815762a85397510102126340,
    color 0x719353576a3898974a4628a744086a537a4981755602121041320,
    color 0x3942625880157569a7087938607a294366827a955614135032410,
    color 0x413787a538968493a9572567490763a58893a1745602121041320,
    color 0x47504597a21843826126a98957660a98745746989613132025430,
    color 0x0633a87919a867164908a58127839a052925873a5624154024310,
    color 0x084935193063719827a46541848a53760a3687495672152042310,
    color 0x0129362867547a597908652848975a032a38719556341a1021340,
    color 0xa8452923635782935a7984467920746598a573463810101641520,
    color 0x0a2173952870647a93965265289967350731895a5684141021340,
    color 0x6893a93572a1824579a278564436879a558764390710102426310,
    color 0x06713952286037a9459285a67347a8960a31574656421a1041320,
    color 0x83a786259154a365582725a97a29378464962a310610401412350,
    color 0x9831a67908a37856a50424657083759a67a143685642121041320,
    color 0x45964695a842753a7914a84930382569a317a5288610201231540,
    color 0x2640a357a04564a893539778943931847607328487162120126a0,
    color 0x8631595a3890647a2327a97518a273568a2319755604149021340,
    color 0x2349a785a89344a39564785465368917a89a72510510202162340,
    color 0x94a2336770a945875304a97580716539863298578514212012640,
    color 0x2697896a5a8879424a56a5794348056a91a456985603121041320,
    color 0x197438805a627863a60575a89089657a2627a1385634141021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 3328] treecertify2192_3328 (by decide +kernel)

private def treecertify2192_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x962455491460a7173860582861a938705649a3872467a2132035410, (packedPaletteRows 6 0x2740138209c01548096210b102)) [(0x3a714620546a6895371594886175408957267958a32082103234a10, (packedPaletteRows 5 0x15420aa024c881a240d102)), (0xa854217254647053a8909629864a603a5847391785a762131031520, (packedPaletteRows 3 0x5680228209202))] [exclude, color 0x47093217465a9a854686a339846a35729169a5326702101231540, exclude, color 0x24884319a60579725874a96245a30486915934687663121051320, exclude, exclude, exclude, color 0x570425467a48635a4697a98763a96502863178529802131231540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4288 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4288]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4288] treecertify2192_4288 (by decide +kernel)

private def treecertify2192_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x08324a7649aa948738659725a5613292a0854675968651137021430, (packedPaletteRows 3 0x610228105220)) [(0x0274349584698a07723a8a57656123398a5640a6843651127031420, (packedPaletteRows 1 0x5480))] [exclude, color 0x74240587869a539a7696285a8720319a4578397a6521136031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4354 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4354] treecertify2192_4354 (by decide +kernel)

private def treecertify2192_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0a283947365683a9478a5250974185a980369571328561142021340, (packedPaletteRows 5 0x15480aa0855022a8053202)) [(0x024839546a998305a796346a275184a7365832817a5561172021340, (packedPaletteRows 3 0x1510225011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4356 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4356] treecertify2192_4356 (by decide +kernel)

private def treecertify2192_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa60748a687531249298a3957454653904718423958a071602125360, (packedPaletteRows 6 0x2b08158046a1044a01e440f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4360 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4360] treecertify2192_4360 (by decide +kernel)

private def treecertify2192_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x75a36418965603a812893478596128073965432a976a90124724310, (packedPaletteRows 5 0xf8085a202d08168043220)) [(0x41298a9678357a368935246265743068a947a374185650121041320, (packedPaletteRows 2 0x1e5013202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4368 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4368] treecertify2192_4368 (by decide +kernel)

private def treecertify2192_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8745626849a9a1057890275a935730a978462357a68651132032410, (packedPaletteRows 2 0x230109280)) [(0x3944903785a061492a8768557298a87645902a86573651123023410, (packedPaletteRows 3 0x4d04268049202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4384 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4384] treecertify2192_4384 (by decide +kernel)

private def treecertify2192_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa29640388595a3387160475971484369a0287283596561125024310, (packedPaletteRows 7 0x56802b0415808ac0115021a500f202)) [(0x362a4075983a36879160485751494953a02728a7956561126024310, (packedPaletteRows 4 0x3c101e00a65011220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4416 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4416] treecertify2192_4416 (by decide +kernel)

private def treecertify2192_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0428931737a273056985485a2a468975a69830a9567561142021340 (packedPaletteRows 1 0x9480)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4610 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4610] treecertify2192_4610 (by decide +kernel)

private def treecertify2192_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x36a84536a738019598a74052751602976a38942a836561124024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4640 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4640]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4640] treecertify2192_4640 (by decide +kernel)

private def treecertify2192_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8329750646372516a784892a45190a9461375764a83902108134620 (packedPaletteRows 1 0x7408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4736 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4736] treecertify2192_4736 (by decide +kernel)

private def treecertify2192_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0a23976849a347476857482245a838105296859236a561157021340 (packedPaletteRows 4 0xc2055202a8415404)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_4864 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 4864] treecertify2192_4864 (by decide +kernel)

private def treecertify2192_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x07452168a866a2493942575a853a98869057a347356981201371420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5122 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5122] treecertify2192_5122 (by decide +kernel)

private def treecertify2192_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x073893a1485259036a29475688467a98a630a237589561142021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5124 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5124] treecertify2192_5124 (by decide +kernel)

private def treecertify2192_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x43a8260576991a733976868a4546079348a18a21947501202412360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5128 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5128] treecertify2192_5128 (by decide +kernel)

private def treecertify2192_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7396302aa670198329a86978245758749a304a83765651421014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5136 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5136] treecertify2192_5136 (by decide +kernel)

private def treecertify2192_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x764920a1398a85673745836814790a786359652a947941202352a10 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5152 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5152] treecertify2192_5152 (by decide +kernel)

private def treecertify2192_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x451380366959189218a0475a78962a6530783827456567124024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5184 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5184] treecertify2192_5184 (by decide +kernel)

private def treecertify2192_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa654970a6283153198684574578960824759735946a091203234610 (packedPaletteRows 4 0xac2056082b0115804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5248 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5248] treecertify2192_5248 (by decide +kernel)

private def treecertify2192_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48159876aa390862a91047597561207596388a23456563124024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_5376 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 5376] treecertify2192_5376 (by decide +kernel)

private def treecertify2192_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa64928563475079664837730a859a307135498284a99a1212012460 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6146] treecertify2192_6146 (by decide +kernel)

private def treecertify2192_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x12844356793a740639a5867a42a69587a325953a128560191021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6148] treecertify2192_6148 (by decide +kernel)

private def treecertify2192_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x24a590837548934a476850a79967387a90156319258561212012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6152] treecertify2192_6152 (by decide +kernel)

private def treecertify2192_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x70284569347a78269a78a36542839630a5846314a95091201514720 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6176] treecertify2192_6176 (by decide +kernel)

private def treecertify2192_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x147aa93539858762a914607852762376a9589786435560124024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6208] treecertify2192_6208 (by decide +kernel)

private def treecertify2192_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7467193588263928354a976492859385607215a3678560141021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6400] treecertify2192_6400 (by decide +kernel)

private def treecertify2192_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1a073837980695685a1a46979251958a432023954a8564126024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 6656] treecertify2192_6656 (by decide +kernel)

private def treecertify2192_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8713653896059a952187906a8147023758a42974a38564126024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 2192, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2192, 7168] treecertify2192_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2192 : Classical.choose (branch_form_goal 0 4 [524, 592, 2192]) := by
  apply from_cover_form_goal 0 3 [524, 592, 2192] [2306, 2308, 2312, 2336, 2368, 2562, 2592, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6208, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 2192] [2306, 2308, 2312, 2336, 2368, 2562, 2592, 2816, 3074, 3076, 3080, 3104, 3136, 3328, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6176, 6208, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2306])).mp certify2192_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2308])).mp certify2192_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2312])).mp certify2192_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2336])).mp certify2192_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2368])).mp certify2192_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2562])).mp certify2192_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2592])).mp certify2192_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 2816])).mp certify2192_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3074])).mp certify2192_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3076])).mp certify2192_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3080])).mp certify2192_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3104])).mp certify2192_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3136])).mp certify2192_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 3328])).mp certify2192_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4288])).mp certify2192_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4354])).mp certify2192_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4356])).mp certify2192_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4360])).mp certify2192_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4368])).mp certify2192_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4384])).mp certify2192_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4416])).mp certify2192_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4610])).mp certify2192_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4640])).mp certify2192_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4736])).mp certify2192_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 4864])).mp certify2192_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5122])).mp certify2192_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5124])).mp certify2192_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5128])).mp certify2192_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5136])).mp certify2192_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5152])).mp certify2192_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5184])).mp certify2192_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5248])).mp certify2192_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 5376])).mp certify2192_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6146])).mp certify2192_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6148])).mp certify2192_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6152])).mp certify2192_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6176])).mp certify2192_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6208])).mp certify2192_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6400])).mp certify2192_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 6656])).mp certify2192_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2192, 7168])).mp certify2192_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1044, 2192])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1044])).mp certify1044 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 2192])).mp certify2192 ht
