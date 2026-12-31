import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x15348740a87506595218692a7ba98343b198aba92a20132763150, (packedPaletteRows 20 0x5a082d0212500124049103c481e210f104788144240e10950486818234019840cc08b5805aa0112416908)) [(0xb6725340a8370651658742867ba98647b15825399a20113423560, (packedPaletteRows 14 0x2f40179008c400e082f011540809201c4412121504848183b02214408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x653ba29843b80364b9a81ba4245a386547a4792110252015630, exclude, color 0x549b7a13996346642152504783a7b564791b77b023162023150, exclude, color 0x82537107854b4679b5485929b43549a871b39a1023112023750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x217631477494a86538a51944928735a68798656050321021340, exclude, exclude, exclude, color 0x7289304a6085649a88a6972963a4349761564a5120132723180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x0241976a42b3b49a736b8b29046a947b70a6998a5613172032140, (packedPaletteRows 15 0x55080a80472401910444422121105038241c10a2060ac2056042aa015480aa20)) [(0x029177494263b45b5736862704643b9ab097195656131b2032140, (packedPaletteRows 18 0x2282154042a0144441e211510488485421220a150443821440c2a0490c20860442a021480aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x527819564703a793b954b8738ab67682b4ab946120139032150, color 0x437129729468b3a9494ab76782b48b2731a6b65010136032140, exclude, exclude, color 0x74b60694634a9851759268a82a4b128576a89ba210173032140, color 0x074b648a635ba53483a450b8ab5418ab9692856212163032140, exclude, exclude, color 0x63a55693464028985ba84059194b083756b961a212131023640, exclude, exclude, color 0x7a1694270586394a56985478b3a7957631569a8210132032140, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x723a534848909b55b419ab48b287a87952a9a5b86410123023510, (packedPaletteRows 15 0x3e801f100f840bc043e008a841528008a01c440e204908466041b0099500ca40)) [(0x783a502b5a63b954b8179486b2946268b49984676410123032510, (packedPaletteRows 16 0x7d003e201f01138028a0454c02a480922008a014210e0a0704296041b00995012a40))] [exclude, exclude, exclude, reject 23, color 0x89516a375a86240653756847b269b875b389747210123023160, reject 23, exclude, color 0x526139a58ab786b523b05a8489358b34a94826401216a023150, reject 23, reject 23, exclude, reject 23, exclude, color 0x327154979450689b889a536a86b786474632a64012173032150, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x278a14b9896b31437506175837269948b766b9745603125032410, (packedPaletteRows 14 0x2b4005880498044a02a4815220b8285c121a0853024a6104302158048a20)) [(0xa496178225734135949b5476842b9031687b86955602135032140, (packedPaletteRows 18 0x2b8015a00ac4056082b01158027a8034c01a480f10878814c240e091704276043b009d5016a20))] [exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, exclude, color 0x7349556a43641a279083754629477895ab576b9206123023140, reject 23, reject 23, color 0x9813846a4661279b1047586a678352787b39ab2103224034160, reject 23, exclude, color 0x4938124652753876a0658a4a7468876529a8356102173032140, reject 23, reject 23, color 0x583a1979427b85404879ab92a3374ba927ab446102138032510, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareSome 0x13260765437b49a754973561859122a8659a849756a0123023410 (packedPaletteRows 16 0xbc2045020e8049280b9200450261209084b82844122e089704228125b40258110c02) [exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a237649784ba698ab9307782b6980b7ab6256112183023140, color 0x19a686a427039475134765aa925775a98739656240123032140, reject 23, reject 23, color 0x435a3698b556b049274866984227839571954b8120131023560, exclude, exclude, exclude, color 0x7284343702956a83ba687b1697a465b2895ba56150123023410, exclude, color 0x08161ba4397ab492884076a27a389a07ab67256342136023140, exclude, reject 23, color 0x566370bab502a5448137619ba87a68b5935868a210123723510, color 0x988514372b605b679465862784167592a1597b7340123023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84673a75ab6061459892458663ab453147221895b920138023160, (packedPaletteRows 11 0x462026820940279400c88022813090a8424c141da00ac20)) [(0x763415489b706587b982a57134875b93482265b4a120131023670, (packedPaletteRows 13 0x138806a10350126500922008a00c40a2121704458125308298114c02))] [exclude, reject 23, exclude, exclude, exclude, reject 23, color 0x2655437239658791a0a856478164a8047b4399b101273413250, exclude, reject 23, reject 23, exclude, reject 23, exclude, color 0x1278986a2707964a53a2467746153681689a45a430112032870, reject 23, reject 23, color 0x0a49756b9a2827478046a613b7524709386a446153128023510, exclude, exclude, exclude, color 0x1437b9560878516624759a26978913b22975656340185023140, exclude, exclude, reject 23, reject 23, exclude, color 0x18907296368731b7b1809a372b069b746b28956442138032410, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x394607b44a9b876a91126578b1623589643287a68b20137032410, (packedPaletteRows 17 0x7c00ac204d0426810b4049a01549002280b104a828541216088b02456802308158108c02)) [(0x7985816b40a7464a19342587b9756127658235a9a620163032140, (packedPaletteRows 16 0xbc043e008e82174089a0244c0164401140888444408e0a1704838185b08218106c02)), (0x37b50598497b66159aa3258b298ba127658b8a138a20163032140, (packedPaletteRows 13 0x78206a103d041e810f40208a02424260a1304498212340118408c08))] [exclude, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, color 0x14a60268a3b98591b781563392583456985a45624012a032410, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x7348074279b6813b45a86537b9625254678689b45610123032410, (packedPaletteRows 16 0x7c043e00aa82054043a0144a0264801140a8885424260a1304418185308298114c02)) [(0x3682944270a961b3a5b27658a5b278ab534745ab5610136032410, (packedPaletteRows 19 0x1e021f00535006a10350092500114098904c4426211110498815c2422109104418183b08218110c02))] [exclude, reject 23, exclude, color 0x094a82b284ab03a466b4a582b8933a583157656159126032140, reject 23, color 0x659013436085876a4a0657175a8437086218a98224131473250, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, color 0x32b044279548a577865b3846b7a726381735656610125032140, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x1034958043557b32659769472378416a3b691ba88920112a24570, (packedPaletteRows 9 0xd4107a04344426211310248422c11160855024)) [(0x130475694352680b7568ab4632694178937b15a99820112a24560, (packedPaletteRows 15 0x5e081ea0074203a0445011e6017220b8903c441e205509048425414160855030)), (0x759104672a4483a8b3a13729b463459b83759197a920182082140, (packedPaletteRows 10 0x1f040d8085a102d042e8081140b8821c242e108d048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6342803437595246a7956a1b98638ab543a4b9a010221518460, color 0x0577b1a43584a64984806938965797650bb9668131253031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x231b09b4638745842685746ba573b985b17b86295610236013240, (packedPaletteRows 12 0x7c2056022a8107404792004502a2113084a8243c10a20613024)) [(0x26758349b9a048746aa8641b973b53a569218b265610231013240, (packedPaletteRows 11 0x16802f100d40879402488022811120888444410e1095050)), (0x132a08b463994b6479847b2ab97a87918abab8375620163023140, (packedPaletteRows 9 0x3a001c011d042a804114068424c14260851030))] [exclude, reject 23, exclude, color 0x2a34405a7987686b7186a54b843a7b688532156013271013240, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0xa89106247378518a47754693597a66415a9b36944620123032170, (packedPaletteRows 14 0x2b40158805c045600a282114088a024500a65001140b88114212e084d024)) [(0x7848a124705ab91b3519863a39568b3956863a795620152032710, (packedPaletteRows 11 0x3e101f040d40249802490124401140a88454410a1217084))] [exclude, reject 23, exclude, color 0x17a8612477505346846958186354546795876ba320132032710, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, reject 23, exclude, exclude, exclude, exclude],
    color 0x39489013aa85564728757549a647298a8322a7696510136023140,
    reject 23,
    color 0x73a59638096806524571047386826a4402578579a811223143560,
    color 0x1439780713a4429a52866a4857796388a71289575602135023140,
    reject 23,
    reject 23,
    color 0x1a76902614543a58657a5386747a29884913847695201230321a0,
    reject 23,
    color 0x387652a494a0a8741576769853a92842957688395610123032140,
    color 0x364275a84260894713499725a68a267873aa95765610135032140,
    reject 23,
    reject 23,
    color 0x02771859856945a36a397a0559a47a407696a3284612143032150,
    color 0x397481377654982614a2695719a585483692a5976500132023410,
    color 0x02911a74347452685978360187a59a605849348a5662153023410,
    color 0x376a85499470661287150879478a50a368558914a922131023670,
    color 0x6a58402a4879531469137608798160685479376a5a22153032410,
    color 0x723946427064851a878456a9985a7a825933a7956510126032140,
    color 0x73a6407934795288164a083567589171456099646a22113023470,
    color 0x37a904586a4457618a39847296729a815379162a5620156032140,
    reject 23,
    reject 23,
    share 0x247a4736a65094bb28382b7551b9a895417937a56510213013420 (packedPaletteRows 1 0x5808),
    color 0x789a14427046a56387158679a365934958a89a656520132032410,
    color 0x79a205692869384345714387a6874a6627a588275610153032140,
    reject 23,
    color 0x2546726969a93804730843a554a87a31856387a68a17112052640,
    color 0x974135466382a24571738a9689a74160758a82965602153023140,
    color 0x977a02545658aa439658149739a84247638861974810231031250,
    color 0x24176442939a79573a6a97547a354892a01a85165603126032140,
    color 0x3204a64379587285418635476748aa79826798565610123023140,
    color 0xa10369375784a129649a86256971583546a258795640132023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2068] tree2068 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0342b6904683a497a821867504768aba0b739b255a12131736240, (packedPaletteRows 16 0x9c101d022e804928029204c8822280d104882244108606150145610230225480aa20)) [(0x05775a84462a393b28713405799462b89504b6b4b912121035870, (packedPaletteRows 18 0x2aa0074205a042d00aa600f280a89054442a21151048822341086060702436083302294810a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4051a378783099783293a767846aa904182a660512145245130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72b957a241486a5473305b1a9938274b164656b01a325192430, exclude, color 0x83054579637925624896703b46987906a867520112423831540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0864834bbaa97075239235798b5ab175680629849b14312021430, (packedPaletteRows 15 0x56101f04114081a0224882a280d10228282c122a0895042661033041d480aa20)) [(0x073152a746974561589894053a59aa8b0473ab18b842123032190, (packedPaletteRows 16 0x6c1015401a840f4087a014c901a24111108848340c1a0486c2066083300ad4816a20)), (0x076b42a5463829832a7693850459b18075a9756aa512113036240, (packedPaletteRows 16 0xbd003d041e8117300b94044880a204b04838210c091a0296c20b6085b00914814a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x843951a560739695422695a481866570a2768ba341212081340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b741a245058b8a36494637b1654687a1ba85675602113032840, (packedPaletteRows 17 0xfa003c0115040a81054027940444826121305008224c0c260292c2076044b00a54812a20)) [(0x12937a71465b90863450b567b3428769318985676542125032140, (packedPaletteRows 16 0x1c01554022841530089105450222415108a8825440820292c2096044300a94814a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5839147466932946a754174b816027839865b27001225135640, exclude, exclude, exclude, color 0x01b7a348a193034b9776b8a4876ab71023a9665926412012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6389020a465724a2704a6539b54981670588375a7a12113536240, (packedPaletteRows 14 0x27400d8086c011d082e810928099205c420a2057048a8125b04258056a40)) [(0xa9824068463952857603457956b981470b8b32a67b12113034290, (packedPaletteRows 14 0x2b8015a00ac20560417010522058845c40ae084d030680a3b021d804aa40)), (0x569279a5460342328803456aa48671508477a489b812113035260, (packedPaletteRows 16 0x6e002e0217004d4207a014cc026221310898823c40a2121504896084b022d8056a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x917584a87a442b72854baa4b173ab5702b57865031312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb185a07486a8472357249a5894a1b35a790293866531912021340, (packedPaletteRows 12 0xbe005e802f0417810bc012ca01e12050426610330419810ea20)) [(0xa17580868bb74b23a72b4a85945163ab5702637a6531412021340, (packedPaletteRows 15 0x568027011340859802ca012441310878484c120a0852c2096083b02198050a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8216a89ab455378609438713b92a967845456b5102321042630, color 0x216677aab83953464b2567a74b155670539b2b9301412021340, exclude, color 0x310299a4650826757453b9a71b68b74975b4aab061213531620, color 0x2683159b85aa958ba7543a7346978360732a846104162032150, exclude, color 0x312583a54a6782b8402a54a913056847678922b741612071630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x165970ab462876ab539845068691503891754793b732114034260, (packedPaletteRows 10 0x26500524028a03c481e2105042a818540929a008c02)) [(0x1655842746709a2a538405679b815076319a7392ba32114034250, (packedPaletteRows 12 0x6e004e021a840d4086a0144c0222811120888244409e0916c08)), (0x89470975465396354602a549b562a13806726a17ab12134032150, (packedPaletteRows 13 0x11c008c2046042301118029a044d0126804f280b8845c121da008c02))] [exclude, exclude, color 0xa21596746820378138549b8a49690b2a95ba60b043125325680, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x697012365a470b68a875435a988052a6485a650213134243170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95358a04667842366b5a7a16237410838a79210042115235460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb4a203258718a15693697ba46574b7169b059ba29742613013240, (packedPaletteRows 15 0x6400e8211280291004500e120304878222c109e0486d0086104304218110c02)) [(0x01689a2456307435b4957a86ab81627658063987b821413031240, (packedPaletteRows 15 0x3e082a811330089403c8826281312098844c410e0a1504828125340158216c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x873a4a66323568974a908133928790582754607101524124530, exclude, exclude, color 0x576849246351285a8b519a358720793a9a41867001274134250, exclude, exclude, exclude, exclude, exclude, color 0x42923876b81b97565b60493379ab70954854606101326452130, color 0xa7b014289294826336874ab6b9a8567093a8b59142313061240, exclude, exclude, color 0x2580a345696ba93795486a16b768217076b85b8103215713290, color 0x384078b0bb72a56458a73ab641276580569287a121413036240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35671b4687469a73229075b8b83a2a890b365a830102115235470, (packedPaletteRows 15 0x5e0216a0134207940449026440312018840c412a089501446103304198108c02)) [(0x5341754603582697ba8025638964b68a91b91b62b702143234150, (packedPaletteRows 18 0x1704158105c043d402a820740278a03c441e210f104788154242a0a01044a8185308298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5821947730a8246537a0649a917889759a72560041213531240, color 0x06b8546a35b573a43970a4859898a02528469641212140312b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89602b0a791754354b8a3b920751a39017895456b924312812430, (packedPaletteRows 11 0x36802302118085a0434c01a5007220a84854142a0615014)) [(0x034728a3a519b073b9585947a1942b66593a0b655612421012340, (packedPaletteRows 11 0x3d0822820d404a94024881e24110908828440c1a048d014)), (0xa351847b4608961b4a9278054669a3776ab8991ab623132023140, (packedPaletteRows 13 0xba000c20560416600928059202c88222111102282804110a0603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x39249ab8a1092ab4816ab3589b5184872446558021316046230, exclude, color 0x76386844b5972b53274583681736241087ab81a023115054260, exclude, color 0x6589a057640376a92073a914398a086745a7698121342142630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab8404603488b392309657497ba620796879a69161213a31240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0298134687695074a384289675a7437a860b76525615312021340, (packedPaletteRows 10 0x2f0045420ba014ca0264403104b88124241a0917042)) [(0x0b861473a792a078246379b68a5a64897b029a5b6531412021430, (packedPaletteRows 9 0x3500898044a026480310838481c14160907030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x642496a35908bb1a7837846a47701a9587b561a052116975240, color 0x06295b456935aba88652409786a8946b3a26b41142113032a50, color 0xb4756a394783456228b46578941756805268369013212071340, exclude, exclude, exclude, exclude, exclude, color 0x57a01949530872483a49a8725a6556708653968173412021340, color 0xa4802536790a4237b87b98a57b18975079b658b3142120a1430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86732048b60149168b335867a5b78576ba04b5a79724312012430, (packedPaletteRows 11 0x56022300434206a0435009e5005102b8485412160883024)) [(0x095362a7baa1401968425867471957839a03a5878546312012340, (packedPaletteRows 11 0x3d0126804d30059402c881a210d102284854142a0903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2a37916456047769828b6951a6488ab49478558031212031760, exclude, color 0x5a2961a4530877856965a12659678a29879269a031213031850, color 0x0727854468ab0463925783b276a463b0659b459132118032a70, color 0xa5789b44a0525138308479ba38085746649a2b7121312029530, exclude, color 0x6795a93462124ba61458793274ba0693a56b737001325125640, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4739aab174085b933825a5a9b8085647b274998201312572430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a57103b830385764487a625b487a3586b02ab676521412021340, (packedPaletteRows 12 0x9d004e402708138109c044e0086a01540459400c422e0907024)) [(0x02647359b586a05ba9b61a54a57293487601984b4a12321062350, (packedPaletteRows 16 0x7c804610268215408798044901e240f11078814c24220a1104818214c0c0e0493014)), (0x9a5810898b0b3547b72b4985b417a35a7902a7396531412021340, (packedPaletteRows 8 0x7c084e022a8205402594024881e1205042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x846409973084a2b37ba9257676a891756802983a5b13212061340, (packedPaletteRows 12 0x8c083e021284094104a0454882a2417110b8485c142a0497014)) [(0xb487a9940138741632984b6a68b74176b803a6b75623a12012340, (packedPaletteRows 11 0x5e800308178203a0154c0225001140a88454410a120f030)), (0x496b09ba30742a35875a298b865791865705973aa213212051340, (packedPaletteRows 10 0x1340098204c08260226841340469401c901a440f090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x045836172574639a6756a90127389a90547592a81832141042530,
    color 0x621459785670929387638401a58a93406a847456a712321041630,
    color 0x924180574676a931a4603745895782490868a61365a2123032140,
    color 0xa31890655393724276a6824a05456098a37278357516412091340,
    color 0x38a1692745209575384896319176a65879a576a8a402123036510,
    color 0x036217585698a0394857243679a65a49650642a74a12193032180,
    color 0x5871826446377435820195869651a3456a76a975a901232031480,
    color 0x3975204674067885781a9643a4859461a95693a55a12123032780,
    color 0x3949650746a8163427261598a85918a4370578a42001232135460,
    color 0x01379856a947456822a405877281687a039649355631215041320,
    color 0x53918446975a635722067539a48567a60181a7988602143234150,
    color 0x70038561366a7324389967250a589744a09689a5a211242541370,
    color 0x24a5109487038749238968a4255a164567078a396731512021340,
    share 0x5918248546079173b498067542b65670359965b8a231232036140 (packedPaletteRows 0 0x0),
    color 0x9a583716647034263792039513685075648849a2a541812021730,
    color 0x045aa962466170295379458696a358579a0253847813214013260,
    color 0x672047469a8183a521849507a538636579a729a55901234134280,
    color 0x3776539881a4306259a90a147329876012976645481522a061530,
    color 0x2669738a415820957460a19643546a417853492a8712373051260,
    color 0x7826654745938031a4821645846a5539768a75261a02131032740,
    color 0xa65880523a2796769953a604638140945a87423a4912117078260,
    share 0x925b16378398735844785629a419637a560286b36501412021340 (packedPaletteRows 0 0x0),
    color 0x84285746934172a9439765801a682a937625629a6701015325403,
    color 0x8928a54660493759673605a896247037519a57185a1212a032160,
    color 0x8710939609a74a39874a6825a8146375860638a55621412021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2180 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2180] tree2180 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06a15a2437488245694805a35a94628576091b957631263031240, (packedPaletteRows 8 0x9c080d4022440310818814c24260a17042)) [(0x0a4b23792a90742a8157468963b95398a27b086b5618431013240, (packedPaletteRows 12 0xbc803e082a820d408b98014902e2207084182834120a0843030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8404a8697b5a295b35b680479814025a89296561312a3031240, exclude, exclude, color 0x6a3052207414ba4167a85984b5ba7862307698b125331046250, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a607189b049386a4419a68574b5386a5201952a5635231031240, (packedPaletteRows 11 0x5e1012820f40869205c50121211084b8283c122e0897042)) [(0x8b9209a4346557648064157b6b1491760287256ba531235031240, (packedPaletteRows 8 0x8c2046022300575007a0114c0264407048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8326a7465804a90a985469184a736182a325959102315612340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareSome 0x87b025745764a9610836922a39839685047649a19613251013420 (packedPaletteRows 10 0x1708118027a043d00ae6017240a9102c122a0615024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9070b4458a93ba64825791698473618083a5ba5212315712340, exclude, reject 23, color 0xa80a308b46794275968954b11986b3507b38956214512012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09679b82b0a824323ba895317ba1785a49049a875645312021430 (packedPaletteRows 11 0x5608268103404698034901a440f12078880c41061091048) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x083a1497878a329347a05b7893a570b29845656212514041230, exclude, exclude, reject 23, color 0x390584976738508a91476598289350a7a172565142361012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0762a29384813563a809575728a495780a6a84576514123032410,
    color 0x4a7203a30956a84675798642926576371589059a8611234043120,
    color 0x04815764534a965a827905647a648126078a82976932135032140,
    reject 23,
    reject 23,
    color 0xa826247545604580173692973a830954768865917913241013520,
    color 0x9a517634608594302847a6487951036a875a75897623112052340,
    color 0x976083542a7175642564a80189a463027a489869a413521093750,
    color 0x537208640a85396a4849a567a649727638065a199712135032140,
    reject 23,
    reject 23,
    color 0x435906830792235267158964a75a9536470759a38a12141046320,
    color 0xa2646757735a941948a5271768a3140a986283948903112026370,
    color 0xa317527594489a19182705692a33249586a8756a5604137032410,
    color 0xa3029709841786a82679a363a8591568740289565645312012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2688 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 2688] tree2688 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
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
    color 0x178869394a27053975a6a80742a3179516a495464002312621530,
    color 0x293805a7840184a467335279a87964a8657106255619312012430,
    color 0x9730138684a064376a9a6398829534682975057825142210a1430,
    color 0x584074a46330929511a69587a8754625397807659123121086340,
    color 0x0a8a984749601364776a491857968928367a038a6521321012340,
    color 0x924387aa358094458160a4586767592307a927155612138023140,
    color 0x928a04954646a87381605a1239637873290a63596912174072810,
    color 0xa3509242181063935711769a5a687729a356086a6847421052340,
    color 0x7583054a4295324a9063178583a64278a903467a4912191087250,
    color 0x3930a94178a342a576451978a58622978a5307595681421021340,
    color 0x548069266a5492675397850487419201a4786a787413213031250,
    color 0x876752895408659231259378472a99346527032aa901641341680,
    color 0x96943437a495273818670529356a81a8760435837802112a26490]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 3074] tree3074 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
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
    color 0x083a567a19482767230865a852734a750899573a5641216013420,
    color 0x463803a7450a953745791a46a9567268793507989512621021340,
    color 0x43508167499072a452a79546579466385706357a89123120a1340,
    reject 23,
    reject 23,
    share 0x87a41a939653a3514568792567897385260631b95602421021340 (packedPaletteRows 0 0x0),
    color 0x9458067606a138a7a13489a47922784596063a575912323024610,
    color 0x935426848207483136854757896245a796076251a901391715280,
    color 0x308636398a744892081a97a7956794a806395a725612162023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3104 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 3104] tree3104 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3974628947a53809546a80a16732a73906178429546a81225051430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6146] tree6146 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35a48091437678a79425087452692a642360892a875561135023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6148] tree6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x624327489a5a96057306a5284589a480713569758933411120627a0 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6176] tree6176 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4539706569a84567a208915632389762384097841a3a71221031450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6272] tree6272 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x48039734660a8a27459524a76796a4873695102a519561132023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 1216, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1216, 6656] tree6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 1216] [2068, 2180, 2688, 3074, 3104, 6146, 6148, 6176, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2068])).mp certify2068 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2180])).mp certify2180 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 2688])).mp certify2688 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 3104])).mp certify3104 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6176])).mp certify6176 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6272])).mp certify6272 ht
  · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1216, 6656])).mp certify6656 ht

/-! Split the outside-star certificate at the next block. -/
