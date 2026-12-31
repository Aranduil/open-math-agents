import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1

private def H1 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2592])
private def H2 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2368])
private def H3 : Prop := Classical.choose (cover_form_goal 0 5 [2060] [2066])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3
  apply (Classical.choose_spec (cover_form_goal 0 5 [2060] [2066, 2368, 2592])).mpr
  intro m hm ht
  have hparts : ([2066, 2368, 2592] : List Nat).all (fun m => ([2592] ++ [2368] ++ [2066]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m
  · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2592])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2368])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [2060] [2066])).mp h3 m h3m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1

namespace RangeProof1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2592_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x04737259586210aa18469a287678458a36495085496561321014320, (packedPaletteRows 7 0x4e2026900f28079203c810e2405048)) [(0xa3407a5749a81362160428597658279764305a8679a561231014320, (packedPaletteRows 5 0x920899024430220893024)), (0x08429a56829916a3175680429a57487468305a49a35561321014320, (packedPaletteRows 6 0x22840f40428843c2126090f044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68245707395a4185367a891241498357a469942a356083012627510, (packedPaletteRows 8 0x6c404e00a284034088a0154302a0913042)) [(0x21960923574857a7a87584619427a6863295a861532560431012340, (packedPaletteRows 9 0x158023a400d0826501320899013448221811048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6793415598124a69647209a838a629680475a157836081023375120, (packedPaletteRows 6 0x1710158024a083d022640450c0)) [(0x68537a02936749a9498412536a5981785460451762a0a1032215730, (packedPaletteRows 6 0x1300514808a0154820e210f0c0)), (0x01a3479485298578685a603197348645a90767912a4562231014230, (packedPaletteRows 5 0xd402a9403c820e2813048))] [reject 8, exclude, exclude, reject 8, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x683973858674a6154320549295a7a7903268794618a041021123650, (packedPaletteRows 10 0x171011408aa0224900e410720258605421120909044)) [(0x8a36759563a75186437609249786280a7954952834a041021123560, (packedPaletteRows 5 0x138024a041c820e408f042)), (0xa867358543a4517648a40969476237098a522593a87071021123540, (packedPaletteRows 7 0x45020a804d280990434811a4053048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8340753628928a9122061975a728a6a976504337648561451013420, (packedPaletteRows 5 0x74803a045501125015204)) [(0x86307a49327a2649520193857a5689735940a65786a561421013420, (packedPaletteRows 3 0x4e201a8407208)), (0x8240783623526897a309657a271825a574908156a98561413013420, (packedPaletteRows 3 0x550112500d084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5483675a4894936529763028a7164a3087942397a51081012217560, (packedPaletteRows 10 0x171013810aa402508128055280890444808e2407108)) [(0x16340899a4253889608a1736571a597826192956a1456a274014230, (packedPaletteRows 3 0x3502126007208)), (0x7962534546837987a365a0249a1985406a3843a7921081012216750, (packedPaletteRows 7 0x3e2022840b280690434808a2407090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a2479973818576551026a852a98a649718453a95643231014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x76345a0a419538528268413a9469938754a0839a627081012726510, (packedPaletteRows 7 0x3e201a900b4206a021484122409102)) [(0x9785a30a597564289674218a5564369718a0412a839061032127350, (packedPaletteRows 6 0x1300554807a0124809a1207084)), (0x8497538a457698692291406a7654570a931837816250a1032215340, (packedPaletteRows 5 0x154804a1054a0264045090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0975248735862a6343a906757a859a0782847a915613124014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48716a0a39543867994856a5634795681a3035192670a2012275140, (packedPaletteRows 6 0x1310114208a041d00aa500f204)) [(0x84624177385a36a78930526958a7569048373794628061012295410, (packedPaletteRows 4 0x4a1034820e4045120)), (0x27893a4453695236294268a1258765307891a891735560174014320, (packedPaletteRows 3 0x5600aa4053108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a92a30974654358736428a194569868574084271a5051032162730, (packedPaletteRows 5 0x11802aa105502264813202)) [(0x458286a749054669730279a18714398607459a72184a91312052630, (packedPaletteRows 5 0xb4205a042d008e4211208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09845818a536797539240a626a98679a3085a743628561124024310, (packedPaletteRows 3 0x5600a68413402)) [(0x06839a4583291aa2645706941a587468903a9a32758561712024310, (packedPaletteRows 4 0x3c8035021a8047140)), (0x098453175a350867aa647282879672683a50a842675561134024310, (packedPaletteRows 3 0x4d08268093402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x028678a39725954781305a23a918475380a9a534976561412023410, (packedPaletteRows 8 0xac0135400a804d300890134481a210d104)) [(0x87407535a976a6930251698218a56924805a92368a7561413023410, (packedPaletteRows 5 0x138027a103d021e8089202)), (0x839406559a28a570723a8946843a7a6130952318956561412023140, (packedPaletteRows 3 0x3d0126410f204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089834a9453897657476203597a6522976108a27a68561134024130, (packedPaletteRows 5 0x158808a4045020a8093208)) [(0x09774938712365638a3825409864394560981742876561152024130, (packedPaletteRows 4 0xac0855042a420f208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5867399465145a2463670a289a9786187954735a421480012217560, (packedPaletteRows 6 0x2710114808a105502228047210)) [(0xa7681524a814398499680472346375391865395726a530012267140, (packedPaletteRows 1 0x13410))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0363748547a50198547186a92a98253897a07862a35561214024310, (packedPaletteRows 5 0x74803a1034a01a480d204)) [(0x23607448a57263a980a41978587585a3907297285a6561134024310, (packedPaletteRows 5 0x138023a0134a01a4093202)), (0x9a77363654528942525709a18654698013748149a76041032126350, (packedPaletteRows 5 0x11802aa10550122804f280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x548796631aa258754620439984a13a5094872469378081012326510, (packedPaletteRows 3 0x2e2017004f420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x586350a9354a7267829a614273963a4679509a47853071021143520, (packedPaletteRows 5 0x114808a04450126804d202)) [(0x07a53998464205a23816a7985376697a38503728495561142023410, (packedPaletteRows 6 0x27100f4806a0254902a4115202)), (0x087879a36562a4525a139073965843a079689a28476561142023410, (packedPaletteRows 4 0x9c014520128087208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5277634386953598692017aa1843630598749475823081012426510, (packedPaletteRows 5 0x138022a1055021e500f208)) [(0x51773984a589a95367102a892346480a7539635a814082021417520, (packedPaletteRows 4 0x1a1035009e410d202)), (0x68475a534937326051296a8765849380a6742496387a81012725310, (packedPaletteRows 2 0x229001210))] [exclude, color 0x819a66a9321967204738a5379455179a6742a5695640312024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x56294078248a733750a178964986144a93126569a53a41027561280 (packedPaletteRows 2 0x171007420),
    share 0x072a5497366702a1939a5641846a7998a56081293a7561423013240 (packedPaletteRows 3 0x46009e8411402),
    share 0x083856a534274979a672598017284190658a914a763561a23013420 (packedPaletteRows 3 0x4e009a8211402),
    share 0x082358a72419a86795309219a57649a63058381647a567421013420 (packedPaletteRows 3 0x56201a8411408),
    share 0x760a24258379376895a376149685a489625098175a4561321014230 (packedPaletteRows 3 0x6402a808d402),
    share 0x5381a7762845985045a9367a2567679041a84816392761023423150 (packedPaletteRows 1 0x13420),
    share 0x035497a216387122487a5066597aa6504789487a651568231014320 (packedPaletteRows 4 0x9c401d200e8087402),
    share 0x9721a658698473a4536209158691824580796a753640a1023341720 (packedPaletteRows 1 0xb880),
    share 0x06278389a479a3a564835960739a5170269a9a72451561214014230 (packedPaletteRows 0 0x0),
    share 0x985380a47321a93a77154928664549768310683927a061052214350 (packedPaletteRows 2 0x2b100f810),
    share 0x827083649894a7a46a19207176250174569847a9586563253013420 (packedPaletteRows 0 0x0),
    share 0x08796a95423507827814a65a562849753a6068a4319561231014320 (packedPaletteRows 0 0x0),
    share 0x4256a775a9868636298034a93647380142977823915031015425160 (packedPaletteRows 1 0x9802),
    share 0x86533a67a1455191730a29497a820987463574a9638432021517620 (packedPaletteRows 1 0x11880),
    share 0x68a549349a7126286561402974768a9503841aa5738071032215360 (packedPaletteRows 0 0x0),
    share 0xa9254a6952378a79624786187192136079854a68359560134014320 (packedPaletteRows 0 0x0),
    share 0xa985406746a52366298731552a9338514290795238a031047127460 (packedPaletteRows 0 0x0),
    share 0x245a9567867a3181478930aa93657a9482566781295560321014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3136 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 3136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 3136] treecertify2592_3136 (by decide +kernel)

private def treecertify2592_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0487a512a3769289a39870645a93656249508a4768a561321041230, (packedPaletteRows 7 0x250812811120878903c421e208d024)) [(0x08439a89265712321583605a7a657872a46089a5769561431014230, (packedPaletteRows 4 0x994024820e210f084)), (0x08425a3a9731a623579370586678959264708aa6589561421014230, (packedPaletteRows 4 0x7c204d01124113024))] [exclude, exclude, reject 24, exclude, reject 24, exclude, exclude, exclude, exclude, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x035a5498426730a7967802943627180a869494a8756481123631520, (packedPaletteRows 7 0x5640270047402594054482a21050c0)) [(0x0547612836598049a374a9638a694785a91714378a5382213052160, (packedPaletteRows 4 0x7a802d0816810d240)), (0x652058938407a25a96734a91294578164a9514a7365788213013620, (packedPaletteRows 3 0x1ca00a41090c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74630829a05741869a62945388a7599564a02458a67581132072130, (packedPaletteRows 6 0x2b02075004a0434a01a4107108)) [(0x798467a65502319a535802a49267985604a7a431876081123436120, (packedPaletteRows 6 0x2b00534028940244216090b042)), (0x745302986a69713840538a2469a4656a85072471589681132072130, (packedPaletteRows 5 0x1584029011c422a1815042))] [exclude, exclude, exclude, reject 8, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x6370255705741a9a76849584a96564980948163a4821132032170, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x038697593472916545863a0761a524a0586756978a2a81123023410, (packedPaletteRows 8 0x4c201d00a2500924089042430261089042)) [(0x58020657869a18254a27960493a7309754689816354a61321413520, (packedPaletteRows 3 0x45020a210d048)), (0x5a40a23987691825406597a2876534975068871a543681321013420, (packedPaletteRows 4 0x7a2055022a8089280))] [exclude, reject 48, exclude, exclude, exclude, exclude, exclude, exclude, reject 48, exclude, color 0x783578a6206a13a4652049491a836948764279589801132427310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08235a697a458341979312a06a987665a0497886945561231012430, (packedPaletteRows 7 0x3e0422840f410290414810e210d084)) [(0x06278369a548033a58329a574a84964571698049526561712042130, (packedPaletteRows 5 0xd42029403c481e2111090)), (0x08238659a5a8474196971053aa5679749a6082a9728561231012430, (packedPaletteRows 4 0x3a8045020a4107108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x930345794672a4a901758667385856a40737846a5621281013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037157a937849585646983a0752946410695a465812682123023170, (packedPaletteRows 6 0x2b004740279403c82062409090)) [(0x0941547757386a56aa683045787a94a186493456291682123031270, (packedPaletteRows 3 0x5604268403108)), (0x0a3967a85741895947538046a6275a561a891469352482123023170, (packedPaletteRows 5 0x13900aa011ca026210f090))] [exclude, reject 5, exclude, color 0x67a02143764951a75968248594a45a967943751a5830123063120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa6878315a0725929a092467a85643490861547859319511320243a0, (packedPaletteRows 7 0x26009a840d40279803c481e2087084)) [(0x4527a3184049859856528097a6540a697341389a624a91132026350, (packedPaletteRows 8 0x7c8036041ea00f30078903c409a1211084)), (0x096561349524878a77a52910465434706a582478a36a71312026310, (packedPaletteRows 4 0x8a104d0126804b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0819512a663a4967a7950843a48575864093546978a482231031620, (packedPaletteRows 7 0x4e4022840328079020c80a6210f084)) [(0x06a3541966398a4277a403987594587a40611492678782132021630, (packedPaletteRows 5 0xb404890454808e210b084)), (0x0893571586479aa6872306479462256490786435a89481123023510, (packedPaletteRows 2 0x2a8411408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 5,
    reject 5,
    shareMany (0x093547259a864698a360427287a475416089a619875671213035120, (packedPaletteRows 6 0x1720118104a104d020e404b108)) [(0x43750626a987a4895a31406615a4084956728659437291213035810, (packedPaletteRows 3 0x46008e840f208)), (0x0875478594a2a162a361409952a73940687546a1937671231035820, (packedPaletteRows 5 0xb9008a104500a6410b102))] [exclude, exclude, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    shareMany (0x5a87151463a765490632817749a82768a594348269a480213032510, (packedPaletteRows 5 0x138105c01550826820f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x09761547658039374a8039125268a482905764958a6541321a21730 (packedPaletteRows 4 0x7c805604268413408),
    share 0x0825769837a49575156324a09a45869048a76429a18481132032150 (packedPaletteRows 2 0x22840d402),
    share 0x734697a60562349788024539a4a858907a612458176681132021730 (packedPaletteRows 0 0x0),
    share 0x65a531943047867247a03988957a08a951641478625482132025130 (packedPaletteRows 1 0x15900),
    share 0x590674a77a266283046189a45893839a4075746a582281132035710 (packedPaletteRows 3 0x4d08228093402),
    share 0x7a90232589676543678140a495a380a7249554178a9081321451230 (packedPaletteRows 2 0x27200d420),
    share 0x67759405a196a6810254837497a883607459348967a582132032610 (packedPaletteRows 1 0x9408),
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    share 0x7420896106951835a95a6423786a72a1859760376a8571423034120 (packedPaletteRows 0 0x0),
    share 0x5a26757615830464a2438973189a8694a75194a2865470312012630 (packedPaletteRows 0 0x0),
    share 0x31257a45a38294676240a9885697a69481755498163670123035120 (packedPaletteRows 0 0x0),
    reject 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3200 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 3200]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 3200] treecertify2592_3200 (by decide +kernel)

private def treecertify2592_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06489a38628513731a73a05987936a9a87206497526561421014230, (packedPaletteRows 7 0x56200a880928049044442261093024)) [(0x084699468281a75375956270aa27467450a3685a389561321014320, (packedPaletteRows 6 0x2690114208a0454420a1813084)), (0x92461a8150a6927378483095a7a85385a7249654698561321041230, (packedPaletteRows 5 0x1840490434481a2101044))] [exclude, exclude, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5623a93277610458477842a394785a936485a436895081012512670, (packedPaletteRows 9 0x13880ac0135201a8415402994014808e2407108)) [(0x2957a84264a80593545198736a6897426a171974362670013312450, (packedPaletteRows 6 0x231013420aa043cc016500b208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82365571949a12674a6309278957a868740575968340a1023435120, (packedPaletteRows 7 0x4620130805408a90834422a1209048)) [(0x432a78976786a35566a2591045981440539895a4217071032142360, (packedPaletteRows 7 0x360422900740229404c80aa210f048)), (0x45639964aa79481658125a3047a8458065272a73169091023123640, (packedPaletteRows 5 0x118105a013c821e2111090))] [reject 8, exclude, reject 8, exclude, reject 8, reject 8, exclude, reject 8, reject 8, exclude, exclude, exclude, reject 8, exclude, color 0x9638964a357256561a870484926a03589a4875920512031241360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x629577835498a1254a68290a74363908a56785a6973071021163520, (packedPaletteRows 9 0x98404a201502264107204a8842430120889042)) [(0x96823752658a01956a89734a74823975a640463a975071021143620, (packedPaletteRows 8 0x4c012500a2500b24089024480aa210b048)), (0x975478a3926a01445768259a263839487560645397a051021163420, (packedPaletteRows 6 0x2310114807a042c822a21050c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa36872984098a341502513a6772a659720546886529561431012430, (packedPaletteRows 6 0xe810d28099024448222113104)) [(0x0628a9a367a83441735910268a87697249806a85927561431012430, (packedPaletteRows 4 0x9c403d010a410f084)), (0x038267825574936939352a604a435646a018574a978561172042130, (packedPaletteRows 4 0x9c0844c0224113090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78065a9164a79239a9874236546375498560265813a5a1012248170, (packedPaletteRows 6 0x1f10114803a1045022a5007120)) [(0x697a43a458103928987a65243453677916a013682a9095012276140, (packedPaletteRows 7 0x1d20268115300790144442a2111090)), (0x5602737154863a7988374a926453674956a0a6381959a1012245170, (packedPaletteRows 6 0x230215402a90114480a2051090))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x45352867120a3798658a9471465197a40a6782430718023316250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a83521933497a7824572980656453087691986712a071042165340, (packedPaletteRows 8 0x9c0115202a841540438901c4092120b084)) [(0x48732a824a489397a219075646546a917058593687a071032162340, (packedPaletteRows 6 0x1700514205a0154a00e208b102)), (0x8473221799a854a690624a5715645308a6796795138951032162340, (packedPaletteRows 3 0x462012840f300))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a62793587259441363082987a437836a0543461587081021416520, (packedPaletteRows 8 0x9c404d202a8415402694034820a210f084)) [(0x579832415650293a4786a32a941343a5789063487a9081012267510, (packedPaletteRows 6 0x17004f4086a014cc0222411108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8935954729a438762a4107963635417680454658172071012265830, (packedPaletteRows 6 0x2b02134209a044d00aa4215110)) [(0x359a349a2634877624a7012936459186704585174a6071012265830, (packedPaletteRows 4 0x8c014480aa2415108)), (0xa25027a3407a986573548126981643678540798461a981312052730, (packedPaletteRows 4 0x4c20150096410b202))] [reject 12, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa786196403962545873904a3875a9a5728362813975561421031240, (packedPaletteRows 7 0x6102b004f4202a0134481a210d102)) [(0x9736178408652949835704a8395aa287635925a6978561421031240, (packedPaletteRows 8 0xc203d081e8115204390134481a2115104)), (0x0873636527531aa9852a08641859634a805798a2764561412024310, (packedPaletteRows 5 0x1380279044c808e2407102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074694a39485a983a6508712817a826a5049983a462561123023410, (packedPaletteRows 6 0x1e840f4047a0134480e220d108)) [(0x067467544925a2829180a763891a873a60459845763561312023410, (packedPaletteRows 4 0xaa1035021e4113102)), (0x04673937a849a9437a168052698782a045699478a62561123023410, (packedPaletteRows 2 0x1e240f104))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0745369948a9282856340768a9590861a87316295631142023140, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02859876a5397465a3782610976a324970562a2a485561431021430, (packedPaletteRows 4 0x9c405610224111204)) [(0x8272426837150a98660a38527a5476076a195453a89561413034120, (packedPaletteRows 3 0x15080a810f280)), (0x83a6437927150a953609758327a3980648197a58264561412024130, (packedPaletteRows 1 0x5440))] [exclude, exclude, exclude, color 0x0244a6817898a5574a03699857271965028897526531364024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a698412465a37364253869075837990a854932581a081012452170, (packedPaletteRows 6 0x270055420aa0434a01a410d202)) [(0x5875674238a691457197a8503a98651487622a39146960213032450, (packedPaletteRows 6 0x1a90114208a011c901e410f202)), (0x654384a7376091274a54972837965a3854909315a26081012265170, (packedPaletteRows 6 0x2b02138028a405484124109202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9275a586486931357631029a4a2587a930655a94678061014342710, (packedPaletteRows 6 0xa90094402a0215009e5011204)) [(0x4675a189893a6527a961827055645409378a3891724071032241360, (packedPaletteRows 3 0x56201a900d420)), (0x6943237a5730a8768a18975245643a8416908a17296091052261350, (packedPaletteRows 4 0x8c014d20125009202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a84783a976312147a50149325a85798403645973a8042021195720, (packedPaletteRows 5 0xd8809c203600aa8415404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x638629a5946a5757a203814a9782489710655173a89071023143620, (packedPaletteRows 5 0xd8805c011d20128089204)) [(0x95837a2667a02562375891438a94a4763950463958a051021143620, (packedPaletteRows 5 0x98025a0444a0224089202)), (0x63462875849a2657a203914987a5a487106551a3978071023143620, (packedPaletteRows 4 0x5c011d20124109202))] [exclude, exclude, exclude, color 0x02887967385a215674099a42645a03968683951a5613421014320, reject 68, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x563914967853a56461832078274973085649937154a082021471520, (packedPaletteRows 5 0x13802aa1035021a8047208)) [(0x6834534173689a6451096a7a6984728590431497358082021571260, (packedPaletteRows 3 0x45081e8087208)), (0x6a875483769247115208a4923598956a7083739a516083021165720, (packedPaletteRows 3 0x25082a8111202))] [exclude, color 0x79434596471837457832095639815834a1385a960862012265170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0xa429637557a4023659027386479368056893715379a891124041520 (packedPaletteRows 1 0xd880),
    share 0xa49635a9041a387988051467a678598075691835a62562231012340 (packedPaletteRows 3 0x2520128409408),
    share 0xa834469791358a7122540687a65465a7308958a6921091032216340 (packedPaletteRows 2 0x13100f420),
    share 0x0a31857998546269796017a4875a73a860541a45938562231041320 (packedPaletteRows 2 0x2a9003402),
    share 0x59647463728a875a6487931387a94a9285302316945081021516270 (packedPaletteRows 4 0x5c405604268407408),
    share 0x79256363a40835750869a2482967078395614a63897a51124041320 (packedPaletteRows 2 0x268409402),
    share 0x574369962387a5467189a03835643807259424973a5081021451260 (packedPaletteRows 3 0x4e101e840f408),
    share 0x2684a86974502142336a852975729a947158a075634051013376120 (packedPaletteRows 1 0x15880),
    share 0x671953124793a68642538640a97685039857348a21908a012472160 (packedPaletteRows 0 0x0),
    share 0x56897a1539a7184751820a643a7625849067a483659069013432510 (packedPaletteRows 1 0xf880),
    share 0x6052379585a94647697380516a739168473a7348916a82012312450 (packedPaletteRows 0 0x0),
    share 0x5397a3792658314478012a98352479a6405314a6895086021157620 (packedPaletteRows 1 0x15880),
    share 0x647524897863a639541a607376898a027493539a428081021315260 (packedPaletteRows 1 0x13810),
    share 0x59387662a094864a647538249267784a5190287a139041013325160 (packedPaletteRows 2 0x2b020b802),
    share 0x67958476458023258561972a4a91473486917034a98071032216350 (packedPaletteRows 0 0x0),
    share 0x82466728739a0415837291aa61583749a5689a43765560192032410 (packedPaletteRows 0 0x0),
    share 0x426785342139a853456a78979a8697541a601768952560132024130 (packedPaletteRows 0 0x0),
    share 0x96a134864729574351a87094a8712809a56474235a6071023563210 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_3328 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 3328]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 3328] treecertify2592_3328 (by decide +kernel)

private def treecertify2592_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 24,
    reject 24,
    reject 12,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    share 0x6a075369358714259a82704368739638a265494698a290121418570 (packedPaletteRows 3 0x57002a9015408),
    share 0x7a90a2665801a74369840536767983908375a228749542151312a60 (packedPaletteRows 0 0x0),
    share 0x05a378693286107318427a5969482573564a9078693654121014320 (packedPaletteRows 2 0x2b800b420),
    reject 26,
    reject 26,
    share 0x76620a5938705214a98436597894374798236043876395121018250 (packedPaletteRows 0 0x0),
    share 0x756a09483698521931647823a428695703a48948357390121176520 (packedPaletteRows 1 0x15900),
    share 0xa69654375501a7443998603273a8297908635a354a8042121716520 (packedPaletteRows 0 0x0),
    share 0x8597563a7a0341957664a852326345728346a0486a7390121128750 (packedPaletteRows 2 0x231015840),
    share 0xa872973649831a29163465a7845a8982407659a6948560121014230 (packedPaletteRows 0 0x0),
    share 0x0785621166a87094530a54327392a57409536836a74942191381620 (packedPaletteRows 0 0x0),
    share 0x259167981a4739236584526076a785438756a9394a8560121041320 (packedPaletteRows 0 0x0),
    share 0x30925536987913a716078a4292a74593a87056a8476654121014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4114 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4114]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4114] treecertify2592_4114 (by decide +kernel)

private def treecertify2592_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 56,
    reject 64,
    reject 36,
    reject 60,
    reject 68,
    share 0x8307576a45974086a369a4317163a98406a94315862092512215870 (packedPaletteRows 3 0x56201e500f208),
    shareMany (0x5467a2527838316093a493765a167485983a4545928a81021017260, (packedPaletteRows 1 0x9480)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x510642847922387019a787a964245635a89686591a3793012635140 (packedPaletteRows 2 0x171015420),
    share 0x27450a4a859968348771862458269a9a3756963527a651031012340 (packedPaletteRows 3 0x56201e8107402),
    share 0x9a33a465727850659782719438642a589a34741359a461021081520 (packedPaletteRows 2 0x2a840d408),
    share 0x8457364a370865997a6948213a68931947a6132564a392012012580 (packedPaletteRows 4 0x5e004620128409408),
    share 0x4789032382476801a257293a7585a98245619a57436a91013654120 (packedPaletteRows 1 0xd840),
    share 0x5428a677926a635084533742a96a9483541738a9471971012012860 (packedPaletteRows 3 0x2e201b080b802),
    share 0x47389347285569a04a8196a74946785726181a68523652013013240 (packedPaletteRows 1 0x15802),
    share 0x875109343165a6868a6378942a5843a47593746251a392012027180 (packedPaletteRows 0 0x0),
    share 0xa03843765697a0326a35264875a6948457137548129481012925160 (packedPaletteRows 2 0x27080f802),
    share 0x65273a3477015899a4860a123539147695a8842a639390412826710 (packedPaletteRows 1 0xd880),
    share 0x24947828534a0936775a87502496a7516a39581698a563112012340 (packedPaletteRows 0 0x0),
    share 0x834249795a26514376628079a6435719a6341a56384a90512082170 (packedPaletteRows 0 0x0),
    share 0x85516974a307946a387130984926a1a4285974685a2482613032510 (packedPaletteRows 0 0x0),
    share 0x13485386724961a954728940a7436579a18685a2736a60512027140 (packedPaletteRows 0 0x0),
    share 0x16934375848750979a4a95218a47868276a5851a237562031012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4116 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4116]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4116] treecertify2592_4116 (by decide +kernel)

private def treecertify2592_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    share 0x01948366a258367a48972410895a7578590a975a216562341012340 (packedPaletteRows 1 0x15880),
    share 0x4593a75653717290869284a319a48608645778421a9a00231124530 (packedPaletteRows 3 0x362023004b402),
    reject 8,
    share 0x87230147a964a235605389674697a585790a4962581541231081230 (packedPaletteRows 2 0x2b004f402),
    share 0x08692653732910a75541a38699457856847018a96577a4231014230 (packedPaletteRows 1 0x15402),
    reject 10,
    share 0x892035a96a76a3895647406281556789740a5723849a01312412360 (packedPaletteRows 2 0x13020b802),
    share 0x0357521869a2a486564740295a839756870a6479a38981321031620 (packedPaletteRows 1 0x9802),
    reject 10,
    share 0x748683aa452034797032659144791a67039a36a2987901215526810 (packedPaletteRows 0 0x0),
    share 0x76a0593860a37455668217a94594864897202479385891321021360 (packedPaletteRows 1 0x9802),
    share 0x9025631842a0714a379354029866a7895801678542aa81432675130 (packedPaletteRows 0 0x0),
    share 0x1279543486983a60557718249692a78527962738615560341012340 (packedPaletteRows 0 0x0),
    share 0x658327a4826316989741903569a48797458a17425a8560231014230 (packedPaletteRows 0 0x0),
    share 0x824a67136095734a9604285a77195663071937984219a1254028350 (packedPaletteRows 0 0x0),
    share 0x718599734309762a80a413685685a12608a74862759562134014230 (packedPaletteRows 0 0x0),
    share 0x7305885740736a289916a438569571a926504812697562134014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4132 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4132]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4132] treecertify2592_4132 (by decide +kernel)

private def treecertify2592_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 48,
    reject 48,
    reject 12,
    reject 48,
    reject 36,
    reject 48,
    reject 48,
    reject 48,
    share 0x82076409357451926a378392a698a337a5806443876095121618520 (packedPaletteRows 2 0x2b1005408),
    share 0x924057872a6801a3952a92687687423a56703761954564131014320 (packedPaletteRows 2 0x230815480),
    reject 48,
    reject 48,
    share 0x063489752291a3785759280948a67a509834847165a563121014320 (packedPaletteRows 1 0xd404),
    share 0x785649375206731978a392442a58504a693764391a5390121185620 (packedPaletteRows 4 0xac403e00a28091402),
    share 0x87653a732590931244649a0784628a7834a596a8963961251017520 (packedPaletteRows 2 0x231001840),
    share 0x67305897438801a726a8453699a7464693705391247492121015280 (packedPaletteRows 2 0x2b100d802),
    reject 50,
    reject 50,
    share 0x86620734a352789497841307984a035624794359a16a91521056280 (packedPaletteRows 0 0x0),
    share 0x58a659356602347477348a54a73927894a308469a12390121128650 (packedPaletteRows 0 0x0),
    share 0x4930265653a872149870a83767529a9178406576a59561243013420 (packedPaletteRows 0 0x0),
    share 0xa392a76679413925842508774a563684a57949813a6560121014320 (packedPaletteRows 0 0x0),
    share 0x504752a75368091a47380a46493a092847568467152982131162530 (packedPaletteRows 0 0x0),
    share 0x5982426a3a861594647a382985a7416870596139745750123013620 (packedPaletteRows 0 0x0),
    share 0x3857642690792485a08735a6a5219480a6717831956561243013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4144 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4144]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4144] treecertify2592_4144 (by decide +kernel)

private def treecertify2592_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    share 0x07693458a3689a24a58710269528674a975068984a5653121013420 (packedPaletteRows 3 0x3d201e8405408),
    share 0x87635174870a956949028634aa35864a309875359a1091221421760 (packedPaletteRows 1 0xb900),
    share 0x072838469a450341939a1756898a67594a287065742652131012430 (packedPaletteRows 3 0x3f001e9015410),
    reject 34,
    reject 34,
    share 0x09457a986428573991428670a2658a72a0548948625653131012430 (packedPaletteRows 1 0x15880),
    reject 34,
    share 0x094850669730287639485176a67345a4873950857935321211a4260 (packedPaletteRows 0 0x0),
    share 0x574688359895046297032416a943710865734946738391212027510 (packedPaletteRows 1 0x15880),
    share 0x4a89375a8644260751a8129573976873a859466534a650121013420 (packedPaletteRows 0 0x0),
    share 0x697503643658a931807a125494827382a47063a7498942151012650 (packedPaletteRows 0 0x0),
    share 0x679957832984364a8321865092567a8472956a52a47560131012430 (packedPaletteRows 0 0x0),
    share 0x823a998760854a357563702987138609a547619246a654112012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4162 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4162]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4162] treecertify2592_4162 (by decide +kernel)

private def treecertify2592_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 52,
    reject 36,
    reject 60,
    shareMany (0x560785a2346690289a37159a883975849763a478632390112217650, (packedPaletteRows 3 0x2e20130049480)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 68,
    share 0x875403553247896a91a064a7918a9685a8965346235391221014270 (packedPaletteRows 5 0x118806c083d201e840f408),
    share 0xa75871646970259a984236a087545638a56969a2384583112023170 (packedPaletteRows 2 0x13100f420),
    share 0x0419528a3698953787a73480935a7687056a79a4615561224014230 (packedPaletteRows 2 0x2b1009480),
    share 0x75085a04687649346962a130769473893a5443189a5a91221321870 (packedPaletteRows 2 0x3800b408),
    share 0x8956323797610a64510a42853528948a4579a415896497321018720 (packedPaletteRows 3 0x6042b0053420),
    share 0x53360497a9225486287a9082316826a96a589765374981014713520 (packedPaletteRows 1 0xb880),
    share 0x7852053a4626398164a3574180989597638a93a6472891412072610 (packedPaletteRows 2 0x32015880),
    share 0x67a509894525461373a8931744137aa54796836729a392012062510 (packedPaletteRows 0 0x0),
    share 0x765a0489417872633453a78098549a835a4663a9142392112025170 (packedPaletteRows 1 0x1900),
    share 0xa88479a45341563619674032a7368929375825a3681691021027540 (packedPaletteRows 1 0xb802),
    share 0x67859748a84736564105362a9a348195a3749312758392012012760 (packedPaletteRows 1 0x9880),
    share 0x35980a764837185a59106243597a459661478a7a648781223023150 (packedPaletteRows 0 0x0),
    share 0xa59874539244180578a31679446a37739a581897265560221013240 (packedPaletteRows 0 0x0),
    share 0x359a083a871425495562a9407876494719a81465783782613063120 (packedPaletteRows 0 0x0),
    share 0x75264541a7435939aa62538078379aa683496389124480112026150 (packedPaletteRows 0 0x0),
    share 0x26510a479754a3547962a350836549a796344396827780112326150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4164 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4164]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4164] treecertify2592_4164 (by decide +kernel)

private def treecertify2592_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 52,
    reject 36,
    reject 56,
    reject 56,
    reject 56,
    share 0x85645a8a419734067266043782a96308593a4137159392112028560 (packedPaletteRows 3 0x562016900b420),
    share 0x0123a4865327815997679a524085a990a35684697a1564231014320 (packedPaletteRows 4 0xac804600868415410),
    reject 56,
    share 0x7055893a12a503436607a189548a820497a33987264932116678210 (packedPaletteRows 0 0x0),
    share 0x35893156a704197a68627a459465a79836406a98731900221128350 (packedPaletteRows 2 0x13004b420),
    share 0x697503232588a31648a0a756942468869410733a978941215075120 (packedPaletteRows 1 0x15810),
    share 0x67a501324a9890277683506a149354795a389354762094112265710 (packedPaletteRows 0 0x0),
    reject 58,
    reject 58,
    share 0x6785a31473890a46708a52349469793485a6395a861951221061720 (packedPaletteRows 2 0x2b2001810),
    share 0x6597824a78605383aa073462984679a3845143152a8390112217560 (packedPaletteRows 1 0x15810),
    share 0x437807565237913831608542a69a89986a70516a457561224014320 (packedPaletteRows 0 0x0),
    share 0x15a43288769486057a99362713576745398a3847a15560221013420 (packedPaletteRows 0 0x0),
    share 0x96345a12775a04586703628944980147589a8475931a81223031520 (packedPaletteRows 0 0x0),
    share 0x56938681a7a2633272a971485465a73459807384956850112024310 (packedPaletteRows 0 0x0),
    share 0x7054a83948352a36740728695a69983670a1691837a562114014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4168 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4168] treecertify2592_4168 (by decide +kernel)

private def treecertify2592_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 36,
    shareMany (0x890675a14a867403724540973a87691965a8436281a093212328170, (packedPaletteRows 6 0x2690134209a012ca016410b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 60,
    reject 68,
    share 0x860952073987a342483614859539782456a97345a67391021715280 (packedPaletteRows 3 0x35201a840d408),
    share 0x61580a1342683765a937492a826849798a46738a541495021071520 (packedPaletteRows 3 0x3600869013420),
    share 0x728906265a83591753847532a456197a3468a914786863012042150 (packedPaletteRows 2 0x2b0045402),
    share 0x850953446746a86a8619073a95633807a945732815a091221721860 (packedPaletteRows 1 0xb420),
    share 0x8606274a571408a7959183495a43537a96801346597093221815620 (packedPaletteRows 5 0x98808c0135201a8409402),
    share 0x43680a7297a24518529892637763293094678174365a61015853420 (packedPaletteRows 1 0x9880),
    share 0x875105294166a493786548723493a193584aa327459396012082610 (packedPaletteRows 1 0x11802),
    share 0x853a026437278a419676301a85897093865464a7932091512452710 (packedPaletteRows 2 0x2b2011802),
    share 0x87520946329541388658a793876a963752a47436591491021016280 (packedPaletteRows 2 0x2b1015802),
    share 0x864a0864a532796297931245a83135946a789347265291012058610 (packedPaletteRows 2 0x2b2011802),
    share 0x60776a39554a069a5869a7417349514983703458271098212218560 (packedPaletteRows 2 0x2b1009802),
    share 0x708a53764517459a9246190785a468380196a492835081232621370 (packedPaletteRows 0 0x0),
    share 0x408658759624177a379104851a492659804a9476a82081323325610 (packedPaletteRows 0 0x0),
    share 0x75698846964532a14723a59237583a46798093817a4480121017620 (packedPaletteRows 0 0x0),
    share 0x19567348a743066a8614a955364872835940a379158480221521760 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4176 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4176] treecertify2592_4176 (by decide +kernel)

private def treecertify2592_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    reject 12,
    share 0x58634028247936a5675a91348a458158604721a7985400132172630 (packedPaletteRows 1 0xf840),
    share 0x7644a01986539aa92817a34253198458674028a7569900132271630 (packedPaletteRows 2 0x1b800d420),
    reject 12,
    reject 14,
    reject 14,
    share 0x875054348770196569a6a73459a483689a30a356128392112028170 (packedPaletteRows 1 0x15802),
    share 0x76853499a5607124a013467a849a188703493826795941225085210 (packedPaletteRows 1 0x15802),
    share 0x874751943a63079243097862aa8634a569342348a15695112028170 (packedPaletteRows 1 0x1810),
    reject 14,
    share 0x6480a938a6503a493187524631a4521681576075289961273072840 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x27984105378a347653891a602a469508674551a2794096132521730 (packedPaletteRows 0 0x0),
    share 0x853124255734967682697530a6794aa63894934a618480112072150 (packedPaletteRows 0 0x0),
    share 0xa234665359380a6983a291845815a78756404562917947112072630 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4228 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4228]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4228] treecertify2592_4228 (by decide +kernel)

private def treecertify2592_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    reject 52,
    share 0x0427318a355784069a54679288724a5679202891a35653161021340 (packedPaletteRows 1 0x9420),
    reject 52,
    share 0x8430918a947563367027a985a641975380a474895a6652112024310 (packedPaletteRows 1 0x15408),
    reject 52,
    reject 54,
    share 0x98380164970a743875474596a468529765805631a92652121021340 (packedPaletteRows 1 0x15840),
    reject 54,
    share 0x78609176a35a34685048a294753185a470633462897932112027610 (packedPaletteRows 1 0xb840),
    share 0x578206442a83a575164032aa35976a7834954386517390121176820 (packedPaletteRows 0 0x0),
    reject 54,
    share 0x698532648a0a178234907345a435197a20345959a36952116076210 (packedPaletteRows 0 0x0),
    share 0xa3438157632695276459078687a194a78356759248a560112024310 (packedPaletteRows 0 0x0),
    share 0x624a187231987685234780671a959836a27525364a9560194034210 (packedPaletteRows 0 0x0),
    share 0x70853a7525169393a0896726a4183684907583927a4564112024310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4240 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4240]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4240] treecertify2592_4240 (by decide +kernel)

private def treecertify2592_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 64,
    reject 60,
    reject 64,
    reject 64,
    share 0x930719442a658081648a1237967934587a6940745360a2152682510 (packedPaletteRows 4 0x3e001d082a8207404),
    share 0x05448973649a20925273a6984786a471a5608619375653112023140 (packedPaletteRows 2 0x2b004b408),
    share 0x0264835a94457098773a9182616a57a938408742a65653112023410 (packedPaletteRows 2 0xa8415410),
    share 0x720057a4a686436486819038936a938457a2a357924395121125760 (packedPaletteRows 3 0x5600928405408),
    reject 64,
    share 0x5340871465a48668570a32819a273585a97046764353612210a7420 (packedPaletteRows 0 0x0),
    share 0x06543868a974a09252978a354754987156808a13726653112023140 (packedPaletteRows 2 0x132015802),
    share 0x746519768907a341608354a673a98610423939a4852932125028170 (packedPaletteRows 0 0x0),
    share 0x56a1054498870343879261a623a48476a59373869a4390221176820 (packedPaletteRows 1 0xb802),
    reject 66,
    reject 66,
    share 0x06767438a9034232a5480976149685852047937819a9a2151158260 (packedPaletteRows 0 0x0),
    share 0x938657986348602a42a157971589347a9586a754328560112023410 (packedPaletteRows 0 0x0),
    share 0x4765892756a49812819753a3a5697349a8608492a76560132032410 (packedPaletteRows 0 0x0),
    share 0x30834985796a27580579a467a86596a170825219783654113023140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4288 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4288]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4288] treecertify2592_4288 (by decide +kernel)

private def treecertify2592_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 36,
    reject 36,
    share 0x83104649680459a77297a513859a389718a650a8529652132021430 (packedPaletteRows 1 0x7480),
    share 0x680763734882a135995348a012a759496053a747a62a95121127680 (packedPaletteRows 4 0xe003620228411408),
    reject 36,
    reject 38,
    reject 38,
    share 0x7655a6634840523193883476a3897aa170584947a95892112027160 (packedPaletteRows 1 0x1840),
    reject 46,
    share 0x7598745326653418a30419785867594906823a4a816690221317250 (packedPaletteRows 1 0x15880),
    reject 38,
    share 0x8a2456461937980a547613752a37827249568a27a49650131021430 (packedPaletteRows 0 0x0),
    share 0x7a834a64579361928253978a6384574169a87096524560112024130 (packedPaletteRows 0 0x0),
    share 0x4980658407a2816323827495a956737139568057a96562114034120 (packedPaletteRows 0 0x0),
    share 0x68a3739537180a9262037945a85a460647195858926564112024130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4354 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4354]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4354] treecertify2592_4354 (by decide +kernel)

private def treecertify2592_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x51938446a77468133566a23790487695491a7573a98982012052160 (packedPaletteRows 2 0x2b0215480),
    share 0x0827597a943417a65639638052446576802a68a3497492113028150 (packedPaletteRows 2 0x2b1015402),
    share 0x63584a736820895a513729436a972474568a84a3715491021017820 (packedPaletteRows 2 0x1b0047408),
    share 0x86563424a9718394a402a95671765a987463a387291795012012850 (packedPaletteRows 4 0x8c401e009a900d402),
    share 0x7a08404635967885a962a13076783a89a2342315948091521321570 (packedPaletteRows 2 0x2b8015402),
    share 0x786678439aa56401359903756245a94845738a43a98892112027160 (packedPaletteRows 2 0x2b0801810),
    share 0x9463922a87a76943456582a74034a83895718673519351012012640 (packedPaletteRows 1 0xf840),
    share 0x655716143770a935349840915863a49a68739378526a92412026710 (packedPaletteRows 1 0x1840),
    share 0x784963954a14a52855a368704879465729613218a79a62013013240 (packedPaletteRows 0 0x0),
    share 0x76389543795418a5410427a369163aa769855438a69692012027810 (packedPaletteRows 1 0xf802),
    share 0x6748a64a953806523204397183971a85946a8369425a91712027610 (packedPaletteRows 1 0x1810),
    share 0x90373864a9462051876756403925864742589a179a8082113523160 (packedPaletteRows 0 0x0),
    share 0xa5878a53692643013941754824351a74a983942637a780612025610 (packedPaletteRows 0 0x0),
    share 0x4677548416a539529957a0328683a73974a6a392614380112026150 (packedPaletteRows 0 0x0),
    share 0x463759a7602a85a1495340817875a986945a5498376781223063210 (packedPaletteRows 0 0x0),
    share 0x5760938785124a6953629a50474a967643a824a8397480112327150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4356 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4356]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4356] treecertify2592_4356 (by decide +kernel)

private def treecertify2592_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 60,
    share 0x72587393a736094189aa0169524658458a735432678490112825710 (packedPaletteRows 3 0x36102b0205420),
    reject 60,
    share 0x8a578343686107625703a4159974046a537834796a2592112028610 (packedPaletteRows 4 0xae004600aa9015420),
    reject 60,
    reject 62,
    share 0x68876034754509312395017a924a37648a73732a568099112428610 (packedPaletteRows 1 0xd880),
    reject 62,
    share 0x738a84316504923a55047691a79565a0784348a3762952162027810 (packedPaletteRows 0 0x0),
    share 0x564835a31973467a990876412789896a7035345278a692112025310 (packedPaletteRows 2 0x171001810),
    reject 62,
    share 0x3687849453659701726501238a9a9407a9628446a87482113023610 (packedPaletteRows 0 0x0),
    share 0x457a14a48238a56763773861596416895042862a594590213032a70 (packedPaletteRows 0 0x0),
    share 0x684347753953619a5891a047226927896a35a795826560114024310 (packedPaletteRows 0 0x0),
    share 0x754798a3501a28986063741954568260947a3469a78682113053210 (packedPaletteRows 0 0x0),
    share 0x8a975982741583675963a210463a4590763825a6497a70112462510 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4360 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4360]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4360] treecertify2592_4360 (by decide +kernel)

private def treecertify2592_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x85061473a9952a3864876814948396295740a343572391021721580 (packedPaletteRows 2 0x16900b420),
    share 0x78065714a595240327a8697a449a874981305318462096312328170 (packedPaletteRows 2 0x2b0055480),
    share 0x56043273a8a8179242879563a564186a9054967a158893012456130 (packedPaletteRows 2 0x2b0805420),
    share 0x760856542958a7319647308a94329780634a83a5491091221316520 (packedPaletteRows 4 0x4c403e009a810d402),
    share 0x8a571948203a59548673519425a67983a462936748a391021027850 (packedPaletteRows 3 0x57002a840d402),
    share 0x6578a38374903541581741689468973967a245496a3192021056280 (packedPaletteRows 0 0x0),
    share 0x68a534547640237996875238a798a6968a3423a5916391012025170 (packedPaletteRows 0 0x0),
    share 0x8566a94367204a1998472315a4385987a3647432869391012027610 (packedPaletteRows 2 0x231015802),
    share 0x867796a485204136a5239873548a63a5798453a8471491021015620 (packedPaletteRows 1 0x15880),
    share 0x80573934a760a197656389aa148365a497307396582092112825710 (packedPaletteRows 1 0x9880),
    share 0x853731645927434753685197a9686459708224968a79a1021026430 (packedPaletteRows 0 0x0),
    share 0x5047196425853709a786a814398a6279358a4041a69083221631520 (packedPaletteRows 0 0x0),
    share 0xa537355479216864a6173989864a8940657a136a974480221013520 (packedPaletteRows 0 0x0),
    share 0x9056437985a62168975420a417a9a3806459246a873083112253610 (packedPaletteRows 0 0x0),
    share 0x47587815a68092943a6935857364837091641496a37630212247150 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4368 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4368]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4368] treecertify2592_4368 (by decide +kernel)

private def treecertify2592_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 68,
    share 0x0a3786489591524725648a3077695a7018598917362653142023140 (packedPaletteRows 3 0x57002a9015402),
    share 0x76958984a5980a2675036417a465428073592354a180a3121134260 (packedPaletteRows 3 0x37001f0055480),
    share 0x084738a862729a0575269186a598956473a0391756a564231014320 (packedPaletteRows 3 0x5620228083402),
    reject 68,
    reject 68,
    reject 70,
    share 0x46837457a32195045683059a4946879218673a27961700125163240 (packedPaletteRows 1 0x15802),
    share 0x087a793792694a156a23601845629248605746a8375851213043910 (packedPaletteRows 1 0x9802),
    share 0x6558697483402651a70a538a374937806a92234a781899121127650 (packedPaletteRows 2 0x3080d802),
    reject 70,
    reject 70,
    share 0x60579a74193541087865042a9a86570a81694334627481232236150 (packedPaletteRows 0 0x0),
    share 0x15a8466a2792310897259617849536975a8449a5378560231014320 (packedPaletteRows 0 0x0),
    share 0xa157468637628922398047575394389a5176987135a650142023140 (packedPaletteRows 0 0x0),
    share 0x700738a78654924651a4309489539610475854961a2a81232261730 (packedPaletteRows 0 0x0),
    share 0x4a388529695027623857a143a75874693a50a873649570121143620 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4384 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4384]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4384] treecertify2592_4384 (by decide +kernel)

private def treecertify2592_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x64586723a67385819a089341597456793482a642a97391021014250 (packedPaletteRows 2 0x178015810),
    share 0x8a0756539a62083487583419a278346a73906435972094121125680 (packedPaletteRows 4 0xae004d202a8115402),
    share 0x51687a8795039aa85095136744657260389a63a7918943221016250 (packedPaletteRows 1 0x3420),
    share 0x65084694a5784381959a803a683932a065474379516091221316280 (packedPaletteRows 3 0x2d0816810f402),
    share 0x72086747683a69aa53916484a69554839270831a572391021521760 (packedPaletteRows 3 0x5604268405408),
    share 0x933a91854687424877628591aa65296a94735047653571021036420 (packedPaletteRows 0 0x0),
    share 0x78a5689423697a47a804236596a94159748a2354781591012012760 (packedPaletteRows 1 0x7802),
    share 0x657795937a8a462484062351a843539a4768a483629391012025710 (packedPaletteRows 1 0x15802),
    share 0x87364754365182a98019a437542a689a7345136a597492021017620 (packedPaletteRows 2 0x231011802),
    share 0x758827536a649262091543a9743a436a95786485917391021018620 (packedPaletteRows 2 0x1f1015802),
    share 0x8a39875434964355061a37929835956472a8a475182671021021430 (packedPaletteRows 0 0x0),
    share 0x855716142a6745942a03158966a948367892a498a37482031031250 (packedPaletteRows 0 0x0),
    share 0x284a9667a943589657834a25437671a039853957826850112027140 (packedPaletteRows 0 0x0),
    share 0x90565834719a4a13571084964a987804965a8427356081223673210 (packedPaletteRows 0 0x0),
    share 0x8637948572034952563a198a1694759468a06372854380112426710 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4416 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4416]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4416] treecertify2592_4416 (by decide +kernel)

private def treecertify2592_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x78952383750639424172047a9133946aa047984a856a95121018520 (packedPaletteRows 1 0xd840),
    share 0x8a527a35846945074980423698a83a7094235135917901216612580 (packedPaletteRows 0 0x0),
    share 0x7880642315954a3835a68197449756a79240654a923590121371280 (packedPaletteRows 0 0x0),
    share 0x7860939354453927a062a4819246788a756043468a7391521016520 (packedPaletteRows 1 0x15880),
    share 0x86702923477689613457a68193984a9a45638048a23590121314270 (packedPaletteRows 1 0x15880),
    share 0x72608a590395283455a7312494573a8649a7209a468941261071650 (packedPaletteRows 1 0x15810),
    share 0x768a53a83570466952015948a8546aa473928642793490121321750 (packedPaletteRows 1 0xf880),
    share 0x2995133a48530629754a48176635a446907832687a3a40121761950 (packedPaletteRows 0 0x0),
    share 0x948a5625a327967636315084a3847553829a4787439a90121018260 (packedPaletteRows 0 0x0),
    share 0x6a09348552796442570561938341a88172609a698a4981235071230 (packedPaletteRows 0 0x0),
    share 0x2585516a4a0967347673419858a635718932608923a930124741250 (packedPaletteRows 0 0x0),
    share 0x0a25a94384a6323184087951663475268470a33769a965121017250 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4610 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4610]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4610] treecertify2592_4610 (by decide +kernel)

private def treecertify2592_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x428593a7652a86096a259027418958a776849a67453781013413620 (packedPaletteRows 0 0x0),
    share 0x096584725a4819039671a2739688a5a9875087412a5563231012430 (packedPaletteRows 2 0x130815810),
    share 0x02475983a7543a6994393027a375288a40767694815651281012430 (packedPaletteRows 1 0x15802),
    share 0x872056536405297834695821a938a4a4938064819a3391721016720 (packedPaletteRows 1 0x15880),
    share 0x0a2835542664a9984794803564597869805a8397621651321013240 (packedPaletteRows 1 0xf810),
    share 0xa84309575672136a52756a40936478486a73742a698801012324150 (packedPaletteRows 0 0x0),
    share 0x68788341057946736406735292549a90738a9423581391521021860 (packedPaletteRows 2 0x2b1015802),
    share 0x2a8932789693450a67a075142684876117589a68579561342012340 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x894a59a2473268927756a0318615377265a921a6894560134014230 (packedPaletteRows 0 0x0),
    share 0x35068a7520a14854997643a58698572149a08413762481723023150 (packedPaletteRows 0 0x0),
    share 0x6725783a1543699a82a8735043967a5168798412976560412042130 (packedPaletteRows 0 0x0),
    share 0x029a4856956872a16108349a76a95478a0958725316563241013240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4612 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4612]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4612] treecertify2592_4612 (by decide +kernel)

private def treecertify2592_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x750349327650278943a64a5281981a89471350986479a1216056320 (packedPaletteRows 0 0x0),
    share 0x2779209a523416875641845a603859a6857965983a2860413312740 (packedPaletteRows 1 0x15880),
    share 0x74a6192856837409485587429645690871a319372a6500312236140 (packedPaletteRows 2 0x2b2013802),
    share 0x084238857237190697196a42556a96753810694a758562134014320 (packedPaletteRows 1 0x15880),
    share 0x0842a787321495948397856025675190487a74953a16521a3013420 (packedPaletteRows 0 0x0),
    share 0x84659a9650748a4830239781aa13758032943725496931216026510 (packedPaletteRows 1 0x11802),
    share 0x590943288607399a7083527a65647804a159276a8546a1312452130 (packedPaletteRows 1 0x9880),
    share 0x236548987640a79575309812a366a1815046a792785561342012430 (packedPaletteRows 0 0x0),
    share 0x17283769a474680294521a89656a486975a3839a415560321013420 (packedPaletteRows 0 0x0),
    share 0x142759689a21a49867365028a7854a8356798a36471560321013420 (packedPaletteRows 0 0x0),
    share 0x657049755687122a6091a263898a836590743428a97971432034510 (packedPaletteRows 0 0x0),
    share 0x8514549a2967a87a5683571044659268743a4a78239a70321031250 (packedPaletteRows 0 0x0),
    share 0x8539a27308564976230a1782596794705a864785a19561243013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4616 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4616]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4616] treecertify2592_4616 (by decide +kernel)

private def treecertify2592_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x683504236aa0792453672891a897a64a39857648735791021518320 (packedPaletteRows 1 0x15840),
    share 0x9803284a738046a97357548165a1679753a0316795a651242012340 (packedPaletteRows 1 0x15880),
    share 0x67806a1385054329a518142a36985a4367909438516492721076520 (packedPaletteRows 1 0x7880),
    share 0x86608743a9053126474a2982943897a5843074589a1391521017620 (packedPaletteRows 0 0x0),
    share 0x567019837483a66a4736209397250568943a948a375a92121051820 (packedPaletteRows 1 0x9802),
    share 0x5786094748621339aa275987563a98a5604323a5476601012325410 (packedPaletteRows 0 0x0),
    share 0x685973a13046a8a98730925925370647593a2473651591821021680 (packedPaletteRows 2 0x1b1009802),
    share 0x409632a4593518071647982a57a456520a39748a741082631712360 (packedPaletteRows 0 0x0),
    share 0x158349a2866a23936a279587a259693057a13975a16560414014320 (packedPaletteRows 0 0x0),
    share 0x96052615803a47a477a8925782a93579a6806479153582131031620 (packedPaletteRows 0 0x0),
    share 0x85a4246356492a795723906637989786534aa315874480121071520 (packedPaletteRows 0 0x0),
    share 0x351aa4874826935743479069548726905a38679825a8a0121361240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4624 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4624]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4624] treecertify2592_4624 (by decide +kernel)

private def treecertify2592_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x9882095a3232187a52456a97846a39a986143067453301017476120 (packedPaletteRows 1 0xb880),
    share 0x6825a9a43575065467096423a46371438a959372841391812012860 (packedPaletteRows 2 0x2b1001810),
    share 0x87205693426915a69052381a48436a4380795489a27391712078610 (packedPaletteRows 1 0x9802),
    share 0x682045539772a47365a82099a4350687a9548476913491321018720 (packedPaletteRows 2 0x1b1015802),
    share 0x0227456954839289512680a468a738a076948496357567131014320 (packedPaletteRows 2 0x2b1015802),
    share 0x8705484760351564091732a3a4275809a4367365a18a92921318520 (packedPaletteRows 0 0x0),
    share 0x7680134a5948476302176a99a432a07953842415a78095621821560 (packedPaletteRows 1 0xf880),
    share 0x851067941a73a57a906495782572893254608a98361682431021370 (packedPaletteRows 0 0x0),
    share 0x642638839671929a4210738385a4709548361953764405021715920 (packedPaletteRows 0 0x0),
    share 0x80a51447753a728963a08453a569670958a15491762081232621730 (packedPaletteRows 0 0x0),
    share 0x27a9a894537238674152609956486483795a49635a8560121014320 (packedPaletteRows 0 0x0),
    share 0x09352a5402a7768871a69353a876987465206579284564131014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4672 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4672]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4672] treecertify2592_4672 (by decide +kernel)

private def treecertify2592_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7459a185608723368027341a942a398340a576396489a1251071520 (packedPaletteRows 1 0xd840),
    share 0x48a71095567841365139a28046379a5843768523697700212432510 (packedPaletteRows 2 0x2b2009802),
    share 0x4739655918470a63a031624954137584369a9a23758568212082710 (packedPaletteRows 2 0x30209802),
    share 0x7840184565479a86369a2343942852a730989376521290121361540 (packedPaletteRows 1 0x15802),
    share 0x8704699a20317854396a75894a3672485a90a587291561321014230 (packedPaletteRows 1 0x15802),
    share 0x67a096428725364458a136984573958374a02314597590121381260 (packedPaletteRows 1 0x15900),
    share 0x678745209847365a5491368986a342539a707314952590121321760 (packedPaletteRows 1 0x15810),
    share 0xa607594285472649a501649389358a3846a0277819a682131031250 (packedPaletteRows 0 0x0),
    share 0x964816a387250437a4729382a479a583769064839a1795121051620 (packedPaletteRows 0 0x0),
    share 0x736524849186a5784170a292659a489a736517a8356560321014320 (packedPaletteRows 0 0x0),
    share 0x893875a325484693a1679059a457647239a82873164740121061250 (packedPaletteRows 0 0x0),
    share 0x943676687a03795a517842348579829a546026a8159530121421670 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4736 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4736]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4736] treecertify2592_4736 (by decide +kernel)

private def treecertify2592_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x67828391206745a8535a91486748a345632970456a7591021371280 (packedPaletteRows 1 0xd880),
    share 0x8763541605438798a60591a273a54940865313685a4492721021870 (packedPaletteRows 0 0x0),
    share 0xa56353792963788a267081a59654387a105491458a2701042241360 (packedPaletteRows 0 0x0),
    share 0x758763a5506128a34683249247a34836795034965a7891921017520 (packedPaletteRows 1 0x1840),
    share 0x86785348052a49970916a35634a82a907684a476218491321017230 (packedPaletteRows 1 0x15802),
    share 0x765983758702a4820846a9593625058a649364a9731591321016720 (packedPaletteRows 1 0x9802),
    share 0x93856727069468aa56243873986582315a9042a5319501014423160 (packedPaletteRows 2 0x1f0815810),
    share 0x757184a1368905568104a36299386a026974a595a78a82431021730 (packedPaletteRows 0 0x0),
    share 0x657914792638a5846a31845a2439786430a2431a879380521021750 (packedPaletteRows 0 0x0),
    share 0x16729387a164a7985934a7674a83236a59406459321380521015270 (packedPaletteRows 0 0x0),
    share 0xa5739490274a1483615078947a53082965a4846921a582631016230 (packedPaletteRows 0 0x0),
    share 0x869587a7390281560752a197249509a436781356784564321014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_4864 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 4864]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 4864] treecertify2592_4864 (by decide +kernel)

private def treecertify2592_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x34a25668a98527033497284952987a9834517a75346540116016320 (packedPaletteRows 0 0x0),
    share 0x594a283476a7526872631089aa43688649a35775364730121014520 (packedPaletteRows 0 0x0),
    share 0x7868a3545a210634204957a314365976293458574869621910172a0 (packedPaletteRows 0 0x0),
    share 0x98436a21385279a72528617092695a4379568a75643760141081420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5122 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5122]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5122] treecertify2592_5122 (by decide +kernel)

private def treecertify2592_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x492785a52708a436719806a4915456a71089a798652561332012340 (packedPaletteRows 0 0x0),
    share 0x5a384786a90382159762807937635449365a2936a7567411202a180 (packedPaletteRows 0 0x0),
    share 0x84837624a915267649a5107486439a8a57961927583560321013240 (packedPaletteRows 0 0x0),
    share 0x73065496a0482558a853714696a59717a940741983a481223031250 (packedPaletteRows 0 0x0),
    share 0xa489345a29371682a536847096735456983a75963a2960112025140 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5124 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5124]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5124] treecertify2592_5124 (by decide +kernel)

private def treecertify2592_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x79765a34610546185a88035972474941809a768437a681223023150 (packedPaletteRows 0 0x0),
    share 0x96485924a7a743095633428575a898a736413a28619830112012650 (packedPaletteRows 0 0x0),
    share 0x4959683576243948761920a75546731a456826571848a0132021390 (packedPaletteRows 0 0x0),
    share 0x793048366524a1a6756831409a9805268947849527a482113053210 (packedPaletteRows 0 0x0),
    share 0xa37287916587135399128560a56476935a842346897a60142042310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5128 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5128]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5128] treecertify2592_5128 (by decide +kernel)

private def treecertify2592_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa30852659a89673473909471a4816a9167305878a56561242012340 (packedPaletteRows 0 0x0),
    share 0x4467928937891aa68a8365475346516043971375a49960212052180 (packedPaletteRows 0 0x0),
    share 0x6790355165984284a7429065268a07964358a483175483121071320 (packedPaletteRows 0 0x0),
    share 0xaa12163887695a674903415547837946503a3586947430212572610 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5136 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5136]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5136] treecertify2592_5136 (by decide +kernel)

private def treecertify2592_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x74809a54823657495a52176089456803927a64a6319682131012350 (packedPaletteRows 0 0x0),
    share 0x59842a684313780271795a629465a853769447a6598560321014320 (packedPaletteRows 0 0x0),
    share 0x513285487a3679a741903569a4688974625aa742918560231014230 (packedPaletteRows 0 0x0),
    share 0x7535a469a658078704a951698764036249a88491732482131012350 (packedPaletteRows 0 0x0),
    share 0x7721a38526a85471543870959a47954a2386841639a480621061270 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5152 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5152]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5152] treecertify2592_5152 (by decide +kernel)

private def treecertify2592_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x948a72724a0135619073549683a96795706a216859a561234014230 (packedPaletteRows 0 0x0),
    share 0xaa896737960834945320a587534607915a342385a97586112027160 (packedPaletteRows 0 0x0),
    share 0x6a95127574097585093641a1a94604678a926427a58482313032710 (packedPaletteRows 0 0x0),
    share 0x5982376a9475746a827390547356695183a454a89262a0112048170 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5184 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5184]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5184] treecertify2592_5184 (by decide +kernel)

private def treecertify2592_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x470721396a98324a65834a607386978624a53953841962151051270 (packedPaletteRows 0 0x0),
    share 0x696874757a520328926149334851493a687559a7348830112026710 (packedPaletteRows 0 0x0),
    share 0x97a3547629644a95472038664a859687513a26351a93a0112027140 (packedPaletteRows 0 0x0),
    share 0xa337762598634286352940786a577894516aa67514854011202a130 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5248 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5248]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5248] treecertify2592_5248 (by decide +kernel)

private def treecertify2592_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0x7568942720567884a758401396934a0a9254366159a483121031270 (packedPaletteRows 0 0x0),
    share 0x7763645a156847a89357294894a35a68903193125a8380212012670 (packedPaletteRows 0 0x0),
    share 0x756363473a79a6475a48219958a44169a5301492563380212012670 (packedPaletteRows 0 0x0),
    share 0x7768a605897483a306519245419a9140867a649a538481223031720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_5376 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 5376]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 5376] treecertify2592_5376 (by decide +kernel)

private def treecertify2592_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6146 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 6146]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 6146] treecertify2592_6146 (by decide +kernel)

private def treecertify2592_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6160 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 6160]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 6160] treecertify2592_6160 (by decide +kernel)

private def treecertify2592_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6208 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 6208]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 6208] treecertify2592_6208 (by decide +kernel)

private def treecertify2592_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6272 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 6272]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 6272] treecertify2592_6272 (by decide +kernel)

private def treecertify2592_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_6400 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 6400]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 6400] treecertify2592_6400 (by decide +kernel)

private def treecertify2592_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592_7168 : Classical.choose (branch_form_goal 0 4 [2060, 2592, 7168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2592, 7168] treecertify2592_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592 : Classical.choose (branch_form_goal 0 5 [2060, 2592]) := by
  apply from_cover_form_goal 0 4 [2060, 2592] [3136, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6160, 6208, 6272, 6400, 7168] [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [2060, 2592] [3136, 3200, 3328, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4228, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6160, 6208, 6272, 6400, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 3136])).mp certify2592_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 3200])).mp certify2592_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 3328])).mp certify2592_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4114])).mp certify2592_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4116])).mp certify2592_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4132])).mp certify2592_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4144])).mp certify2592_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4162])).mp certify2592_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4164])).mp certify2592_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4168])).mp certify2592_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4176])).mp certify2592_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4228])).mp certify2592_4228 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4240])).mp certify2592_4240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4288])).mp certify2592_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4354])).mp certify2592_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4356])).mp certify2592_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4360])).mp certify2592_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4368])).mp certify2592_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4384])).mp certify2592_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4416])).mp certify2592_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4610])).mp certify2592_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4612])).mp certify2592_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4616])).mp certify2592_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4624])).mp certify2592_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4672])).mp certify2592_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4736])).mp certify2592_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 4864])).mp certify2592_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5122])).mp certify2592_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5124])).mp certify2592_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5128])).mp certify2592_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5136])).mp certify2592_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5152])).mp certify2592_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5184])).mp certify2592_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5248])).mp certify2592_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 5376])).mp certify2592_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 6146])).mp certify2592_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 6160])).mp certify2592_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 6208])).mp certify2592_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 6272])).mp certify2592_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 6400])).mp certify2592_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2592, 7168])).mp certify2592_7168 ht

private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [2060] [2592])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2592])).mp certify2592 ht

end RangeProof1

namespace RangeProof2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2368_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x984517684132952468356279a73280968745a54675132010a1430,
    color 0x5687433975139a96a2175423456981468572987aa708102024130,
    color 0x520a4276a33169465994857a4573a786450687428a13102912630,
    color 0x36827397254a1653a476a5a9487056a3872715385614201012340,
    color 0x09245a6738794a51363195878a62574502a9667a5612431012430,
    color 0x728364431a728953610389a2697a3a59687a87965614102024130,
    color 0x064389a42576398a7472064548583a670192975a56113a2012340,
    color 0x0472a5976386a35184975683a97a52684706985a5612431012430,
    reject 3,
    reject 3,
    color 0x43281575a4676a34076498569a79782651aa87356512103032140,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    color 0x08278a52776933745692540a4569830658769a185611342012340,
    color 0x62379841a597375368a2458165448507a969a2670710312462310,
    color 0x0a71865934528374969708936572870495687a655612431021430,
    color 0x987645673a364745082a733279820a381696a8944811204912670,
    color 0x7289732543a958a205a921a78696a947538415875614301014320,
    reject 3,
    reject 3,
    color 0x645a73a45a8328421308261776a85256487a96459813201016430,
    color 0x42726a59384713754109826a9653aa9856468a975613102042130,
    color 0xa27318125578393678092615456453679a8389476714602042310,
    color 0x39743249a67487560856138529a5802794a4a859a512106612430,
    color 0x718954358a995632a637813a465087426a961a755624201014230,
    reject 3,
    reject 3,
    color 0x438256532a89797476382597861051746891695a5621403013420,
    reject 3],
    branch [
    color 0x8259874598a13261a95a3764374580692a7584657a13201019230,
    color 0x392a2847831745795517429a8a5966a3981657a85604102012340,
    color 0x658a1574863971a6056293a82a976048527973844712103325160,
    color 0x8472983976961245a52348a896503578469514766512301013720,
    color 0x6873a4576395448203765289239869417826a564a411205097130,
    color 0x368435174627a91a209a73687a389196574a79855605412024130,
    color 0x86321874a9452574078156935464769582a937a4a519203036210,
    color 0x54028a347138a6796a975879416906387a486452a711302264310,
    color 0x02784a3649a3561347395a0239678850276a19685615214024130,
    color 0x03461a5797a84928856907a67438250a9632956a5614321031240,
    color 0x428347736a2a58065a9847584a67915a863961526511302023140,
    color 0x36783475823519a70596437882956a716985249a5611204024130,
    color 0x624a33471756aa86053986249457887542a895175711203023160,
    color 0x09a62475987323457546a19887621578a906a9535612143031240,
    color 0x5317aa469816294364857a652490a563479795a14722301015320,
    color 0x3853747a621a8206249375768a4a53619789786a6514102023140,
    color 0x0927a87354182619136904a7a5647269058783955634251013240,
    color 0x69823746aa4825690587436a5672a45897137a194711203013260,
    color 0xa17396587458284584697a9a6410752a961298655632103013240,
    color 0x69746843a4a7530519a684a8259365892a7579122712301016340,
    color 0x587369451a3a9506981a54475a634a86972164876722301021350,
    color 0x7845964268a9725013a2766a579026853a937654a513214034810,
    color 0x5463497158a8630675984aa815773a869419a4626721302012350,
    color 0x7a6259467374a5140689751a24685453a86923848513201012370,
    color 0xa4831719697841570963452a6a79596a187315685624203023140,
    color 0x6735294a328a65870539674a689845a2791a74584712103013260,
    color 0x531a594878491a266875347963a054867196742a4723102025130,
    color 0x53248842a6965106a2958776954a9461783987344713102032150,
    color 0x8525196789a3760598a324932744a39865767351a312401041620,
    color 0x54534891a8576906528794917a6a93764818463a6723102012350,
    color 0x9364245391672a57819a538a65975a8609421a865602431014230,
    color 0x2486972731a35a05a6284995748a9315687617935614a02032140],
    reject 3,
    shareMany (0x8265a376493318797a145896a434768905498267456791201015230, (packedPaletteRows 10 0x2304055002a4015082a600b280590454422a2087048)) [(0x86a979a37545318491363762a482873902846759456a41201012530, (packedPaletteRows 5 0xdc006a044ca016480f120)), (0xa3696917314487a85a3792a853427835056a8927456581201021630, (packedPaletteRows 7 0x3e20265013220990434480a0909044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52a8a933465187997321376482a6495314675845869780102024130, (packedPaletteRows 7 0x2e080a8055300890454422a20430c0)) [(0x4a751689a5632a17532a9837456647981457682947a860102024130, (packedPaletteRows 6 0x2a811328059040c480e1807048)), (0x89a3a872379158a49651432957874a391458675264a650102042130, (packedPaletteRows 5 0x1340239201c882a24030c0))] [reject 32, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74365972a85364997a3081923a4a53810864758a426941102218730, (packedPaletteRows 7 0x3e2012810d280090834822a210b102)) [(0x3675a362a98843545a9491027a3784510784659a728051102217630, (packedPaletteRows 7 0x37000f100d4806a0124442a2113042)), (0x695823559833a468697a3109274476a1076485748260a1102215830, (packedPaletteRows 7 0x4d10268113402a90824422a1207048))] [exclude, exclude, exclude, exclude, reject 8, exclude, exclude, exclude, exclude, exclude, color 0x3679488531178a63712a5934a857457648059a684921402025630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a47829246671a958a769085a953882a950632169a561341013240, (packedPaletteRows 8 0x3a403cc012410f10878823c409a0905042)) [(0x02847a39546617339a8a69028a58298359a067376a5561241012340, (packedPaletteRows 6 0x27100540449043c4222108d048)), (0x02a47839745619a938a596087a572886a930523765a561241012340, (packedPaletteRows 6 0xa9009208788234301a0907042))] [exclude, reject 48, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0743a87263829797612681509a359a468a695047564491231015230, (packedPaletteRows 5 0xf40839045448162105084)) [(0x0866253a83997273a18371896a4574a392a74850465451241016230, (packedPaletteRows 5 0x158808a042c821a4085120)), (0x83a7928269364a4381709153786a49535764829a564671201015230, (packedPaletteRows 4 0x4c103c822a210b084))] [exclude, reject 3, reject 32, exclude, color 0x47a3852534206a391461793895874809275644655001291617230, exclude, exclude, exclude, exclude, color 0xa0279594377456543910a6826a8194823a6974655712305623410, color 0x562a489a947347597a16038248735932740855648712316026910, color 0x07256837685379284583610a9a674845027691975612431041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42996a37a64328351780786935285a4748756aa7564561102024130, (packedPaletteRows 6 0xf040540299404c8826410d108)) [(0x793284769a329835186085437a2465a7865479a7956561102024130, (packedPaletteRows 4 0x9a104d02222111102)), (0xa48269374a629335178036578a293a4878596485a69561102024130, (packedPaletteRows 4 0x7c40560812804d108))] [reject 3, exclude, exclude, exclude, reject 68, exclude, exclude, exclude, exclude, color 0xa24387a98a635189086345929746396847a45a275671102024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6872138756924143976095348a2465a15749865a987983102025130, (packedPaletteRows 5 0x9820a9020c482a2095084)) [(0x75a2431619879535678048597214658147369a92a86a81302024350, (packedPaletteRows 3 0x36200a4409102)), (0x5972137a81924543586096347824657859461a6a875863102029130, (packedPaletteRows 4 0xac402608268055280))] [exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x96718139a82265374a87250146530547689a98767001432264310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4133749987aa6365821768543a95380548197a82a59562102024130, (packedPaletteRows 5 0x13880798034481e210f102)) [(0x413869a38a7839a5721769843954370467518a72465562102024130, (packedPaletteRows 5 0x158201a4044821a240d108)), (0x3287a34497593265a194685a385a6704678529918a7561201014230, (packedPaletteRows 4 0x3c4015401e4415104))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareMany (0x439726a289488a53107254a395748aa12975689a576651103032140, (packedPaletteRows 6 0x13040740279803c880a2105102)) [(0x43787966a482281540243596a95a84a291856756398651103023140, (packedPaletteRows 5 0xf30078903c422a208f102)), (0x42787466526a3897103842a955a987a139856793586651102032140, (packedPaletteRows 5 0x98202a012c822a208f102))] [exclude, exclude, exclude, reject 3, exclude, color 0x4385a7a5679891a4024897367942a61987a928656521103032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x027a698534356948173914286756857aa578607921a561342012340 (packedPaletteRows 2 0x270205480),
    share 0x40632751a628a9697488a901365465918524a775a34a81203341260 (packedPaletteRows 2 0x171001404),
    share 0x869321a587235974a98a17365953a80485276917948564201041230 (packedPaletteRows 5 0xf8206a8035201a810d402),
    share 0x6a582598670932a86473a01897164527894a5634765591213034210 (packedPaletteRows 5 0x9810aa8055202a8115402),
    share 0x387649a856327523a041a7398967382a487695495a6561201014230 (packedPaletteRows 2 0x2b1011402),
    reject 3,
    reject 3,
    share 0x48357a26387249a396807619a358a53664925a78654951201041230 (packedPaletteRows 1 0x9820),
    share 0x47263595837a41384710358726a896a3a87564a6289561102042130 (packedPaletteRows 1 0x13880),
    shareMany (0x9838a2576a4382637940526789a45674539a81a5974241102015360, (packedPaletteRows 1 0xd820)) [] [exclude, exclude, exclude],
    share 0x89391a6572185947396467835a6437047516897524a562102042130 (packedPaletteRows 0 0x0),
    shareMany (0x3a7623293a469575402589713a86739725486a59a76851401012430, (packedPaletteRows 0 0x0)) [] [exclude, exclude],
    share 0x47931a1837856583703945a62a56978a546917746a8562102024130 (packedPaletteRows 1 0x9880),
    reject 3,
    reject 3,
    share 0x153647782998654a7189a2376a38518a506491269a8560432012430 (packedPaletteRows 0 0x0),
    share 0x2684933417675a8a7053986429a468a41582977519a571203023160 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x123998536987a3246091a5637375848a672094761585642a1041230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_2562 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 2562]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 2562] treecertify2368_2562 (by decide +kernel)

private def treecertify2368_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    branch [
    color 0x792436a3858172315a27566487a053a467857a835612401014320,
    color 0x46597626578439345a84761984a2138677839215a901205012340,
    color 0x67484638299126890925345a734807456246a587a913102517830,
    color 0x982594345171625662846378907836549a5491874612301073520,
    color 0x74268592a7284a190128968693a394a6587436755615301013420,
    color 0x743926a25795682a08542726a7879835a65143a95613104014320,
    color 0x67a58241370458399278a56543960a87128a91760714032162340,
    color 0x7312438a576535a706284a297096548376579813a392401814520,
    color 0x465314976093a725820346a59688a964526478599513172021730,
    color 0x0683a659a2197a5120594815a7439806a9a524365613482024310,
    color 0x438763645272a109835691258a564798252849676517103023410,
    color 0x2362574914826987a19872879a504785936764355615301031420,
    color 0x5682336427a1997607983543675597836239586aa811402052140,
    color 0x374489a512638693097615875a265397889356745611204024310,
    color 0x746a7916a3517259782aa185908934a7685234695613402024310,
    color 0x64576a367092843a8916739a620391a5791583728712058123560,
    color 0x5348a26436275a590738969a8717095a831756348311204614520,
    color 0xa69728326543a38605398a437568a597629a58177611402042130,
    color 0x38679a1629173263091427546703a549858342a64714502a85310,
    color 0xa0372948a5a924268715796a88379546046185796812301513420,
    color 0x718a13189959a70257a1a57486453a78945769385623402024310,
    color 0x6583a769874a690145384795272863a5923951673514201021640,
    color 0x394563a7a61896103725a6718078945364a235986721402584910,
    color 0xa0892647553723677568944a85628319450594839812107431260,
    color 0xa207a4897814a7599562016285964578a15a98675634321013420,
    color 0x69268a972543885909a526456380167a44a263987813102a41350,
    color 0x76471145729a8956591aa69870a4965278523a465631203023410,
    color 0x73489819615127a51769617580453a76895786325623402024310,
    color 0x906347628a4497a9536235897743851a084a21975816102723460,
    color 0x72332616a8595a075926a97844596837a85469715613401041320,
    color 0x4a9a47532376a89606845161538287561a9582975612304014230,
    color 0x72157a898a634a826735a639103645789684925a5649102032410],
    reject 3,
    shareMany (0x8437291321568a79723aa7926a52840795a34856839561401041320, (packedPaletteRows 7 0x462023040d240790434301a090d044)) [(0x843765a9275213637a1289a56a297809683a5756839561401014320, (packedPaletteRows 8 0x8c40460812a0094804a0425010a480d108)), (0x84236a5937a7125279135826aa682903678a5958743561401014320, (packedPaletteRows 8 0x9c4046081290094084a024ca01a240f048))] [reject 8, exclude, exclude, reject 3, exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314768327a44756a83979a31685a936829a49521487560201012430, (packedPaletteRows 8 0xac104e0086840d300790434421a2053042)) [(0x41aa2357396841237689764a152476578a346983475960201015320, (packedPaletteRows 8 0x1a0154c02a4415208a9011448221811048)), (0xa471937845328a9356921a75862457984a6779a5814560201014320, (packedPaletteRows 6 0x231007820191034821a21050c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5437a5937826a4597a3028634893710564872618479981102612530, (packedPaletteRows 7 0x2700170049408a88854420a204d048)) [(0x0463a908356235a78a45237096a97408547695726817a1412126830, (packedPaletteRows 7 0x4620270049402390454442a2053042)), (0xa9705a77359234a586334968281a49086457496521a641102217530, (packedPaletteRows 2 0x2221050c0))] [exclude, exclude, reject 8, reject 8, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342875998356a14567382a7a9648072a6385271a859561401012340, (packedPaletteRows 6 0x27100780278844c3026108d042)) [(0x2479863653871543a795728a8249026a7389389126a561401012340, (packedPaletteRows 4 0x994054821e090f042)), (0x2479723a537861439865a2768a490a6583793812956561401012340, (packedPaletteRows 5 0x1588099403c421e20550c0))] [exclude, reject 48, exclude, exclude, exclude, exclude, color 0x02a6979315453774a8602a7815679a0658532a975631412042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2374a566985a9285217012789762959480376589a36561341013420, (packedPaletteRows 8 0x3a0424a012440f208889054442a2115104)) [(0x39547a56978834a8314013a968692524695a7842765561201012430, (packedPaletteRows 7 0x1e202b0413420a9103c441e2105084)), (0x084639292a8274295147106a8a7986465a307973465561351013420, (packedPaletteRows 7 0x470022808d220a9043c440e210f090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x317848628a36a57951392078a69257397485a547931560421014320, (packedPaletteRows 6 0x2b0051208890124422a2053090)) [(0x842273a9376a8517852015a26a69875764a96593417563401014320, (packedPaletteRows 6 0x2310118024a0414a0064405208)), (0x325148669376a8a7139970a3589537a975867842591560421014230, (packedPaletteRows 6 0x2b04054802a1044822a2409108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x40536a45739978218a7728a46465a780163998621a5861032125340, (packedPaletteRows 7 0x262013041380259401c80a6204b084)) [(0x708a672369554895678429a6146583901a4524a31985a1032142360, (packedPaletteRows 6 0x1f10138207c0154c02a4411204)), (0x67540822195a8684637926a5146530a98457a839174571032142360, (packedPaletteRows 4 0xac013d202a2047084))] [exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87239a847655232319792a5a876903a4976865413a7561401014320, (packedPaletteRows 5 0x118808c1046009a4053102)) [(0x84237a2a396875271a96528659820783496a95314a7561401014320, (packedPaletteRows 5 0x118808c0125020e440d108)), (0x873292647955a83261aa529689720473a956a513467561401014320, (packedPaletteRows 4 0x8c1046009e8413102))] [reject 3, exclude, reject 3, exclude, reject 68, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareMany (0x43a725426a758716a0289355981aa8265947984376a651103032410, (packedPaletteRows 6 0x27004742079044c808a2105102)) [(0x4275348854869a1250a172673169a93765488367945651902023410, (packedPaletteRows 5 0x5402590454810e2215104)), (0x48293a675847281497983a6a751606249875563a792651103023410, (packedPaletteRows 6 0x1300514088a011cc026410b102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x346759542a2a7365832018947874a6a963784573456981201061320 (packedPaletteRows 0 0x0),
    share 0x041786a8696a279538425910789a147039a83725a86561432021340 (packedPaletteRows 3 0x5620270409480),
    share 0x52179363a237688a57108251646546857a399635847a71402042310 (packedPaletteRows 3 0x4608270045402),
    share 0x62479583544879736a13654573460692735895a6817381201012940 (packedPaletteRows 4 0x9c0115200a8105402),
    share 0x813653426a253798a0a281528679a45893679571486567401014320 (packedPaletteRows 2 0x270043420),
    reject 3,
    reject 3,
    share 0x9a270161895987a367882a3644569a3754a09174635041028351720 (packedPaletteRows 1 0xd880),
    share 0x09478384196483953a41607583a56779506aa8561295622a1021430 (packedPaletteRows 0 0x0),
    share 0x468372a7499536639487a42855640365817925879a6591102012340 (packedPaletteRows 1 0x15880),
    share 0x82378923a546276798a5692a76280376954a95413a7561401041320 (packedPaletteRows 2 0x231011802),
    share 0x64a27859237358745084763367a99503416a85a69424a1102912570 (packedPaletteRows 2 0x1b1011802),
    share 0x832796624a73378150a2586a2589468395a79573461561401014320 (packedPaletteRows 2 0x231011802),
    reject 3,
    reject 3,
    share 0x2583974765713a93721a368256a98508a4196746a89561402024130 (packedPaletteRows 0 0x0),
    share 0xa892516325462a7a9593876347650367914a7613892891402043150 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x87944587325994a3263a1752768a0415a879a759148561203031420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_2576 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 2576]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 2576] treecertify2368_2576 (by decide +kernel)

private def treecertify2368_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    branch [
    color 0x0478a12535679865983607a63946720a9547295a5613421041230,
    color 0x5891252aa3746946438927754a971958a34a87154701203035120,
    color 0x65728a4639526485239a479786aa97560a4315760711203438120,
    color 0x03862aa3271997a479604861a769024a897a43655611583043210,
    color 0x436765282799a2025a834684296a9416857583a95617103043120,
    color 0x46137aa6287915208469377398545916a87a24955605312024130,
    color 0x6295373842978908a4167265487364a59479a835a415102026310,
    color 0x5201354779a6a964289785a64794a56109481725a731302625130,
    reject 5,
    reject 5,
    color 0x79486754238505362489259465781694a6a13957a412103037120,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x528133a67257920247981a9857a438a796575643a916401043620,
    color 0x509542873194811679248a845769354703467825a761302265310,
    color 0x602587438965714537981a4a5a954278084237a69711203a34210,
    color 0x1892aa90531765a968416a5193487569049763a55623482042310,
    color 0xa2874488931608562a797a59296735a84694a5315613201014320,
    color 0x73498845657a061a58349a637a642598724571a96512301071230,
    color 0x1497287a19670428693a6a754a861594727148655633502042130,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x94a3136649a2850562817957a288159736aa76547612304041320,
    color 0x24835183769a57619a2861945987a306575926845604312024310],
    shareMany (0x027474694638a1231a89a0756a85296389a054a5986561231014320, (packedPaletteRows 7 0x4e201e600920878903c421e20910c0)) [(0x02446a9a8938172365536079a7584a9852607497a86561231014230, (packedPaletteRows 5 0x15880494034422a1093024)), (0x02446a9a9838172357836079a7654a9782406579a85561231014230, (packedPaletteRows 4 0xac405421220913024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3742938176981536a75274a6845367861493a694523580102024170, (packedPaletteRows 8 0xac015480a62413108a8814430220911042)) [(0x51672a6a47263a8984723964a495375413978349715380102052160, (packedPaletteRows 5 0x158801a4044808a204d048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78963192a53a219a4083a2649945670874655164a87461203783120, (packedPaletteRows 7 0x3e2017005140809081c40aa090b042)) [(0x43a92517185693a688740a62952648086475a814753091203734120, (packedPaletteRows 5 0x1330099404c8226404d042)), (0x528935161357a29788640a73949765087465a7149820a1302624130, (packedPaletteRows 4 0x5c0154808e2111090))] [exclude, exclude, exclude, exclude, reject 8, exclude, exclude, color 0x457713316a8269a483054968457087456a9456170621203983120, exclude, exclude, exclude, color 0x7294359a51a867a84603923849508647554198278501312724130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46552a3932aa19846a7685238756038467598691753781201013420, (packedPaletteRows 6 0x131009802288454122a0895042)) [(0x87aa2539384619a46526a7436572038467594691853541201013820, (packedPaletteRows 6 0x1f80138807a0154822a4095202)), (0x38747296a9821754683a526a56490638745996a5384591201013720, (packedPaletteRows 6 0xf1011408494054421e2045048))] [exclude, exclude, exclude, reject 12, reject 48, exclude, color 0x5693a79a2141654635487a78a193867508675329a821204043210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0293837984a6974a66a182507a769275406893385a9561241013420, (packedPaletteRows 5 0x548039401c82222411108)) [(0x028386a9574a524176391280aa37587490368595837561241013420, (packedPaletteRows 3 0x15021a420d090)), (0x24383266a7285996a095478a27a952a179568359a86561104043120, (packedPaletteRows 4 0x4a101cc0224107108))] [reject 12, exclude, reject 32, exclude, color 0x6390148a625844a54095a854367a857196332a869821102732140, exclude, color 0x0279183569457786649a2803a37595016978a6755641132042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58763a594174932560623958a76a85387a9443921a7a81102027150, (packedPaletteRows 9 0x138808a40450822804d28049011c480e2109102)) [(0x59643858316a24a57072345896379548693a2479136781102026150, (packedPaletteRows 3 0x4f00124115120)), (0x689021537293a5a485402786345367a83679736498a981102742150, (packedPaletteRows 4 0x5c0845022a2405102))] [color 0x0438764a759a661382905a2519886a95795a38265613214024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x71546a932498584363817aa8714a3587454762a93826102072510, exclude, color 0x7861935a72834705238749697a335948a24a8396a841102026170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x62574139365784a870742a1939a88a4573965436928381102026510, (packedPaletteRows 6 0x27100542099403c80922411084)) [(0x53a285a6791793419092418674569674a835748632aa61802025310, (packedPaletteRows 4 0x3e002e2017004f102)), (0x785a236342578669506139a48a48569483a79347a52481102072510, (packedPaletteRows 3 0x4e00a28045300))] [exclude, reject 52, exclude, color 0x72635863944218360586379a794a7589494157324815102027160, reject 56, exclude, exclude, color 0x6374828157a52597780369414652967a5256813aa901403138240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8791345532863748671489a9a62405974836a4379156a2201015320, (packedPaletteRows 6 0x1710118027a103d022a4055102)) [(0x526371a638432aa937489529a54705789643847659a481102025610, (packedPaletteRows 4 0x2a011c820e404f120)), (0x71a0327896a835459591436679a450864937943681aa32201417820, (packedPaletteRows 6 0x1f100f8021a102c810e210b104))] [color 0x625981243596737a78a329a4753637a8073a89164815102062150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x923434246779358756780931a5a916067845a518642061102582430, (packedPaletteRows 5 0x13802a9011c480e2115102)) [(0x523a3966a44159685874023a9963470876457a52186041102782130, (packedPaletteRows 4 0x8c0854c0264107120)), (0x5837042a6931456a5942a38674756856874027981a5a61192072130, (packedPaletteRows 3 0x4700228407240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0439857a86395761396a4072716a7a305692a724985561214024310, (packedPaletteRows 6 0x22601320888904442222095102)) [(0x04989a425627596127896353617873258a90a527864561314034210, (packedPaletteRows 4 0xac015480a62113102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4287365a93a49580649782a57648a18965738932165651102023140, (packedPaletteRows 5 0x5420a9023c808e2115104)) [(0x43787536a489946029643a7527a4a1597628286a175651103023140, (packedPaletteRows 4 0x3a0144c0224105202)), (0x43787a3659279850295634aa428651697a28286a197651103023140, (packedPaletteRows 3 0x1d009e240f108))] [reject 36, exclude, exclude, reject 64, exclude, exclude, exclude, exclude, color 0x25743a9a8628478197569871a094857a2742958a6531103023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24a86a9825312663907594a8278625a935178657493561104034120, (packedPaletteRows 3 0x4e2012900f208)) [(0x427943389583617650358642a687a9a14965875a279561102024130, (packedPaletteRows 2 0xa8415204)), (0x43596528148927628028a75637462aa78961547a359561103034120, (packedPaletteRows 3 0x1d1026500f208))] [exclude, exclude, exclude, color 0x71586936124345063915786a74387a329644936a4852201071250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a7536431a28968240564973a9487a5794387493812381102025160, (packedPaletteRows 6 0x2b80154025940149016410b202)) [(0x5362477415928a6950753864a8a496768349a389612481102027150, (packedPaletteRows 5 0x158023a401d080e8115202)), (0x8a67543a78412969a07259438543763a5876258637a931102025140, (packedPaletteRows 2 0x2a8815408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9277a6368a41596928504312a49a058947365a62739a41102358710, (packedPaletteRows 5 0x78808c0815201e5001204)) [(0x45928381a69143a350671a25845636875a94732a689651702042310, (packedPaletteRows 4 0x8c402600968053240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x536116a42997464a779a1858534204897a636387a54782201051620, (packedPaletteRows 5 0x158803a401d100e8403202)) [(0x5062346317476839778542a85391a49853607428a93981102a25610, (packedPaletteRows 1 0xb802))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x584a2738156a1450693a724276399345a7687369451471201063520, (packedPaletteRows 5 0x114408a044500aa4115202)) [(0x43219aa75987266091842a5785696a4583979a47316562301014320, (packedPaletteRows 3 0x26200e900d204)), (0x6571a42438815a90523964896a234876593aa346871387201016720, (packedPaletteRows 4 0xac012d02168053208))] [exclude, exclude, exclude, exclude, color 0x725846a39a270417285989a56948a7356436578a5613201014320, color 0x2459283786920a19625787a52967853a467a31485613401041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x56841573468a453562a09317493a720938a67562a38a91201721640 (packedPaletteRows 1 0xf880),
    share 0xa239a634858512793081347a66485372a659176a895564201014230 (packedPaletteRows 1 0x5402),
    share 0x4862786a2435a97a407931546456916a7258583961aa51203038240 (packedPaletteRows 1 0x11480),
    share 0x4a786292483965217985a2662a47034968577859314561301014320 (packedPaletteRows 6 0x2b8015500aa2055082a8095402),
    share 0x635a13247a43895072198a476928986457a313a4796485201061520 (packedPaletteRows 2 0xe8407408),
    share 0x40772553587935626189a349a48269a384708943165a81201641720 (packedPaletteRows 0 0x0),
    share 0x427a75163852952026a9874a4276897634a56834591561301041320 (packedPaletteRows 0 0x0),
    share 0x239728586aa8326430472196a3a794456a379874653861501041520 (packedPaletteRows 0 0x0),
    share 0x6903a8873428a1a4974026a35463575764895a26198981102726130 (packedPaletteRows 1 0xb802),
    share 0x7823595427473986a069a2814645a45836976934785951102062310 (packedPaletteRows 0 0x0),
    share 0xa67315598a17328a250914643689059746386792483932102465710 (packedPaletteRows 1 0x15802),
    branch [
    color 0x69827349673429a541386767a48482a7960a8619572130101a230,
    color 0x65257654a49876219854a73427348965094863178731201013620,
    color 0x65639573429aa52146878942a97a5364074a68194721301015320],
    share 0xa3618439675a82a270398145187907964835749236a954102a27610 (packedPaletteRows 0 0x0),
    share 0x492a87766784863065a13923a952724953a89a31457531501021460 (packedPaletteRows 0 0x0),
    share 0x9702583728643a98649a235463757945a1606528497a41102567130 (packedPaletteRows 1 0x13880),
    share 0x3627515417a2689a405986342879a34859617a4a897671302025130 (packedPaletteRows 0 0x0),
    share 0x2a345779459168a768132a9862956380a457139a876560421013420 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x8652a84902a32684031a7853a796786025a99275416561374014230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_2592 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 2592]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 2592] treecertify2368_2592 (by decide +kernel)

private def treecertify2368_4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 24,
    reject 24,
    reject 3,
    reject 24,
    reject 3,
    reject 3,
    reject 3,
    share 0x9273017385183677492a04a86936893aa69087a6894564121041230 (packedPaletteRows 1 0x5480),
    share 0x9826378453aa61858139a954627465754293a03a759672101014380 (packedPaletteRows 1 0x9880),
    share 0x709586731596238683340a6594a6915381a04787459902142127860 (packedPaletteRows 3 0x3e2002a015408),
    share 0x042859489a3173a71648572a996a25739a485065789652131014320 (packedPaletteRows 3 0x56082a9009408),
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x590478638758134a13a0946284682a647a295363a97932101216780 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x2906a783281396a71505874a93a6979478a02678946564121014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4114 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4114]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4114] treecertify2368_4114 (by decide +kernel)

private def treecertify2368_4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 56,
    branch [
    reject 3,
    reject 3,
    reject 64,
    reject 64,
    reject 64,
    reject 64,
    reject 64,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x1874492976218365a738546165378a968724a8595623001014230,
    reject 64,
    color 0x28351a69a7714686934852835a41a9365537869a6541002023140,
    reject 1],
    reject 3,
    reject 3,
    reject 3,
    share 0x92747924268316a58a7138a6152a594243a78663574851001034720 (packedPaletteRows 3 0x4e2027040d480),
    share 0x463a87436187239279631a7954846589576aa952186981002021340 (packedPaletteRows 3 0x262013040b402),
    share 0x391827a5782843963552793a44a5376481577459168a91002042130 (packedPaletteRows 1 0x13408),
    share 0x2935a4848a6621782347a29158296754938a69175a8563001014320 (packedPaletteRows 2 0x1f0413420),
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x24a58a6739243913871576325849873a147a595897a561002042130 (packedPaletteRows 0 0x0),
    share 0x769545154876123a637239148a487934a985239a856381002027510 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x72342286a831517a5635697a8983579784626518724564001014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4116 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4116]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4116] treecertify2368_4116 (by decide +kernel)

private def treecertify2368_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    shareMany (0x89571a92376483563a5420918a6849058467591267a073102412530, (packedPaletteRows 5 0x118808c0135021a500f208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x54973a4785663a236578410239aa8395086475278460a1201218730 (packedPaletteRows 2 0x278009408),
    share 0x08a659072659271839a41732a0641a087465a954638672143135920 (packedPaletteRows 3 0x4540229011440),
    share 0xa32358765781923856a641a537a93605648787649a2400241127830 (packedPaletteRows 2 0x271013440),
    share 0xa98653483a24946377518263a37592576480472a869621201015430 (packedPaletteRows 1 0x13c00),
    share 0x6080743a285697385546a18094a5879405a33512947931221761280 (packedPaletteRows 2 0x1b0055408),
    share 0xa23595913349747869782360a7a4580784656851724400112625130 (packedPaletteRows 3 0x56201b0051410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x52783196574461a79a6a94058238a24705718686a37061203325140 (packedPaletteRows 0 0x0),
    share 0x9aa458963523107573a31284974839057486812745a470162612530 (packedPaletteRows 0 0x0),
    share 0x5a0181968734a847a640375894865275246a359a412972103235180 (packedPaletteRows 0 0x0),
    share 0xa97436859034737293628019a46a580784659786a24845112125730 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4132 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4132]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4132] treecertify2368_4132 (by decide +kernel)

private def treecertify2368_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 48,
    reject 48,
    reject 3,
    reject 48,
    reject 36,
    shareMany (0x02176a898735316469574502849a178450768352649653192042310, (packedPaletteRows 4 0xac405600aa410f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 48,
    share 0x807a51031677265385963974a493a8658390415a698901242421570 (packedPaletteRows 1 0x11880),
    share 0x952484647380156893506795478a29709a6836a1782652131012340 (packedPaletteRows 4 0xac404e0096810b402),
    share 0x389a439725151788a4676829445662574390a4731959521010a2380 (packedPaletteRows 2 0xf1011500),
    share 0x934809a73a51862940867455673a853620a92a71563654121013240 (packedPaletteRows 3 0x3e20270055480),
    share 0x80367487962a55a49480a3941753569340873972645901212527610 (packedPaletteRows 2 0x230041500),
    share 0x938a9842375192a68769a5227856045673986517384564101014320 (packedPaletteRows 2 0xf8013802),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x0756637389a8415568a9802734a9827539264a14596932101217580 (packedPaletteRows 0 0x0),
    share 0x0a5482997673198a4562734456327305486a36481a9932101165820 (packedPaletteRows 0 0x0),
    share 0x2509137a987619875068a2471a89943680a768327a9564132042310 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4144 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4144]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4144] treecertify2368_4144 (by decide +kernel)

private def treecertify2368_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    share 0x0916a27793559a384162473068558a9461809a7a259654132042130 (packedPaletteRows 2 0x230411408),
    share 0x70598a543863493497651734a6243a61a95780a6819961202271840 (packedPaletteRows 1 0x15500),
    share 0x37486a9275a92382613512879a2648983746a0a3786564101014320 (packedPaletteRows 2 0x1e840f408),
    share 0x84739343a18597465012a69875971a7a586493986a5651202023410 (packedPaletteRows 3 0x5620129015404),
    share 0x8247a3896753931a730915a68753690a94582758294564121014230 (packedPaletteRows 0 0x0),
    share 0x0a2758963795684294538a10739a8678602a5941576561231041230 (packedPaletteRows 5 0x15c009c4055202a8413408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x6324479872553a9518381a972a468939a540768a765560121014320 (packedPaletteRows 0 0x0),
    share 0x851776393122643a4a6458739679a839426a804a891482501051270 (packedPaletteRows 0 0x0),
    share 0x79966a4453a7875234827165aa837456183940418933a1202026970 (packedPaletteRows 0 0x0),
    share 0x8152a273193838756035276a476834946157a86a789654102042130 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4162 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4162]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4162] treecertify2368_4162 (by decide +kernel)

private def treecertify2368_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    shareMany (0x75196928a637494927aa08172564563a815434a8629681032041370, (packedPaletteRows 5 0xbc007c402d200a840b402)) [(0x96821a7437a495a736404256981546185697869321a7a1302082340, (packedPaletteRows 4 0x5c102e008a500b210))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73493a8a5127698927389a354654736598a042815a6561201041230, (packedPaletteRows 4 0x7c403e00a64113202)) [(0x3842793792439aa51870a1852976585a83971865a79564021014320, (packedPaletteRows 4 0x3c101e009a8045208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 68,
    share 0x78382166293658945280524719a57a92a9376864573391401041620 (packedPaletteRows 3 0x56201f0411408),
    share 0x451823773258946a948a9024671456a0695886739a5051302612340 (packedPaletteRows 3 0x3e20270213420),
    share 0x3247894793a586a519306a53798567a678244872519561021014230 (packedPaletteRows 2 0x2b0405480),
    share 0xa68273489a5136546967852a329685592370342a971531401012460 (packedPaletteRows 0 0x0),
    share 0x4628975541363a59157a26398897a534876079864a1a31201027450 (packedPaletteRows 3 0x370013040d408),
    share 0x483762854197192a57091a358a4893a5897495724a6563021014230 (packedPaletteRows 1 0x11402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3670a5124734699518267098a2389a45a47865859a4581032267130 (packedPaletteRows 0 0x0),
    share 0x6471a288a93764973a48295313a9785407864815697560152012430 (packedPaletteRows 0 0x0),
    share 0x8627631745aa59247057386494985746918a5319482981302026170 (packedPaletteRows 0 0x0),
    share 0x26376943841773891057286349a5781a3469845629a481502052170 (packedPaletteRows 0 0x0),
    share 0x697148a457161739640a893523568a27a986918a527562034024130 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4164 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4164]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4164] treecertify2368_4164 (by decide +kernel)

private def treecertify2368_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 56,
    reject 56,
    share 0x85237463a84a874612a079526133a5609853745634a941201715820 (packedPaletteRows 2 0x2b1011820),
    share 0x3575703863a679429189014258a465892a3619a8637a80241215340 (packedPaletteRows 2 0x1b100b402),
    share 0x368a9274732958891432769a54650a9463787653a14541201016320 (packedPaletteRows 1 0x15404),
    share 0x4592937a58975462808a3476546586401a793718a927a1213023150 (packedPaletteRows 3 0x60413004d404),
    share 0x70a5826957984682352601a393a969804a573817564901241471820 (packedPaletteRows 3 0x57001f0407802),
    share 0x4828739a254775638061a2589456a395864757963a49a1201041320 (packedPaletteRows 4 0x3c4036041a8411402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    share 0x51692044827a05a5739927a8445673a569813a61875970132812340 (packedPaletteRows 0 0x0),
    share 0x25437a9941881a763a637425845659a867408762149681302059130 (packedPaletteRows 0 0x0),
    share 0x783a51298a656721892674a83456459761a0a634975851203039120 (packedPaletteRows 0 0x0),
    share 0x158a23a8971672965092745816a994807536683579a564231014320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4168 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4168]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4168] treecertify2368_4168 (by decide +kernel)

private def treecertify2368_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 68,
    share 0x960879a378645a241951243985a289850641a763475451023713620 (packedPaletteRows 2 0x1a8415408),
    share 0x039265a7846a72957127280962894568503a8413765564131014320 (packedPaletteRows 4 0xac4056082b0047480),
    share 0x47836299a5634787154597a464563687259056a1382a92101012340 (packedPaletteRows 1 0xf402),
    share 0x52093a294168a3634398625a538664508971786495a8a1012752430 (packedPaletteRows 4 0x4c403e00928085402),
    share 0x08356439a795781a9798a42427589548736034617a5562121014320 (packedPaletteRows 1 0x11402),
    share 0x943523782785a25678a46196978a0693a4858413567561201041320 (packedPaletteRows 5 0xf880ac104e00928409408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x953448568a22a38319773869574639a679482071a64562101014230 (packedPaletteRows 0 0x0),
    share 0x354676264852a991374392a978a58a957360a317865582101017620 (packedPaletteRows 0 0x0),
    share 0x457652084791a76188123796a89290573846839a1651a2041365420 (packedPaletteRows 0 0x0),
    share 0x1285237699a2698575719822a745948057367836a14564031014320 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4176 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4176] treecertify2368_4176 (by decide +kernel)

private def treecertify2368_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 64,
    share 0x804763a613753564259804a67456837a805413395a2901212278160 (packedPaletteRows 2 0x2b0415404),
    share 0x427a769837545941803a24986896a78169759618527653102023140 (packedPaletteRows 2 0xa8415410),
    share 0x85957136a8474736a0329645164967409358348196a9a2121058720 (packedPaletteRows 2 0x3020b402),
    share 0x26594738922a93178a864527a6290459a8678734569561301014320 (packedPaletteRows 1 0x15408),
    share 0x647a9628a354284a327891553978318576908196374791204013620 (packedPaletteRows 0 0x0),
    share 0x06583726a5a94389314a87649758789654208472965561321041230 (packedPaletteRows 2 0x2b040d408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x67431865912a74a8909153746837599427685a59a78562301041230 (packedPaletteRows 0 0x0),
    share 0x75491367a198932588256a426a74847056a96413957560321041320 (packedPaletteRows 0 0x0),
    share 0x596478932aa038a06423781367248054936a4a73169902151167520 (packedPaletteRows 0 0x0),
    share 0x128a289a86753190975631a3475996807a246a59478564231014230 (packedPaletteRows 0 0x0),
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4288 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4288]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4288] treecertify2368_4288 (by decide +kernel)

private def treecertify2368_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    share 0xa53819628532a479a2524906a789342887914576453480106736120 (packedPaletteRows 0 0x0),
    share 0x78385a4632519835a460a4579616436903748226973942101712850 (packedPaletteRows 2 0x1f0415810),
    share 0x3457a2897a983212573814679a986503694a857156a562401014320 (packedPaletteRows 1 0x7880),
    share 0x257a34982a36253650493761a4759864827a959a678568101014230 (packedPaletteRows 0 0x0),
    share 0x347a2948753972813059483a683a759a84625796571561201014230 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x6a87805372946aa6195273918493a880a9634573654390121517620 (packedPaletteRows 0 0x0),
    share 0x08462a37988132a94597634a1437567428a950a6958962101517230 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x9314867a567974328019524864a3929407135a75643a32108851720 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4610 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4610]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4610] treecertify2368_4610 (by decide +kernel)

private def treecertify2368_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    share 0x651947a394238774a324a058619654635917397a652571002216340 (packedPaletteRows 3 0x4620230411802),
    share 0x0833a67542639a9a2174759082689790356a897a416561421014320 (packedPaletteRows 2 0x1f1015820),
    share 0x839453a26838a1456570629439a28721457a2a71968651006472130 (packedPaletteRows 1 0xf810),
    share 0x0456897932a6987121768a593357489785608216574562431014230 (packedPaletteRows 3 0x56202b0415802),
    reject 3,
    reject 3,
    share 0x6573045431273979a21832a96059467a16758495a47401082826130 (packedPaletteRows 0 0x0),
    share 0x6a989524577369157a3284619a826547806a9314a87560321014320 (packedPaletteRows 0 0x0),
    share 0x693816253aa758a925a047628347568371597851a93471002293160 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x371a9576638238456849153a7a573468a72017a9256562401041230 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4612 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4612]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4612] treecertify2368_4612 (by decide +kernel)

private def treecertify2368_4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    share 0x48537a7a1394822639516947a64569018375a357268570102261340 (packedPaletteRows 1 0x9820),
    share 0x57a897426562139630483a792547738694a53649581931201015620 (packedPaletteRows 0 0x0),
    share 0x57842a1293457a59190658a74456a307896236879a1840231162350 (packedPaletteRows 2 0x27020d802),
    reject 3,
    reject 3,
    share 0x37008385a69072a49824a196357456524798606a948782113543210 (packedPaletteRows 0 0x0),
    share 0x06923657a23951751482819a645685376490638a9759a4102742310 (packedPaletteRows 0 0x0),
    share 0x0a5417672435898a9743968a54568912a7605973a12981203632140 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x96875a782139a1423470a1659654094a375875a6982983102526310 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4616 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4616]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4616] treecertify2368_4616 (by decide +kernel)

private def treecertify2368_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x057624986a89259872497652768a485a376074a9518563131014320 (packedPaletteRows 0 0x0),
    share 0x07375498327539856529461246894693a8706491a37561821014320 (packedPaletteRows 1 0x15820),
    reject 3,
    reject 3,
    share 0x74761348a63915835a9584376938a6a6579810248a9561202024130 (packedPaletteRows 0 0x0),
    share 0x3566145367821975a749138a93864895a76094a8756781202024510 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x226a9753837235198874a526287aa853467073a4519564101014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4624 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4624]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4624] treecertify2368_4624 (by decide +kernel)

private def treecertify2368_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x29493a6a2897657a81759635726376523a4037a6412854101012490 (packedPaletteRows 1 0x7802),
    share 0x645534788a319870a19245646a19796854a33852967932102062810 (packedPaletteRows 1 0x15810),
    share 0x3573983207959a8801564377869a2940785aa428719564121014230 (packedPaletteRows 1 0x15802),
    share 0x0568923a4773427a55873691446a78625489301935a932101816270 (packedPaletteRows 0 0x0),
    share 0x296874648a56377351529a4742984a7029683259647980113032610 (packedPaletteRows 0 0x0),
    share 0x57589287716364a092436a743a626a3745983a68591932101018520 (packedPaletteRows 0 0x0),
    share 0x347a3854536a765841062937a83490526847658291a062101912530 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4640 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4640]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4640] treecertify2368_4640 (by decide +kernel)

private def treecertify2368_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 5,
    share 0x257a482685397827035496a643790a4672588469571569131014230 (packedPaletteRows 2 0x2b1005802),
    share 0x747328a8925385137638457a9935a64a6958206a491562101014230 (packedPaletteRows 0 0x0),
    share 0x634786985773a5923a8425182956345069874713986560121014320 (packedPaletteRows 0 0x0),
    share 0x7972199854618574528039a346575013789663a2857801042362140 (packedPaletteRows 0 0x0),
    share 0x4579a26387739a106283a1461489a794836524367a9381502052710 (packedPaletteRows 0 0x0),
    share 0x27296578a92736a08946251987528654379a135a867564301014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_4672 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 4672]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 4672] treecertify2368_4672 (by decide +kernel)

private def treecertify2368_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_6146 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 6146]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 6146] treecertify2368_6146 (by decide +kernel)

private def treecertify2368_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_6160 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 6160]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 6160] treecertify2368_6160 (by decide +kernel)

private def treecertify2368_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_6176 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 6176]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 6176] treecertify2368_6176 (by decide +kernel)

private def treecertify2368_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368_6656 : Classical.choose (branch_form_goal 0 4 [2060, 2368, 6656]) :=
  from_hybrid_multiple_tree 0 4 [2060, 2368, 6656] treecertify2368_6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 0 5 [2060, 2368]) := by
  apply from_cover_form_goal 0 4 [2060, 2368] [2562, 2576, 2592, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6656] [0, 0, 0, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 4, 0, 2]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 4 [2060, 2368] [2562, 2576, 2592, 4114, 4116, 4132, 4144, 4162, 4164, 4168, 4176, 4288, 4610, 4612, 4616, 4624, 4640, 4672, 6146, 6160, 6176, 6656])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 2562])).mp certify2368_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 2576])).mp certify2368_2576 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 2592])).mp certify2368_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4114])).mp certify2368_4114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4116])).mp certify2368_4116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4132])).mp certify2368_4132 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4144])).mp certify2368_4144 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4162])).mp certify2368_4162 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4164])).mp certify2368_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4168])).mp certify2368_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4176])).mp certify2368_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4288])).mp certify2368_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4610])).mp certify2368_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4612])).mp certify2368_4612 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4616])).mp certify2368_4616 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4624])).mp certify2368_4624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4640])).mp certify2368_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 4672])).mp certify2368_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 6146])).mp certify2368_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 6160])).mp certify2368_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 6176])).mp certify2368_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 4 [2060, 2368, 6656])).mp certify2368_6656 ht

private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [2060] [2368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2368])).mp certify2368 ht

end RangeProof2

namespace RangeProof3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    color 0x59610603389714a458458a69a36757a91068a7290721234243150,
    color 0x620358519a7430a687890523a729896487a51a790712143435120,
    reject 23,
    reject 63,
    color 0x625309761a5045a4846a38978391a82a610597820772314146230,
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 63,
    color 0x0637873a599284412596083a384972a5140874657815126026130,
    color 0x0256731567845949a6140a2818267a82079a78569732134043510,
    reject 23,
    reject 23,
    reject 63,
    reject 63,
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x355682a7981061a129a8674937280536a94a76957602431413520,
    reject 1],
    branch [
    shareMany (0x542648951a07a597395a68976a536824970b27130603241134250, (packedPaletteRows 10 0x229009408ba015c809a240d10278480c142e0855024)) [(0x68910736052ba145a1693bb97a446b92a702ba793025143456210, (packedPaletteRows 11 0x3d200288114208a08450222809140218843c2412108b014)), (0x10432a978b9097a5689ba328b6775ab2460ba6836045623352410, (packedPaletteRows 8 0x2a0424a012404f1045828441126048f014))] [exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, reject 23, exclude, exclude, reject 23, reject 23, exclude, color 0x1328b1aa1867486b7515b917793628b0a574b60025634453210, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude],
    color 0x615350627a68471a9874a1959357a28396748a952701234043610,
    color 0x6054208383a9a514532795065987676428a769a2a712413163450,
    reject 23,
    color 0x970208255a7506361a369147693784893275048a8714321142560,
    color 0x57631025a8196a41920945789a7815839a663a748702314465320,
    reject 23,
    reject 23,
    color 0x497760a845524185901356872893a3240a936a79a811326026450,
    reject 23,
    color 0x9a8503a46807262577934a1832789619278a04658a11324094630,
    color 0x0a5463276a348991587903542857a27806a591876713124042130,
    reject 23,
    reject 23,
    color 0x076375a531295849a73206a2896416097586894a8512413063420,
    color 0x56016309a589a7474a861945876896537203179a0723421215340,
    color 0x0892647a6472904316589247975a331687590a565712134038120,
    color 0x65035407634286a9793a85768a719798051189a50724123123460,
    reject 23,
    reject 23,
    color 0x64550718169a3a8a29350673a610679a418985471724312025430,
    color 0x475601a43678584935760a8a29509425a78a28542716213031460,
    color 0x59064679715a865a58029318a964a138096326840724312312450,
    color 0x09238278794a105697536a81638a594652780546a514321012930,
    color 0x983273aa4569457a805746195786a603728462988611234013250,
    reject 23,
    reject 23,
    color 0x75430958360a824a43795698a612618a750627a95612413013240,
    color 0x06545319768a786317950a65a838420a7561a475a723421021430,
    color 0x6a3a041648562980587416827597629503a5793a9514321027340,
    color 0x0635218775619a76940a8587539a19830675289a2741432063140,
    color 0x06a277a89103249485167a1796839285a60856a46051234345210,
    color 0x43049862a172658981730a7a563078a492519a585623541014230],
    branch [
    reject 1,
    color 0x0279a16923875854376a85011569a350a494a8695674132032410,
    color 0xa692538790419587a32a8576718655674804a5269814312012430,
    reject 23,
    color 0x60537328a4595498647956a1826a796427830a78a710321142350,
    color 0x516769a3174384265408a76994a18a928752837a3700213541260,
    reject 23,
    reject 23,
    color 0x625a417878569467330674985a18494a0258492a0710213351260,
    reject 23,
    color 0xa3642956072a2798658147938a973617928504567913124084630,
    color 0x635749732045a4182895346758679a92860461870710123263150,
    reject 23,
    reject 23,
    color 0x0472869aa5375367280594967543159807a8a1265614132032140,
    color 0x516a3987482456770596284918a8791a0343a4270760312251360,
    color 0xa39819676792468a5758a1035a394206758944650810321241630,
    color 0x0671249134a995a877150684836a7587639a87655624231031240,
    reject 23,
    reject 23,
    color 0x046a8596359673421508766a37887432059728919512431012460,
    color 0x6251059879873a494786a14a952365a7890a86737003421126340,
    color 0x68145459a7376820a98635975a620415897a37917510243234160,
    color 0x965a78a170382849338419a763792458279a06540710521241530,
    color 0x072816a745609543216a7598798a3569a70a21575634231031240,
    reject 23,
    reject 23,
    color 0x54235689765874690642a547893a97140388a1290610132372150,
    color 0x5684a736a6974122548976a97511759a830389726003412215340,
    color 0x95486503175a87937826a1249167a654920693a5a610243234510,
    color 0x5697a2804914368a934875358a164a19570485760720312152630,
    color 0x95272a79805648551638a9687914a18297036a470610423312450,
    color 0x2687a693453725909378648794a1570986aa68275641253031240],
    reject 1,
    reject 1,
    shareMany (0x087351642268739a945a714970362185a70948a9658485123032a10, (packedPaletteRows 5 0x1382039010c481a090f042)) [(0x52097367a4368650745219385466485aa04729a8497081123123750, (packedPaletteRows 6 0x27400540899404c90264107102)), (0x48527701aa293468189346824576a49735679a9715a560132032140, (packedPaletteRows 5 0x114808a0445008a4047048))] [exclude, exclude, exclude, reject 23, exclude, color 0x6107574298a96546132094a7a795158a6492a4654803312312670, exclude, exclude, color 0x4a6890122856374543268a57573a95a73867945a3710132062410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a38460a87954127853234960a61789605478a5678741312216530, (packedPaletteRows 7 0x4f00268047208488424408a1215042)) [(0x4a025071932863489564543290778a39605478891a5981162762130, (packedPaletteRows 7 0x57002a9015440aa08148096120d048)), (0x0593a6549728217a48674328509871396504879a426a71312015630, (packedPaletteRows 4 0x6c802d02168049050))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x68027a52674a79054a1791045834958a3649258a583081321312670, (packedPaletteRows 5 0x159006c1045200a410f090)) [(0x860a637847539802471651029484a95603794a5645a951231213780, (packedPaletteRows 6 0x2b400d480a94054882a4207108)), (0x7856006a33689a4241974015a86a4596937850a2742581231213760, (packedPaletteRows 4 0x8a104502121213084))] [exclude, exclude, exclude, exclude, color 0x79560683a69450241a7a1586538a680793a527420841231213760, color 0x0468470352a508a863a547627925461928740319a212183763150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a760160581453a34897968274a491864a952023748087213231560, (packedPaletteRows 8 0xae002e082a9015408aa0134a01a4413090)) [(0x6277095024958a654168854a7933a145483690a6974081312312650, (packedPaletteRows 8 0x9c8015200a820540279103c82262111090)), (0x08615371495692a647a542308697396848913a2a784a85312021560, (packedPaletteRows 4 0x8a100c820e2049090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x7a045361986250794285862054a591a67a48636478a081312321750, (packedPaletteRows 6 0x2b800f82049041c480e2107102)) [(0x735902618a654a784735465083aa8196074962694a8081213231750, (packedPaletteRows 7 0x4e800e8053220990814480a2105102)), (0x75036a541a996706485749085a381a257498a223864081213231750, (packedPaletteRows 3 0x56400e4815102))] [exclude, exclude, color 0x670457266aa39834975807468429658071a9a3450812123132560, exclude, shareMany (0xb879a917a334a34b225849a74b185653780396b26001812251340, (packedPaletteRows 6 0x1f800b8205a084500a64413208)) [(0xb8759814a73b2543996a28577b168563780398726001612251340, (packedPaletteRows 5 0x158204a10548416410b202))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1], exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    share 0xa853646869a012798743531089a2a754729a5864456471321025630 (packedPaletteRows 3 0x4e08228107208),
    shareMany (0x0154674169a5389a4695382056787564a710849238a782213031a60, (packedPaletteRows 4 0xac100d02125009202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    share 0x0a57487339a928478246508a9649a58319605721657561132023140 (packedPaletteRows 5 0x15c00aa0255009e500f208),
    shareMany (0x536107454a98a9453a7960852a17896089741a87436082312217350, (packedPaletteRows 2 0x270407404)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x065974232a6a120368a9835a9415948747865920456981321015630 (packedPaletteRows 1 0xf900),
    share 0x01672541584738aa492647309658a97459107a32a89986213031240 (packedPaletteRows 2 0x2b0403408),
    reject 23,
    reject 23,
    share 0x82457062589a97873495a32066a35101894357374a5431612012860 (packedPaletteRows 1 0x5402),
    share 0x016735414962a945a62749a08735846a901735a8276588312021640 (packedPaletteRows 2 0x270403408),
    share 0x4358a026407592a87151286a99a45369a7583076941891231036720 (packedPaletteRows 1 0x9820),
    share 0x5106756979a583471674a9205489a70684a19382436a82312312650 (packedPaletteRows 1 0x3408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3046654057aa91889a81379549a5272679805a75836071423213640 (packedPaletteRows 0 0x0),
    share 0x1524718469a78476323954a68a89546289105773a65560213031240 (packedPaletteRows 0 0x0),
    share 0x3665a3a7559808419224783a595147104786a978a94470213213650 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    branch [
    branch [
    shareMany (0x04278ab13274a699ab4805859161b30a986695385634512021340, (packedPaletteRows 13 0xf5004a040d010a421120829013c481e220f10878823440ae1813090)) [(0x368497a62a1978204a385615987b1265897974565625014014230, (packedPaletteRows 10 0x1a8117404b9024480ae2095084b8221410ae0481014))] [exclude, exclude, reject 23, exclude, exclude, reject 23, reject 23, reject 5, reject 5, exclude, reject 5, reject 5, reject 5, reject 5, reject 5, exclude, exclude, reject 23, reject 23, color 0x680697203a21276b9a435b7919786b30941a750415234346120, color 0x6278a8547943076152a5a7263654a978a185345132041061320, color 0x5b86b43293720267819965b87439a68589a5b26114032035410, reject 5, reject 5, reject 5, reject 5, reject 5, reject 5, reject 5],
    color 0x79a62685329a346345723a56487a113489715a978401082012960,
    color 0x635842954a671528a0426795a915864793a97a342713012016350,
    reject 23,
    color 0x835a79824856434a26173a89972a502967a854655613021017430,
    color 0x635821a94a2895a6550678397958420968a4736a0711023432150,
    reject 23,
    reject 23,
    color 0x9a7562165783a421a380492674639085647462910413052985130,
    reject 23,
    color 0x427383465a9776a91653a85a91208269457a45766511023023410,
    color 0x57325337a16278987018649386a43a95864274654614021021530,
    color 0x6255a634198627794048365a9745a8a5927a37814711023023160,
    reject 23,
    reject 23,
    color 0x4218373745794a7a624958583960a986157951626516032023140,
    color 0x6357459476214a49808a6571a6739829a3574a285712031013260,
    color 0x635217a498829576550386a94a5677a268498a430712013431250,
    reject 23,
    reject 23,
    color 0x7126a4437a85963a4698728592a037869a5398765625014014320,
    color 0x6954368a7684345824159727a930897326a5178aa912031021640,
    color 0x6157974130788a246815972945aa3682590589367003421261340,
    color 0x74a3a26a39286495707145388259a468527a94655913021081630,
    color 0x563136749a418695aa07539668572098a748a9450721023423160,
    reject 23,
    reject 23,
    share 0x6a78432b36985a5569781449a6b328a4760ab194b412031013250 (packedPaletteRows 0 0x0),
    color 0x56685a24a598417074915879246a48237969873a1733021062350,
    color 0x35546776a384289941357a693a20a283976879567a14021025840,
    color 0x568994356a177964027685a164917058349387a40723012412360,
    color 0x357a748926146985286a949a32801a963578461a4612034037120,
    color 0x2a434596789a16762a874591765071536898a5235634012012340],
    reject 3,
    reject 1,
    reject 1,
    shareMany (0x6451331027945083a8769875a9393a726528747a986800421261430, (packedPaletteRows 8 0xac102500865003202a8902c3016090b042)) [(0x3244598118a38674a79231a76986794a385726756a3560021021340, (packedPaletteRows 7 0x56080a810922068844c40a20911042)), (0x34514632279576839813aa7981682a758956a7a7689560021012430, (packedPaletteRows 8 0x9c1025401290094404a10250086404d108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x493567a92968a13557a8302476968134506478827590a1012412530, (packedPaletteRows 7 0x4d021e21150c0384854142a0911042)) [(0x309972355823816a5749a4279366a18950647876a45461012812530, (packedPaletteRows 5 0x1410990154440a2051042)), (0x657a479683672315843a9803a42319480584764a829051012216730, (packedPaletteRows 10 0x2b400b5005a082d02168055240a9043c408a1813090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa785967563834a19a232a79689316065478659824701012128530, exclude, exclude, color 0x6587a892339813467930574a76a35058476a74960421012162830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x80795a4046a387234912518794675486236589706a9601321215340, (packedPaletteRows 8 0x9d004608264115120a88854422a208b090)) [(0x80694a4075a387239712516794a4958a23a58960589601321215340, (packedPaletteRows 3 0x3e2023040f084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89406a04358778a496122a5746851a6453867073952601312215340, (packedPaletteRows 7 0x4d402690134109a0454482a2045090)) [(0x80329940379884a467a17258469a56796735806a327501512162340, (packedPaletteRows 4 0x4c1014a02a2113102)), (0x80795a403a978624913225468975a1743a56807689a601312215340, (packedPaletteRows 4 0x4c104c822a2415110))] [exclude, exclude, exclude, exclude, exclude, color 0xa936489391427587a366580739572386578214567510124024a30, exclude, color 0x824946a3a56389738497084a9a286937265615375610521012340, color 0x825aa6947a274563498706355967a452871318597910123032460, exclude, color 0x5636187430924827397286a51a458817560798252003412591340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    shareMany (0x427817a26856338491536479aa948501792a6895a68651023032140, (packedPaletteRows 5 0x540878902c441e210f102)) [(0x437817866a9542865a027548994a3751398a76a9216651032023140, (packedPaletteRows 4 0x4c10448222404f102)), (0x4218697279a353864a0a718697518aa834697554967651032032410, (packedPaletteRows 5 0x54102a014480a6210b102))] [exclude, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x879a236a659413793648085a3913a248627985a4456541021012630 (packedPaletteRows 5 0xfc007a803d081e820f408),
    share 0x426505a5834807917964978624a6491a89a6507a285a03312172340 (packedPaletteRows 1 0x5500),
    reject 23,
    reject 23,
    share 0x645a5822875a963734928a4568a3910146a75376934391012012780 (packedPaletteRows 3 0x27001b1009408),
    share 0x594aa0947a8817623127645a985467135796a036289600312125340 (packedPaletteRows 2 0x278013408),
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x563564194a78126765034819a28a97729a5486a9875471023023510 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x1445685376894279a802579a696817a71963587a235563012021340 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    branch [
    color 0x4278063378a14969a4417958652a87625a3a18575603521012340,
    color 0x0a1359287436749164367a08769815a0689978a55622413013240,
    reject 23,
    color 0x3865a3071939782a90586a4192a83a74162896544910725125730,
    color 0x9a24239382517a6751670489748a993872581a625605431013240,
    reject 23,
    reject 23,
    color 0x0283a5756472189a66894305a938675092a4169a5613124024130,
    reject 23,
    color 0x827403837965a5709316826159a364a509798a675614152023410,
    color 0x048753a3793761628964a8037359221a06895869561a124024130,
    color 0x5a468914266378791367054a875a9507148938520720213135260,
    reject 23,
    reject 23,
    color 0x4837095a986457427031859216a057842697a549a511263623410,
    color 0x0927546347981a2483a90773a868160a795a78955632514014230,
    color 0x0a75342756910a618498637a87a96129a85706285634213013240,
    color 0xa408267462874931a97a580465891973a562a5365613912012340,
    reject 23,
    reject 23,
    color 0x093574a732a87a2486093585a962176509a649875612314014230,
    color 0x684179752536396a2703159145a560a48797a6890510243324610,
    color 0x017624364895a987a2580697a2185107649689475632513013420,
    color 0x04359697231a257148710465658a9235760a998756a4231013240,
    color 0x970372473531968951864a07659a4a68739a6385562a421012340,
    reject 23,
    reject 23,
    color 0x8353967924a92642307a45941a7478031696a7850410215513620,
    color 0x876a89742153473920167a5a67836a05498a38490910251526470,
    color 0x586064892a4146a1439a5872419a72856909a6580730123523610,
    color 0x5a67a8462457783972031a89743360158944239a0310562126570,
    color 0x9146352975846832a75869a537141897a5087a295603412012430],
    branch [
    color 0x01435695376a8016927a1948987a236879aa42758722134043610,
    color 0x628506a93053196a74973a867168a594820a84273714213014260,
    reject 23,
    color 0x08465287973a48a193910a56267399a27504875a5614321012430,
    color 0x546107a9768532365723984a21967918576a58298703214041530,
    reject 23,
    reject 23,
    reject 5,
    reject 5,
    color 0x47368525934021aa8194275497a0a846735897169712631038620,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x085502166748798a37150646879240675a8619a29732341a41230,
    color 0x870745542093a6a314289a7596a2535687190a686a11234034120,
    color 0x152a7936870254a64498056771a39367a919a7816002534413250,
    reject 23,
    reject 23,
    color 0xa5978237814579524506916a832103647a8871a64002439613720,
    color 0x964a8020a764a1930875148251907236589793585713624423610,
    color 0x51649520a194798850a6714785663207859a89250732431613240,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x76273497125a8a618a0692a4987468a5397351985602341014320,
    reject 5],
    branch [
    color 0x4792437521093a46a8279683a186781596484a755603512012430,
    color 0x4379a824565701954a2857465827a942a30269380710316162350,
    reject 23,
    color 0x09285a7465694375631795086a32847802a968a75613421012430,
    color 0x08342279554693716627840995178790635a68575613412012340,
    reject 23,
    reject 23,
    color 0xa629145a47a5367960394725317a8765048528798510312421630,
    reject 23,
    color 0x03873865a246485916a30727a186a904528a57895614123023410,
    color 0x7638431620873a92aa510863839650a2594677495614521021430,
    color 0x654a247175864339596835078159a208964a49720710213361250,
    reject 23,
    reject 23,
    color 0x073987364127a552a5019661a78968340a7a84565614235023410,
    color 0x5824649863759a636a810742679750a2489a75980710321132560,
    color 0x6824a425056837795457a198576943a07924648a9710231361250,
    color 0x017a98a365298439587541064679a805379a58175623421021340,
    reject 23,
    reject 23,
    color 0x03a9746874026848735a6229a65416859a09a7385612513013420,
    color 0x5945757128936a7379a608a476526084a1581a360610243324170,
    color 0x6a9475356a715894301697829a47985204a157480720321132560,
    color 0x83916a9759a023a374693178276a8748526905640710421241530,
    color 0x684514867569a3a57970358451a9441709a397620720213321650,
    reject 23,
    reject 23,
    color 0x4928615475a16855901736a827937592048837a40710326632410,
    color 0x589a14956953756674180a4a278a80367293178a0720321621350,
    color 0x82577674a813a939246508485a93709452a659820510136326710,
    color 0x32847586783aa15157926864a724a963570965a15602341014320,
    color 0x743a568945639855608721a2941238140696937a0610247127350],
    shareMany (0x5903763084171724a624582950a4a6187a4398a6985086132523710, (packedPaletteRows 8 0x9e004d2026841340889401c821e240f102)) [(0x690827a9a4753517065682a69477463850489a4825a081132312560, (packedPaletteRows 7 0x4f002b10134209a044d009240470c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73054523a4982619076a8a473596518a40928698a64081213713250, (packedPaletteRows 6 0x2b100740259403482122105042)) [(0x0647325a9a35278104a68734695416959287a0a2976561813013240, (packedPaletteRows 5 0x1388049041c408a1811090)), (0x81394023246a0754a879647591a7a869827560a9183563521012340, (packedPaletteRows 2 0x1a4209108))] [exclude, color 0x6950402534a87143579786a20361707869454968a821213316520, color 0x81264032347874156978a6517a489639a87957a25602531013240, exclude, exclude, exclude, exclude, color 0x73586131479a0274668845194a29545789669a585802123023710, color 0x6302758942751a394579264a781a6a43590a45984801312612370, color 0x93470864827071539958a925476514a789a606a85621312012340, exclude, exclude, color 0x049638482a581035973a54683617a782650926a75621714014230, exclude, color 0x508933a65861904a224a59769586a76a830a97826041312215340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x0355a91868914627a2a6789043187a399274508a4654a1321025630, (packedPaletteRows 6 0x1b100748059082c821e120d084)) [(0x0355a9186791a62782a6789034187a399274a085465481321025630, (packedPaletteRows 5 0xd88059402c822a220d084)), (0x03429718a691967a45a6489073187a326245809a5647a1321028630, (packedPaletteRows 2 0xe9013108))] [exclude, exclude, exclude, exclude, exclude, color 0x038461552769620446293875957a879841560a388521143093120, color 0x927045a48370a562748816754a694388267506895631231013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64579024847573651586319768a26a1998a2741a384a80123032560, (packedPaletteRows 7 0x4e4012840940829043c80a62413102)) [(0x5162805a94277341549737548a67a6984826a9a8369680123032150, (packedPaletteRows 6 0x2710034801a014ca00a4111120)), (0x0365259794a374806418789352a821a95a4870a7465681213013420, (packedPaletteRows 4 0x9c401d0096410f090))] [exclude, exclude, color 0x47927385817364593a48250479498519376983626510612021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0xa843973135808924647a2a68753617536407897296a561512021430, (packedPaletteRows 6 0x2720018408a044500a62413108)) [(0x0a963781a69743205876240a39591a480756485289a481312521630, (packedPaletteRows 3 0x55081a4047108)), (0x536240197a47a9086a570253946941a307654887a52641312821730, (packedPaletteRows 1 0x9102))] [exclude, exclude, color 0x471090464958326aa6521749895175670482a7899731352821630, exclude, color 0x65087134865a93769a358924471a820648729a473801213421650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x0a54389a74947258679836a046274921805a9773518561123023140, (packedPaletteRows 5 0x15c00aa1055022a804d208)) [(0x0784376a5394265a492150897697189a38705685247561132023410, (packedPaletteRows 3 0x2481224047108)), (0x02464a1383957a09588a5942778469398756a0a6258561132023140, (packedPaletteRows 4 0x2a1034841e4109120))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa78404734699632a55a80956187218376219704a564871325021430, (packedPaletteRows 2 0x2b1013840)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52647139436a0895165434a8769892677852a17a594180123023560, (packedPaletteRows 5 0x13880ac20150812410f202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x0a76a53356128956a4518097678a914397805292784891236023410, (packedPaletteRows 5 0x15410aa02550092408d202)) [(0x02a3976846161594a49348705497585180976278532a71263023140, (packedPaletteRows 3 0x46200a8107280)), (0x036445a2981682507471624a55a3798973a460a7981971231063820, (packedPaletteRows 4 0x3a402482224089202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025669a94877345845365018a5a286a782609471349481123032950, (packedPaletteRows 4 0x9c40152026500d202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6503568147397a506849284a516a264843a78250914087231123760 (packedPaletteRows 2 0x27080b408),
    share 0x05645812475374906a969342a851a8951a82408237a786213031650 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x690a526247978011677a245384378984016a5935896085312132670 (packedPaletteRows 3 0x4f002b2013420),
    share 0x094538a7328a704357a1846598629372465980475166516210217a0 (packedPaletteRows 2 0x278013402),
    share 0x04573a4797614a389518a059636598528460a79a685682321012430 (packedPaletteRows 3 0x5620128409402),
    share 0x6a594288537097a36a963597418284a54620985a654781321012630 (packedPaletteRows 1 0x1840),
    share 0xa74802374590381a6345962784a6a549a9376023765561812012340 (packedPaletteRows 1 0x15880),
    reject 23,
    reject 23,
    share 0x0646923a43857910242571986879a63a6874509457a781231053420 (packedPaletteRows 2 0x2b100b840),
    share 0x57280a494266953a8674a31054971a6502a47936897081123372610 (packedPaletteRows 1 0xb880),
    share 0x6953a4876a02763735089145646a98873059a22a174941231021760 (packedPaletteRows 0 0x0),
    share 0x5637624758094a1a399871a241a9476485937075a26480132235610 (packedPaletteRows 0 0x0),
    share 0x128654337a99182a6223706a898576476a851975a94560413013420 (packedPaletteRows 0 0x0),
    share 0x56830a529053467a7248a16956978271293a8094178271324041360 (packedPaletteRows 0 0x0),
    share 0x15736849a264815a7552491a6369a74a58309768279970132023810 (packedPaletteRows 0 0x0),
    share 0xa205345891796438160419687762a59287a0356758a563421012340 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 5,
    branch [
    color 0x4712937a28104a8436867531627a9984675954865603521012430,
    color 0x03279a92441a87a6596723086813798076a87a695614312012430,
    reject 23,
    color 0x8204251875799536a6783a013458a7a912485645a710326162930,
    color 0x790a3283920742751367845a68479a82590852965014a13163240,
    reject 23,
    reject 23,
    reject 5,
    reject 5,
    color 0x027493587087a2538a795163189a9367240945385611425023410,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x53268657899724176a5328a79311a894760495766004312125430,
    color 0x5464367921787a8699358401a5839890256476540910321215630,
    color 0x917464253907874390765841457268635a9a69815623821012340,
    reject 23,
    reject 23,
    color 0x2587397801347647261a95682a7a409263849a289a10531352470,
    color 0x934a74087554693a2756486148929813670876937610215521340,
    color 0x5146712063879323691875a567968592a40947857003421251430,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    color 0x8605a974394543723891755621a4078216a7a9389812063162450,
    reject 5],
    shareMany (0x385970a228631397471a87635896275a984a65a4165560421012430, (packedPaletteRows 7 0x1e0822811140299404c8226404f102)) [(0x4856706228a7149637195913578938a52489a6a7548560321012430, (packedPaletteRows 6 0x131009820690434809e2103042)), (0x485670a22894146a3718927865497a4861379aa3957560312012340, (packedPaletteRows 5 0x11402691034821a4043048))] [exclude, exclude, color 0x8216304158797475963856a1975a86a84527a3965610423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08497a32692a516889542a795033615a58047647689a51312012830, (packedPaletteRows 6 0x1f200d880990424809e2109042)) [(0x45a62793856a9143675a38402597318a085467a4962091012218630, (packedPaletteRows 6 0x23100b4085a013c8226180f048)), (0x083a7942682731657938279a304461395804769a658561412012830, (packedPaletteRows 4 0xa94054821e210f102))] [exclude, exclude, color 0x9482307a82931265296385476514865879a7a6955601413013240, color 0x80a7546969868a437a2340784158350379a346729021152215680, exclude, exclude, exclude, exclude, color 0x9657a32839a167a94a28074347169057486286970651012412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x87564037278a48934a15a149506925a706923a78986561321012340, (packedPaletteRows 5 0x118207a0814a01a4109108)) [(0x867406325a288969417539174a67a984245a9780564a91321012530, (packedPaletteRows 5 0x19005c4035021a8087090)), (0x325a093547930867a6245461879978a28a765930897601421125340, (packedPaletteRows 4 0x2a0204c02a5015210))] [color 0x573684918a5437a962732409584136907584659a9612012821730, exclude, color 0x0249537687a5a43718448105797a42892305a6595681321012340, exclude, color 0x57906084a392918351447869682759a5378201a5a013421627340, color 0x0365846879a50447242875969843671396850a956512132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5830a6082863957174539574a284a1981675906792a703412216340, (packedPaletteRows 5 0x159008a0154c02a2413090)) [(0x308a254094287a3693514928a57754986735808a379501612162340, (packedPaletteRows 4 0x994054882a4105102)), (0x51307603274172a48529a2689578a7499a1860965a8603412851340, (packedPaletteRows 3 0xd0226404f102))] [exclude, exclude, color 0x804998037647a24a3122a845971a4573a80795686051312215340, color 0x5890402267448368a3125867a36956a79504586a7031712152430, exclude, exclude, exclude, color 0x7293082837aa696a134396589675345729a459a75610421012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x74828013a380765932a4356a7986a173659a70a9752561412021430, (packedPaletteRows 7 0x4e0812805322029084450222111102)) [(0x0a437a1687a234956829429830a9673858074689456691512021530, (packedPaletteRows 8 0x7c8055102a811540239103c481e220f102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x82173058375a7476190861a95a9268643a802793a45561425023410, (packedPaletteRows 5 0x1182079043c808e2207108)) [(0x871340a835765279a16497805a32680219a7839853a561425023140, (packedPaletteRows 5 0xf4087a013484122409108)), (0x84139076397652781a02836a4a354765a180977a289561452023140, (packedPaletteRows 6 0x27201330039021c80a62213108))] [color 0x091a8617423986734426780a789a63a70681958a6521432032140, color 0x9480409594a76a3825678a49a7158158670756a98032312261340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa288367469a35217136a50347899728a6a908721456071025154630, (packedPaletteRows 4 0x4c401520125011220)) [(0xa98430835276348746a58597a13275a90a294786465591021162430, (packedPaletteRows 4 0x7c104d20268407280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4160501587a849267342a5649789a586871a9029875703312261340, (packedPaletteRows 3 0x2620068113208)) [(0x84a0604a58129546932772896a416987157680956a8503312721340, (packedPaletteRows 3 0x2700128115280)), (0x4260508a7427a191837495a7846684959618a087926503312162340, (packedPaletteRows 2 0x2b1005410))] [color 0x64540958260184173867952a648a4756a7950857a023312712340, exclude, color 0xa054a097324791194588146a269782685705986a8073321152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x028893a45937406a5797658246a57831967580a6289561132023140, (packedPaletteRows 2 0x131009280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa27060a49358658413362785971659957814606a892801312927430, (packedPaletteRows 4 0x4c402e080a8409280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x563062a17429013785944a89671a768529538a60876803421152340 (packedPaletteRows 0 0x0),
    share 0x5231605684a06374798a7a649828579a785160a8972903412125340 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x581720668a53719743a2953864579a96a81450298a6061043342170 (packedPaletteRows 1 0x11408),
    share 0x504915a736185a823479804258a5633847691a2793a431062627150 (packedPaletteRows 3 0x4e402b0401404),
    share 0x4256857a6104938421694517a8697aa359827097836700321125340 (packedPaletteRows 2 0x131005408),
    share 0x85576934a89632793618308a517a745924706859645071021214630 (packedPaletteRows 2 0x131013820),
    share 0x9a438902673087aa4312846a5976594176835076852501512216340 (packedPaletteRows 3 0x1e40271013820),
    reject 23,
    reject 23,
    share 0x26581029876a573743329618549a517a892460687a9051043342710 (packedPaletteRows 1 0x13880),
    share 0x56813704713922836439726a595a86a8169570745a8600412251430 (packedPaletteRows 0 0x0),
    share 0x826745a7439864a72320915485489a9a703256a8567051031321740 (packedPaletteRows 0 0x0),
    share 0xa90876485204a763a537169585a239428a769085497901321621430 (packedPaletteRows 1 0xf820),
    share 0x56725046429a86573a89217453a57943a9876094681071032132650 (packedPaletteRows 0 0x0),
    share 0x865651756a348947323a90475248a54019726879486071023231650 (packedPaletteRows 0 0x0),
    share 0x147a985312974a724845a67896854a3781965096235560312021340 (packedPaletteRows 0 0x0),
    share 0x9809275431768476132a84605687a501659387a2579563412012340 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    shareMany (0x42653870a9547890363a824561847a7492a85376396601021125340, (packedPaletteRows 6 0x1f20138807a043ca0164111108)) [(0x427a986037534380963a9246518475467aa7592658a601021125340, (packedPaletteRows 7 0x4e802320134202a0454a0222411108)), (0x7a3844023286a97164168955297845467a17835a95a653012012340, (packedPaletteRows 4 0xae003e08264411208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x47127a0616549834389574987569a8262a98718365a651023032140, (packedPaletteRows 7 0x564013040f4087a012c882a240b102)) [(0x43127806a649983498a155478a379526289a76a7615651023032140, (packedPaletteRows 6 0x13040740259042c48222111102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    share 0x8249630a79325904375466541784a798782a395837a601021152340 (packedPaletteRows 4 0x8c4056080a8113202),
    share 0x728956a06534a302411476845786a46897973a82519803021125340 (packedPaletteRows 3 0x3e202b0805408),
    reject 23,
    shareMany (0x85473a262673a9680453492785668a51149a374a587731012012460, (packedPaletteRows 2 0x27080b480)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x57493a802394804a47632165738a35975a68299a876601021215430 (packedPaletteRows 2 0x171011500),
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x80953740647326a75928a528a195649836180779a64081432123750 (packedPaletteRows 0 0x0),
    share 0xa574207397261984184a662a857835968145a969857563012012430 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    branch [
    ],
    reject 1],
    branch [
    shareMany (0x56a20a49398273150663470792345351890654784a6798112812630, (packedPaletteRows 4 0x4c802e202a2215108)) [(0x7a04a53709463528678459697184a38249568a0339a061221123540, (packedPaletteRows 3 0x4e20228111090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2506380459474a8933826893a62739765187097a56601412125430, (packedPaletteRows 4 0xac4015009e500b090)) [(0x507a4964079363a2848237268359a895571860895a7601412125430, (packedPaletteRows 5 0x15a003a4054a00e220f090)), (0x759a593404a3640372618a2678594a468157608792a601312215340, (packedPaletteRows 3 0x2d00826015210))] [exclude, exclude, exclude, color 0x02a3746289758573a7498518049a9658a92073a66514321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x794233089862581a439a4767248451a6786a59a3657650112012340, (packedPaletteRows 7 0x3e2026900b4089a012ca00a404b102)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8043a4352765768901934aa7935a98147064585267a952112182630, (packedPaletteRows 5 0x1c006c201c821a4049102)) [(0x0896374a887935140675a2053965316a605478a4792962112218730, (packedPaletteRows 5 0x99008a04250092480d202)), (0x7960840713a68932a548350534632a9657640851987a51221421730, (packedPaletteRows 3 0x3700122109102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03758915468a426091764a93578742a9618750a9378651223023140, (packedPaletteRows 3 0x468016410b202)) [(0x0583791456a84620971649a35787248516a7908397a651223023140, (packedPaletteRows 3 0x2d00aa4213108))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84954083731a0762a56387371698aa2953a74890564651221021430, (packedPaletteRows 4 0x9e002520164213208)) [(0x0597a7a9956334820a3485430681a82439068457756681221127530, (packedPaletteRows 3 0x56801e500f208)), (0x43605a76872478039194a858249679a7145936a0985602112152340, (packedPaletteRows 3 0x1f000e9015408))] [exclude, exclude, color 0x7835a03394a81624a1717945a8456279786306896005221215340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435a3804794627901368299283567a787568408697a605112125430, (packedPaletteRows 4 0xad0054a0024815210)) [(0x386a94024723957086894a2a5694747a36781075893601512152340, (packedPaletteRows 5 0x15a008a0854a0024815202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x567483857a939027a145a940637a32640674588a946061221128530, (packedPaletteRows 4 0x5c404e100e8107280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x6a357908924402386a49485761486257935a056850312211a9340,
    color 0x9a3789045294061a65487236a95174a68506845950321121a8430,
    share 0x6387372842ab435a916157682b6a86b83a01a8b77040521512340 (packedPaletteRows 3 0x36202e8107402),
    share 0x74354238798b1b6975a4b97885714968b303b8956020112152340 (packedPaletteRows 2 0x2a8217402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x75606846972584975203a54884a913874694a2399830112123650,
    color 0xa95207642a01378435789a26619a7357860857699034112615340,
    reject 1],
    share 0x6a371504892a58902446939487165485977685305a170322116a340 (packedPaletteRows 4 0xae0005402a8215408),
    share 0x3a4a089596271702345632876459a51a386150289766047121a8340 (packedPaletteRows 2 0xf1015402),
    share 0x948aa50976530478197243678356358a9764508a642502112126430 (packedPaletteRows 1 0x7408),
    share 0x78533a05493a64188729529467aa67899675309a862600112125340 (packedPaletteRows 2 0x131005410),
    share 0x70533a478986190746a22758a499816aa89530a3652604112215340 (packedPaletteRows 1 0xbc00),
    share 0x5a43824732360419a876796a8548754a58367026a78600112152340 (packedPaletteRows 2 0x2a9013410),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x892aa807453640184a9352497687654953697097852603112125340 (packedPaletteRows 0 0x0),
    share 0x5008761291613a94a4688a30529429a785470636458942173735120 (packedPaletteRows 0 0x0),
    share 0x257680479284091387a4a482659564973568a09a376603112152340 (packedPaletteRows 0 0x0),
    share 0xa704264632650891947529a85468541a653870589a3903112172340 (packedPaletteRows 0 0x0),
    reject 1],
    reject 23,
    branch [
    reject 3,
    reject 3,
    share 0x57603402492871a6368349957864284519a15870865103212975340 (packedPaletteRows 3 0x56202b040f408),
    shareMany (0x9762403a8a977589663a1701984a5834a2645087456455121012630, (packedPaletteRows 3 0x46200f0405280)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3099473878616a0494573257a89286a3845927601a6601521251430, (packedPaletteRows 3 0x1e202b0413208)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7099454a4a633807982757618498529623587a60a86603121125340, (packedPaletteRows 2 0x2b1013204)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x73a219055847683a9652838946307a798167a512564900214124530 (packedPaletteRows 3 0x1f00129007408),
    share 0x754305764617089433a2588a2396739a6981a74064a981212021450 (packedPaletteRows 3 0x560816900b410),
    share 0x40972634736a81904857398a5749458a658792a0a65501321216340 (packedPaletteRows 0 0x0),
    share 0x30a44586a953798068375671849749a2825973607a3602121125340 (packedPaletteRows 1 0x13880),
    share 0x70345160a78167336a8268a92044593a847a5913934901252285160 (packedPaletteRows 3 0x3e082a8401404),
    share 0x396598742a809364753654619788a724a327859078a600121152340 (packedPaletteRows 3 0x1e200a9013408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3645a0967483742561a407182966a97852839074572982131013560 (packedPaletteRows 0 0x0),
    share 0x965065a9747360a84537402195aa284938a26497478082131132650 (packedPaletteRows 0 0x0),
    share 0x370a69a65150328791435461978285a46a783950985904121276340 (packedPaletteRows 0 0x0),
    share 0x94206965278357447518816490a7a4560823a96578a563121012340 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 3,
    reject 3,
    reject 27,
    shareMany (0x706943574593a30813842a8569762a97786a508a645501221126430, (packedPaletteRows 6 0x27400f880aa014c882a4113202)) [(0x4038a690a8147a54359637517686792886a94014789703221251430, (packedPaletteRows 2 0x170413208))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5968490747533208684928a4976a75143658707a269603112125340, (packedPaletteRows 3 0x4d02224111202)) [(0x4539670378a1540829248629475a974115698067a29201312856340, (packedPaletteRows 2 0x16810b402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x743a04a8981350697369526591a878745a673580873501221261340 (packedPaletteRows 5 0x13880aa802520128409410),
    share 0x7283a43085426098339671675294aa959a568095867504112172340 (packedPaletteRows 2 0x2b2005402),
    share 0x509a873493658a901142794a875a786556178068352702312126340 (packedPaletteRows 1 0x9820),
    share 0x82a4590293657386a64361078957568493a274a8941401021712360 (packedPaletteRows 3 0x2e400f1005408),
    share 0x85494a755368a34a726991406786a78292675a36819731021021540 (packedPaletteRows 2 0xa840b402),
    share 0xa25689348230a474735174829566a47867358087356500112162340 (packedPaletteRows 3 0x5620270405402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x36601579741a705829468a34965548a951087298723082413231760 (packedPaletteRows 0 0x0),
    share 0x45168017a47329674285563478a695a48a216937965982013031240 (packedPaletteRows 0 0x0),
    share 0x299407874267083485a1a864597765943859606a325503112162340 (packedPaletteRows 0 0x0),
    share 0x23305285a9847a6a713997862047614996835a68a73564112012340 (packedPaletteRows 0 0x0),
    reject 1],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    share 0x4099532064276a4a785839716837692567a8907a485601321152430 (packedPaletteRows 2 0x2a8053202),
    share 0x5a341605a79890297263648957178a45867a235057120342118a340 (packedPaletteRows 3 0x4e0802a015410),
    share 0xa7946720532301916853247865a8564a158670569a7903412a12340 (packedPaletteRows 1 0xf408),
    reject 23,
    reject 23,
    share 0x406895833469740a377591a383a76252a47890895a6602121125430 (packedPaletteRows 1 0x15408),
    share 0x4978a13a650a376548547698286149135786a038927600212251340 (packedPaletteRows 3 0x4f00268413404),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x4137903849587466a705248a9786a9a29160878a152652163023140 (packedPaletteRows 0 0x0),
    share 0x46218aa2545379734131768958a9265784906aa9658650123032410 (packedPaletteRows 0 0x0),
    share 0x3a097876305942891694738657265a815a927058a17654123023140 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    share 0x9a356905864a093742a11467985287a56783a290587803421126340 (packedPaletteRows 2 0x1f0415410),
    share 0x3948609653771048a734486a259a54896783507a538501212216340 (packedPaletteRows 3 0x4f00269013402),
    reject 23,
    reject 23,
    share 0x70568403a7531484a258a367983972297a46804685a601921215430 (packedPaletteRows 1 0x15880),
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x3570629a472745968a5a3168928a5190681a7489473481023132750 (packedPaletteRows 0 0x0),
    reject 3,
    branch [
    ],
    reject 1],
    branch [
    share 0x534127a7a9387560198a5368092373284a78591a654400216162530 (packedPaletteRows 2 0x2b1013820),
    share 0x73508538a149407234698a38a19679752a69785074a506121261430 (packedPaletteRows 2 0x2b1013840),
    share 0x8a719804573049836932a465817269a76547928046a703521125430 (packedPaletteRows 0 0x0),
    share 0x5746310186a063829975981a546a964575983a20a97804321271340 (packedPaletteRows 0 0x0),
    share 0x936489087254a391a6426487a19789a2a7253680518200321167340 (packedPaletteRows 1 0xb820),
    reject 3,
    reject 3,
    share 0x36790155492a58376486854210947682029a8437a49782131031a50 (packedPaletteRows 0 0x0),
    share 0x0a8a9301645962397541567491882a676795a83087520432118a340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x59650387a84a73223187643891aa3429586a4097645470121216530 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 25,
    share 0x43579868a7197a304682438456aa49529a385036715561221021340 (packedPaletteRows 0 0x0),
    share 0x6890a42841597043a56975a826449158617580a3872502312761340 (packedPaletteRows 0 0x0),
    share 0xa834530795648929714a69584728497176835036725500112216340 (packedPaletteRows 1 0x15880),
    reject 3,
    reject 3,
    share 0x3078675546875260149a6903a459541a8479614a398081223123750 (packedPaletteRows 0 0x0),
    share 0x0565380a8433975371426a54728798617a68502679a804112216340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0xa091848a924956365437872460a754a8635a8992657563112021340 (packedPaletteRows 0 0x0)],
    reject 23,
    reject 23,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x74a95304853372998a5a84716879642657a8303968a600121215340 (packedPaletteRows 0 0x0),
    share 0x74a58019803894a697670345a35762824a76394a397901221621850 (packedPaletteRows 1 0xb900),
    share 0x436a25728a853745762695304695817104693898736300112412750 (packedPaletteRows 1 0x11840),
    share 0x45663257489639a7343a70285578a181a75469a9285980112012630 (packedPaletteRows 0 0x0),
    share 0x5a009827567043952a81354a7497657394a26034a71932161618250 (packedPaletteRows 0 0x0),
    share 0x86429a972954a367342935876658a13168405a4a5685a0112012490 (packedPaletteRows 0 0x0),
    share 0x29470683453176a7532a389043295889a27465745a9450161612730 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 5,
    share 0xa398356a77194248a6954a2677914a1765839036572600812215340 (packedPaletteRows 2 0x171009820),
    share 0x256a078546973618597045a81892456a3284799471a483021132650 (packedPaletteRows 0 0x0),
    share 0x25690479a718684613502649a679a3a85134977a425481032352160 (packedPaletteRows 0 0x0),
    share 0x13501984a67522798a78925466547a8a691350a6739504012261340 (packedPaletteRows 0 0x0),
    share 0x6230438a5591717839657814a562a88397265097853704021162340 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2066 : Classical.choose (branch_form_goal 0 5 [2060, 2066]) :=
  from_hybrid_multiple_tree 0 5 [2060, 2066] tree2066 (by decide +kernel)

private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [2060] [2066])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2060, 2066])).mp certify2066 ht

end RangeProof3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3
