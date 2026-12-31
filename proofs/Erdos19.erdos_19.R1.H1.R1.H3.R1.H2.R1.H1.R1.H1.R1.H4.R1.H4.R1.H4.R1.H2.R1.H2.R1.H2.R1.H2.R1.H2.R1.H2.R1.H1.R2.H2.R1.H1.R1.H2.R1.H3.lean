import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1

private def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [1090])
private def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [2114])
private def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [1044])
private def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 530] [2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])).mpr
  intro m hm ht
  have hparts : ([1044, 1090, 2114, 2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168] : List Nat).all (fun m => ([1090] ++ [2114] ++ [1044] ++ [2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1090])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [2114])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1044])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1

namespace RangeProof1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1090_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x17958b233a2904a8797546a6953183a76269a4656504121012430, (packedPaletteRows 20 0xbc801d201e8211408b9802c90022817120a8885c422e2056c80b6101b02215016a4075101242111816848)) [(0x278470133b1694a85a3b86ba5732865a718655ab6504212021430, (packedPaletteRows 22 0x2708074807a1024a026480922008a04c30260a1304898225409259006c2066043ac025500ea2094900a422520488c0)), (0xb3a5308972969473a1784aa673858972528694656504121012430, (packedPaletteRows 21 0x17c00bd005e402f10178401c105e022f00474203a042ca002280f08498280c0c099014c0885801a881920488c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa329b69a25b3104367958034298a461b95476847b810512612530, (packedPaletteRows 19 0x57002b1015840ac0456008e84074087910344812210d10278183b201d820ec087540029011204e890)) [(0x2a8140733956439a896a58079a536a9277206b565614125012430, (packedPaletteRows 24 0x2e005e008e9011110b88124301e108d048881844052d9016c1086043ac0115016a40b4a05a442d210e902b4605a242d0a06848)), (0x0b374298975b1a3044895389a2576513b8690a2b5614712012430, (packedPaletteRows 20 0xbe005d082e820d408798034420e1211084682444110e0606c80b5405290252112902a4604224210a14848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x6183524972363089967a02358b795154678a609410512412630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21a759a673930897628053294346515476a8606410212415730, exclude, color 0x47282759513316389a809324719a485476ab9ba010512482530, color 0x845a0389870654564b673a598127639680a47b6312125012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b37449327a5389a484a5a8097927b51a30756585612128012340, (packedPaletteRows 16 0xbe005d202e84174109a043cc012220910868815aa02d4816908948142302d1096844)) [(0x4563773ba91620918628408645957a6823497ba91810321427360, (packedPaletteRows 22 0x1301098025a402d0826811528039103c40aa1815090a8421412259016c08b5803aa001480a908b4605a212d0916844)), (0x8607bba0293613498948708645a2b863450674635712721912380, (packedPaletteRows 16 0xaa043ca02e2817120b8882440aa090702456042ac02d5006a40a4a02a4215204a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x54219938678564017536065478a7450348a87b4211326028350, exclude, color 0x4127590837543a5689346a968a292a8765a9656013821012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0747486a23590668a595a78b369a3a957085756212131013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x365a9068749226b8128438b7954648b795670b759a12313015240, (packedPaletteRows 19 0x6400f10078101a1025022a600f280a92054880228091087860440511900ac0895103242192056890)) [(0x29713b84742b65934a67501b768989527a8153565603126012340, (packedPaletteRows 21 0x179009a402508228117140b89004442e21171027842240c2a0288c80a6105b04216016a8035104248212048890))] [exclude, exclude, exclude, color 0x173042757b38b393829569a519a586a67b456b9024121a14730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x4315a0b772b949a275b4a3954b894a85a796365102713013240, color 0x3824760998a2a451495254ab6a918b26787a356015613013240, exclude, color 0x8b947316349054826a37075649a2876b98a495b120321821370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x122b049639a73643974aa789197b2a87b2a8b56403161012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6751389552680764971b4348015624b407839ab7b812326032710, (packedPaletteRows 19 0x3600a684033009910444822211110258425320158414c10958052a0294414920a4884a40a91214884)) [(0x24b679a0b9150864386411394857a878467507685012323a32610, (packedPaletteRows 18 0xb100940899805ca026281312098844c40ae1817090b8425b082d820aa80a4905244152052884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x825631697498745a2843a486946539a85797a50010352126340, exclude, exclude, exclude, exclude, exclude, color 0x9a4b3b91295085485b460567356438769446a6a211312032950, exclude, exclude, exclude, color 0x357214b298a947a29890471a3465a57b188bab8010353135240, exclude, exclude, exclude, color 0x9a50423765807541784687a63378639854859a4210312612570, exclude, color 0x7465907390854596438294567ab63867b04621b211312082350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27397348a9b34b968154b18659b89570583676b75602121012340, (packedPaletteRows 20 0x2c4016021e900f420a9401c480e20490c0a8485421120906c20a60452c01d500ea20a4902242292052884)) [(0x2a79843689347b9a319a514856b46a80563876a75602121012340, (packedPaletteRows 19 0x16200b0111480aa085d021e480722048a024482e210f0c078243b201d840ec0835805a480d2052884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xb12580b86340a6543968675a582b24a87069a9a315421012430, exclude, exclude, exclude, exclude, exclude, color 0x89750293a032831476165786a297736a20a6352448121019340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3874a148ab75093878236293756ab56a76a589250610412521430, (packedPaletteRows 18 0xf01154808a0424a0124403108988114142e090f02496085ac0014816a20b4a02248252216902)) [(0x3b84a1476982098397235a963b58851b65b477290610412521430, (packedPaletteRows 16 0x3e001e022e8415410494054442a1205050a8184c092a028ec20a5800290294416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8509146ab330874629b827a35947959b56465b5310212421830, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3456956b65078918a4087149387a9ba6757baba120323135690, exclude, exclude, exclude, color 0x23a57047464318948309b756aab96590b386565112728032140, color 0x71ba95837520a938ba04239878a9135746289b0410512421530, exclude, color 0x7630a4637a2862589159278038a937457698506110a42524130, exclude, color 0x367a47a320456a8463592a8371537a4756b2606810812521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47913a0694b07486382ab8a9b62ab49623a90b575611327021340, (packedPaletteRows 16 0x4c105e009e900f4207a084ca00e241510228244405218416c08358042882d240a902)) [(0x275391384965072867a59085648ab4996a4b7a46b810321471350, (packedPaletteRows 19 0x17000b04058082c0235081e810728039100c4096180b048980a2b022d6000a40b4a01a48292116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x359185b82a70346a735107854ba1423986b4a9a210827472310, color 0x4127539a9380a7b27ab8895987b53a8297b9156015321021340, exclude, color 0x72a964b4732098597105674a96756354285b910310121426370, exclude, color 0x6a247388479a6387944b9762a9b4973b2a156b0010321621340, exclude, color 0x817644b7709286328506754b25865a34b895129310321461370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a407921279b485a964896740348b5676b9151566010323532140, (packedPaletteRows 21 0x54808a0855022e481714098844c40a21205084b8283c1122060f024880a43022d600ea20a4905a44092116902)) [(0x215a9978564065637543640879789b44078158b1b412323032160, (packedPaletteRows 17 0x15a002c0454c02a5015240a9104c501a2413102a610530415810eb00a490324429210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x27359ab4a6075675a25698496814142687ab680310213473250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a4207b69ab9a465a06974b29b461850a295656713237023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x254a70949a6705a3619b4186579aba76835867089632121012340, (packedPaletteRows 16 0x2c40160216900b4205a0424a01e2817108486024242e0907024b6402304118116a20)) [(0x983a7b561a80a27b3526a48b05371b56820758675621613031240, (packedPaletteRows 22 0x278013a009c404e102704098109c044e01128217300b89024441212050844828240c119008c20460422a0114808a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a633aab7878b0384b97098b6a2496b019379785616212021340, (packedPaletteRows 13 0x9408792034880e205508448244409159008c2056082aa0154808a20)) [(0x7245338967a806a119876025987a465654931ba7ab10342124380, (packedPaletteRows 14 0x23080f8049a40150816600b28059105c40a2090d01486101aa0014812a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2106a8835b3806796a37b86a246557ab8474ba5013252721360, color 0xa6936771ba2706434b047528981ab561239b440120314235670, color 0x3177b8859189392ba72a497b845660b751a9b54013252021380, exclude, exclude, exclude, exclude, exclude, color 0x2a1650649393768352b798b26465785091a79b0013142524360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1876a29a3270437939648738a198a36b268794565604121012430, (packedPaletteRows 13 0x178049a0414422a1081044b8125c052d9012c2076045aa02d4814a20)) [(0x28a58947396b693531ba514a89ab384098a4b4566402121012530, (packedPaletteRows 20 0x2c4016021e901142079405c900e441714098844c409e180f090784204110e060ec2076041aa01d480ea20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03a41b5b6783a047569725a724a6a6173028565142135032140, exclude, exclude, exclude, exclude, color 0x179b93473a5782563a8a59ba759608a49764556401212021430, exclude, color 0x098b3a71a96270443869657a74892638a0981ba147321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8344b85b707a84658b06735a7a26b19a2789355613125023140, (packedPaletteRows 14 0x2f020f4086910045012220910898810c2102089703068125c052d9010c08)) [(0x2a9b304874514a893b690876544a5636510a37855612628032140, (packedPaletteRows 15 0x5e800b1005808aa401d082a8217300b9400c90262213030980a3b2025810ea80))] [color 0x38760414a728974aa86750949567906a52b2556513138023140, exclude, exclude, color 0x7a620445b180b79b53382592376419738698556412175032140, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x271899aa8b40b74a63717946abb4a866b398035b5632821012340, (packedPaletteRows 14 0xb10058084a103d0226241310898815421060a0303016102302255012a20)) [(0x2486a03a4b59b31354a81ab647b974a3576807b95672121012340, (packedPaletteRows 14 0xb100580869804c901a4411110986044242a1091050982243200d8410c08))] [exclude, exclude, exclude, branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x855a76bc426969c01547b18959417a87984c1206132028650,
    color 0x049a518962718428149562598235790563953746121076340,
    color 0x325768b6725294142597a97850471688699b1103432043650,
    color 0x3176b75783245b7054bc81b94a91687958564803212021340,
    color 0x7599b28c3387457cab85194560c1487a3c8a1203542042390,
    color 0xc37892a68ab99a39ab76b2a76637580156567102321012340,
    color 0x7055437296645a7ac45898a14815ac9c6ab91206712821740,
    color 0x696b8259445a8c5b403681328695836975cb1402321012540,
    color 0x9784a318b24784657654021546856b8a28560731512021340,
    color 0x943672a4b38674b19b174864508176a872ab1203162082340,
    color 0xb9b7a29486157540578357a9448a769a488a1201962062150,
    color 0x95473766158239625394a9548074358438351601272827160,
    color 0x219678445379b84a81968297b0b523791b563406721021340], exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x258546ba3767a345036175886b71a14869678b9102423032450, exclude, exclude, color 0x328b23a895174571491576894ab87ab530b5769408321012340, exclude, color 0x24935a68a0948a690978a42879356a381535670110212523640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ab5b863254457092740615a2b634a11078648479a13632013750, (packedPaletteRows 9 0x5420b9805c500a2417108b8811320258212c08)) [(0x2ba56973854056a7968871092573851106874a6b4b13932013650, (packedPaletteRows 12 0x2e0016400b1005802ba405d082e820f408981253201d8208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9b657672a449634a6a9257bab74313857425b40010132532160, color 0x067a25351560974b36a9175549789b7420b938a211243043250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184a209629804a49a67976a4817a289b876503565633121012340, (packedPaletteRows 13 0x178048a103d0212441708478245c112e0493014b6405b081d8208c08)) [(0x084b3a7435965ba1b499870a4517a497960812565622135013240, (packedPaletteRows 13 0x114809a0845022e601522038843c211a0a0d04878223c090d9016c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74b6853524634a8105634b25a278b17358829a6100176327140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x95a817336740652579b069542868149437861b28a010372421350 (packedPaletteRows 11 0x4e402700938022a102d0206204f04848125308298210c08) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4b838a57a06726b89057b8aa946b0a245616565211247041230, exclude, color 0x385076a6957187294504526495868670192b964113432023750, exclude, color 0x367ab960a1449ab501925735a269246578b5797120363532410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x127b9538a8653b6a94b39086a1784a9a2908b4560405121612530 (packedPaletteRows 13 0x54803a08150222480f10848813c120e060d02436403b081d8216c08) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x3074ab59690844568270159b7651057b8658996113232b23410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa8344071945028ab78a93279ba54b976379509b55651312021340 (packedPaletteRows 15 0x5680071015804ac0145201e84054103940245012210d0846822140c1a048d014) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b6740339a5089a7746b8ab8698a57b9365a01565612321012340 (packedPaletteRows 11 0x16200b01174807a104502126009140488824421e060f024) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3462b49796a90175876085a26326754154ab95a1a712343032160 (packedPaletteRows 13 0x17900b98044882e281112008885c422e204f09018424c12220481014) [exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, color 0x09628a9b5a267684346580987419412857a597b120313531260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x295916a3760874735640873592a7495b563944a58410212321670 (packedPaletteRows 8 0xbc025502062117084a8245c112e0497014) [exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x950637a7a38497152865482461096489a5396175a010232123540,
    color 0x176a3472853a586493a454169708824a9a7657985602321012340,
    color 0x476526339a87098183547048126a645a874155299a10372152360,
    color 0x984267814a735a092943a798458a517a158727355603219021340,
    share 0x733028597b609815573b5968a4ab89652a3616ab8610424142390 (packedPaletteRows 0 0x0),
    color 0x478493618a59a6729a42a67485a18545697803986501212021340,
    color 0x244573867a90143a8640875361865a762587957690103231254a0,
    color 0x43a089614083452a763726a39835896698a455468710212521430,
    color 0xa97259a644083714396817036a278a5082a756585634121012430,
    color 0x7809432a5106796713a91786542a654857390a365642821012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1284 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 1284] treecertify1090_1284 (by decide +kernel)

private def treecertify1090_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1a273098385494a67578b4b67a318ab24ab564656503121012430, (packedPaletteRows 21 0x15420ba084c90164401140b88814412618050849828441226088b03026403b08256006a2094904a40a11816848)) [(0x25639b38654707b984a36718a34971387426b946a80212a012630, (packedPaletteRows 15 0x5e4016840b4105a022488022817110b8810c0c220496c80a6102aa02d480a8c0))] [exclude, exclude, reject 27, reject 27, color 0xa795308324bb971734a9b78358ba259a8b46565402121012430, exclude, exclude, reject 27, reject 27, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, reject 27, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, exclude, exclude, exclude, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude, reject 27, reject 27, exclude, exclude],
    shareMany (0x3624a90629ab179a48437089263ab56a8470b7485613512012430, (packedPaletteRows 16 0x3c405e021a840d40489104c4826209310218245aa01d4816940b48142241d0a0e848)) [(0xab96b46958633480184a32038a7973908745697b1511212026430, (packedPaletteRows 19 0x57002b20158402c0856022b004b480ba105d042e80893005940244096120503096405aa011480c902)), (0x829b5127a35130a96749b4a609b59b50ba2876455613124042130, (packedPaletteRows 20 0x8e0046802320118808c0846022300554807a105ca00e480d10238283b2029820eb0035403a300d120e848))] [exclude, exclude, exclude, exclude, exclude, color 0x2396319b7a1048568453983ba783ab829545b56012124042130, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x7184689b23594756a6526240839b5176455b79a013212018730, exclude, exclude, color 0x0ab16547a58624373652784b30a459705687ab3218123068140, exclude, color 0x894a6307968ab92a486274a09b340864757ba47111212026830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x5263483a68754891749608546a2b1543279b7b9011326025380,
    color 0x3189b87046a8a7597b64269b0504963827b9260213431213450,
    color 0x0a817768b6225b3835918b07994667904353449122165057120,
    color 0x3795a241a49069918a4a06565410583a698b6b6123232053140,
    color 0x74aa88b359294607624905a4bb9a206583a9513213131065240,
    color 0x459a539723b130758b7507846b792a94356ba9a012821412370,
    color 0x2104880a9353686a37086477a9976a2045b3956512421912380,
    color 0x7456539387b109268708647b2880246b359a8a9411327025310,
    color 0x92647088718b23b5690854654963945027a763b213431017280,
    color 0x24869847a07983a5867a056b9510952a3835756312127012340,
    color 0x768ab4736752590195360854659a1398b74b9a8211326027350,
    color 0x0a3845716971b5859626940b385680b4a374269211352032710,
    reject 0,
    reject 0,
    color 0x47a138675789960132490654892ab43a6768aa5211328027310,
    color 0x268165038359a591b9a8076487ab24673595a79411328026310,
    color 0x495627a3378b3485ab762b428680652b37b9256014151012340,
    color 0x562137ab685298018973076459ba059728b85a7311326026310,
    reject 28,
    color 0x59639a8523a3407589086476a520a496354b3b4812121012380,
    color 0x0237456978519803459889764a2768792530b56314621012340,
    color 0x21598656387806b25938067454799754287b9a4312321017360,
    color 0x073b4a9972a38704a45bb5982b29a6b53065356415121012340,
    color 0x576a308648548b9a56095b6b953726904882b9b213141013a50,
    color 0x7948a64b2370ba2a57078465b74380629568aa5312121014370,
    color 0x95b710683240452774b486a46b3267b85065978213131053240,
    color 0xa375b87726a0a36ab50864746b234096855439b812121012370,
    color 0x0b34a87724963a68ab8a5407282a60873b95656314121012340,
    color 0x07349278b4890a697a8a79bb259a253780a5856314121012340,
    color 0x0774389b34a498a5a9b79a470827a0935865b56215121012340,
    color 0x076b83925931945b3674670746925067baa8756412321012340,
    color 0x351b47974358670165a6892689098365475269a211432023410,
    color 0x5463307852b843894608546b7542689037a9b9a712121017350,
    color 0xa64b6383a560452973295904a89b908723a65b5214131016240,
    color 0x928a2756b841436536ba4587075b3b2856a8356014721012340,
    color 0x837b309b57808a199a3b59a1b549b7a380a786a124242024310,
    color 0x6219275b594b6137645492743998307456a6874011532032810,
    color 0x534761a658635a37647a94bba418439750ab795020282120361,
    color 0x5b7386421492b33942289baa87126485b08a797013159058430,
    color 0x9a23a72531580a38650768468b802b63a5ab856414621012340,
    color 0x83079483614a399a48a85707953062a87965a56214721012340],
    shareMany (0x184b77349ba62a976a29b0265847456a7615939a5601512021340, (packedPaletteRows 15 0x47002690114208a025c9002220f102a80a2320118406b0085101a48212050890)) [(0x01b5483a46279b08a7365726b548ba5356ab02896514a12012340, (packedPaletteRows 23 0xd081e821130099203c4422208510298601c211e0a13048a8183c0525900ec2096081ac0255008a20749012440d2052890)), (0x9582a04937b51758b37827248a39a1989725b4566b03214014530, (packedPaletteRows 15 0x4e20270047280b9105c4802221504866403308198214b0065401a8819204c890))] [reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 28, reject 28, exclude, exclude, exclude, exclude, exclude, color 0x09784a3b14a982637972b89a4a8b1867a035769431212021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a86990bb31708742465112968577375496804688a13232023410, (packedPaletteRows 19 0x2e4017100b802aa4055082a821540469404c50262413102b8605c242e1088c20b6083b012d6008a20)) [(0x04283a4b78a4b90639651278635b5659714809b21613712052430, (packedPaletteRows 18 0x2b200942089803ca0224815140a89054442a2093102b86014242e0884c8056025288112408902)), (0x2401a6b083160784b674278b126a93764958054aa513232873410, (packedPaletteRows 13 0x322058815c09258412c10958052a025441292094885a41252052884))] [reject 27, reject 27, exclude, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2a37590b387987287134495b251a8359b7b9846012414015320, reject 28, reject 28, exclude, exclude, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a87330882460b79179a696b78456297a38b0ba45412321012360, (packedPaletteRows 10 0x2f00554801a1055040e241311048245b200d4412904)) [(0x15983b6a2739a485384757a9614560287a3649a36402121012350, (packedPaletteRows 18 0x2f200b410b98044a02e2817120b88804412e205504876404b0825808cb00b5405a88192056884))] [reject 27, reject 27, exclude, color 0x5a784067812b58925a367594a196b5a7806941b122313036820, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, reject 28, color 0x43b51a349a869289b57583196b028b654a8a665101423023410, reject 28, exclude, reject 28, exclude, exclude, color 0x8a750269624374598525816548736981a46a741101932032950, color 0x794863a86599a1a738280744563905286aa2750012351612340, exclude, exclude, color 0x287330996a80a871ab4589b57456ba2930a7469512321012380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    shareMany (0xa7b4315b956086b249820943b65643960451784968132520231b0, (packedPaletteRows 16 0x7e0056802b2015820ac0856022b00958027a403d0806600310275803a8815240e902)) [(0x2487a1748b5089b4a18ab7045256430159a7895a6913232023140, (packedPaletteRows 11 0x1e011e500f240b9105c4806205509038425c092d220e902)), (0xa7b4318984b0a7b287a27a03945643094a81b94b6913282023170, (packedPaletteRows 15 0x2e022b004f48019800c4096090ac2056082b0115600aa2054902a4415208a902))] [reject 27, reject 27, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, reject 28, reject 28, exclude, color 0x546623b8397b71823879a56794208176949b814015213063250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    reject 27,
    reject 27,
    shareSome 0x08294a67b53b7441659179ba6335a28b495706955637121012430 (packedPaletteRows 15 0x4520128411410a9804c902a2405104a88114212e0904c80a61053012d5014a20) [exclude, exclude, exclude, reject 27, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, color 0x2545367184a76ba74365918b829724586069886101323024710, exclude, reject 27, exclude, color 0x0448966b9aa781273427ba4687649871a05a781331212029340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24351463b5468702b630ab5638965a08b192489a7512123084160, (packedPaletteRows 7 0x55012a1095044a8123b201d820ec04)) [(0x7a4b45a8296095b4376108376596a2860a1495a96b12323012470, (packedPaletteRows 9 0xf9007c203e022a8403410498044a01220510c0))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x597409725a48318661a7895b9528359670a638a032121612340, exclude, exclude, exclude, exclude, exclude, color 0x0552a86937a9874642703656958165a029a8494133217071830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b8a56b6a979747326482605a9456390a1b572790401312521360, (packedPaletteRows 18 0x2f80174807a105d042a440b14088881c4116205109038424414260911030880a4320218410c04)) [(0x2a3780339450b7175a96187a944569a762830b855642121012340, (packedPaletteRows 12 0xbc01350426809130088901c301a120d03096405b082d8216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    shareSome 0x1a67389b9355407823784928043a7a68519b74560601212421530 (packedPaletteRows 9 0x17880aa404d040e600d28069105c302e1213030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x2845169a4b450a889403685977b6b9615469ba6102323532180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareSome 0x059216825476914a849387062a475746a1b59ab7ba12353037120 (packedPaletteRows 9 0x18403c08060126500d240188134120e0611024) [reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x4b3802a6028b76a3a856b1257a396a458016575214341014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x455739a7268081656483786704a1a342018a75359a12326012540,
    color 0x8a1432a2965638979637871903a5a8424a5184565707129012630,
    reject 27,
    reject 27,
    color 0x749641832845837a6731a39065a392956714865a8702020152431,
    color 0x9857690263a65715a848157439348a278946043a7a02121412650,
    reject 27,
    reject 27,
    color 0x654732a4683907723a804763a5a863082156959a9611287051240,
    color 0x78a093756023748925423789566589481a6704a65613912021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1288 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 1288] treecertify1090_1288 (by decide +kernel)

private def treecertify1090_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x427b36153589027949b5481657a967859376278a8604321021340, (packedPaletteRows 20 0x4c0415021a6017280b92004501a240d10218485412260614c80a61052a0294806a20b4900a40a91804848)) [(0x29a7409a8369b13741546345676b74a31b79aa765602512012340, (packedPaletteRows 24 0x2c401600a290134209a041d0122501724008a04430221211084b8281b20218410c088580429015441094054904242212042848)), (0x2457b683a485014939378b375617b588a4b71b975602612012430, (packedPaletteRows 23 0x16200b00494201a0434c02a501322008a034421a20950c0a8484c0c260486c20a5805290294414940a4905242212054848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x386b440828939734173969ba4a2498b2787ab65017126012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283ba35417584970a5b3790b32a849b0764587b86411252028730, (packedPaletteRows 20 0xaa045cc006500710818604c24120a13030980a1b200d8114b006540329015211690264603224190a0c848)) [(0x71463b57a97b3640196a3203848a3190864574b85819212027630, (packedPaletteRows 22 0xb020f8087c0155201a5013220b8a05c482e2117104488154302a121508428182302156012a8054842a40991814848)), (0x29a84357b735a830957981084343ba70864577946b12162012530, (packedPaletteRows 17 0x58802c012d08128113404b94054902a1817090b84254142a088cc8066042a4099180c848))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x51469972793708834632649a8541075468b6840310212815730, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x2599843785b66b09b456307527890654786a874111242028630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a893b75297410b9875830b68ab25329057b86585614321012340, (packedPaletteRows 17 0x179004c2026020a9015420aa023c881a2047084b60413011d6006a80b5203a421d2054848)) [(0x42893075b93810684354a67a8a62572a65380a535614721012340, (packedPaletteRows 24 0xbc4026020a9013300b9404c902644170c068485c211e0492c80b6045b011d6016a40b4a03a422d2096902946012212d0916844)), (0x21893875a9b4b480579a307a4a52930a9278565a5614321012340, (packedPaletteRows 19 0x17002f080f420b9203c882e281110868811c212e0a17048b822432021810eb0035403a422d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a3b4a6872a38904945b4ba7294b9735a065856215121012340, exclude, color 0x34698475a140758656a8975a9b208a914689661123213023450, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07742a543a8a8b09b8939572b43928b1708595611432a012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0235987441ab9a03ab4737a946b479636a7901656521b21021340, (packedPaletteRows 21 0x119002a10150222600b28059202c882228111208884444122204f05086404308218110a8085105a48192050890)) [(0x827560a349179a4ba3b4671a65b4a7536b5701b56529321021340, (packedPaletteRows 22 0x238011a000c8046202304118108c0446009290054202a044c9002280310248481c211e0a13048a8122302195014902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4583701a379852a948a987582374729a139b365104a25023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb276a143369b706a58b978912646503a94817a289010342124360, (packedPaletteRows 22 0x2f200b820bc085e012f00454204a043c901644031027860442416060b02456404308158094b005540428815120a884)) [(0x2543ba86158980b3ba38996a52465037469187916010242124350, (packedPaletteRows 20 0x7c012d080e6015140a88454411e2043090b8185c09119014c2076023ac015500ea2074901a4121204e890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x651708433a86875b3759572465274b9086986a9120341214350, color 0xb58813462a4670376931036484b90658472a7a7152152082130, exclude, exclude, exclude, exclude, exclude, color 0xa243804b756057427976185586439b82608b565113627023410, exclude, exclude, exclude, color 0x0285137659847547b972a58465874b90316b2a9310392182350, exclude, color 0x971370635288026a6473587a24654897566292a011342549310, exclude, exclude, color 0x56b76a9350386392a7817969a320954783a8b7b120521821560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x174960a7a7284a59238565678b52338a957b0b986521631031420, (packedPaletteRows 20 0xc800e2007004f4083a0224900a4401140b88124302a1211048482223200d8416c0846025248292114902)) [(0x0148368592a64b03a5b745763b2782a7b4580b7a7613621012430, (packedPaletteRows 21 0x138809a400d08225009240a91034420a20930c058484c212a060ac2096044b01256006a2094904a42252090902))] [color 0x2461b73885457a36783b362a5364075648b8494101252021730, exclude, exclude, exclude, exclude, exclude, color 0x8b55046a927546b3474713941b1789b35a7289a102132038540, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28149875a9371a44b89123b7590354b897a7965103252023410, exclude, exclude, exclude, exclude, color 0x035492148b90348923567872baa3b478501b89a721731051420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2951479338a6380957368407a2b8a54076548a648a11252021630, (packedPaletteRows 19 0x5e022684134089a023cc01e280f108788134300e1217048b6104ac02d480ea20b4a04a48252112902)) [(0x2b4a713553b6830486719308b5456870865477b49a12162072130, (packedPaletteRows 16 0x2c012d202e8417408ba0254c02a5015240891034300e060ac0885201a480d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x783aba92a76837b1678330895b948a654742b94012162062130, exclude, color 0x65aa59427974603793306959386a06754882a48112172052130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21998a3575665078472368495a6b230749b86b410610321421350, (packedPaletteRows 15 0x16012f005330079404c902a2815120a88254408e1096c20960442c01d4416908)) [(0x715936b537b24075b86748955289609284b36461a010321421350, (packedPaletteRows 20 0x7c043e011f005742069804ca0264411050b8185308298112c0435805290214414940a4905242292094902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0977b12586a4043689567892676548b920a6428313521071430, exclude, exclude, color 0x2a74096698089378537494a4655387a1963687a110252126340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35b017a6870465b48653879527486b3a747a8ab210321421350, color 0x487503bab86738492a472a896b8a31706b3b556114262021340, exclude, color 0x2369104b087949b4235673a78274956380476a6812531071420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47996528685ab03b6a903958285748021b65a156ba14323032140, (packedPaletteRows 17 0xfc004d0026081e900f4207a024c902a280d090a82444112d8412c0896023a882d240e908)) [(0x072b954868a80743a69384979a6242691758a156a710323532140, (packedPaletteRows 21 0x17a000c0225081e8117300b9405c9012440b120588434240a1091048b6105b022d8088b00b49052422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a2749a87645793b163a9056795a2810a976556114323032140, color 0x869540a2a90681358996854a58242457607a547311321062380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3629ba68ab0b47341763157688456a73b9582059724131015240, (packedPaletteRows 16 0xc2056082b02158043a0414a00a4801140b89044421a1090c80660242a0254812a20)) [(0x467a50491b6803623247916748b98272837596057a35121085340, (packedPaletteRows 18 0x1310098089a4035020a8095300994044902a441710898485c12060616c8026104b022d4816a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4a297b395a108678136a684a97a69b586370b56237921012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x043776b26889a5785a56a17a37969a5810632651123b2032870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04779589623146083815781479a2549287560659ba36321012340, (packedPaletteRows 12 0x9a4025082a8115108984254122d9016c2076045aa0114816a20)) [(0x02439a587b163805965471b69871984589710456b823126042530, (packedPaletteRows 15 0x15200a811530039401c882a2813120a88454409d900cc20a6043aa0294814a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x174b3a273607a9a534a8531832b60a4b6746565526121012430, exclude, exclude, color 0x2b9a4513ab053a47946384592a159b965768b56306212021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a7689375b930a8613576b6214465043517898b25910452142360, (packedPaletteRows 15 0x17002a9015420aa04550126281312098811c301e1217050b8185c05215000a40)) [(0x725a059327504681138768b695465694387a1b629810342142350, (packedPaletteRows 11 0x56801f020f802a9801ca02a481710208225320258086a20))] [exclude, exclude, exclude, exclude, color 0x12ab7385720a7436585746a4653059a84294ab8320181412370, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x21396b9a8606a3b45aa8496465307418955b8b5810212421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x037b89a74614298a65485b02a9b3613a09b862ab5614132023140, (packedPaletteRows 12 0xbd001d201e500d22098813c301e120f08448243b021d8090a80)) [(0x06895b734b142b8972427508a9735135087b98a55614132023140, (packedPaletteRows 13 0x74806a1035021a8093300991054422e2049048b64043020d8096a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x02178b49a34a23b615768936abb64957a06a4a7823921061430, exclude, color 0x06583a7481259825276a9a9386137950689a656414132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17b8a96a34503b328456598a489b727386a90b935641621021340, (packedPaletteRows 11 0xe2007004f4807a1015012660112802822340c098416c04)) [(0x278876a314903ba6b5215867b3a725b28a74049b9a43521051430, (packedPaletteRows 14 0xb100f4806980449022440d10868823440aa0602c80661043021d500ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x5a0346268b38a7b3489874645681673ba0a9367102712912340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24659473b7405689a5610647638a779a053488a5b712132012560, (packedPaletteRows 13 0x58802c011d2012811330098904c42262055030180a5b200d8112c04)) [(0x2b953761854857096480a7424379b70346198a4596112320235b0, (packedPaletteRows 9 0x17c00ba4035082248151028824340c1e0490c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x37862563946084a880a75176950a475126a535b211243043280, exclude, color 0x2a950a65b81b59a374839064926862145bb78a8011323632590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x298167839b6805a149b038a7ba396406a27817545645125012430, (packedPaletteRows 14 0xb80059002c045508268087280a91034481a20470c0484244122d9010c08)) [(0x127b4026598a97345970825a791a892a840178a55633415012430, (packedPaletteRows 13 0xd4802a0424c01a5017220686034241a1093014b6405b082d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3675487791460ba9542025968539790a3457bb652a11232063410, (packedPaletteRows 11 0x5e009a810d404a910544812204f0901824540c2d8416c08)) [(0x2345437a70a68578a418047b6589417b0835a965b912132062140, (packedPaletteRows 6 0xb00474803a101d02158116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x248b9b37645b3a4174a955a698153a709ba9560012132532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x29547817508a5434a79a0372b98131740a6896a85636212021430 (packedPaletteRows 14 0x2f01134803a105d0206809128078843c40a2121704816402b0815810ac04) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1973206b5844783638597097a1a47858930656a55624121012340 (packedPaletteRows 10 0x2f10134803a104d022e5005108b8605c242e1091014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x349870b1a84a7543297380268585665a17049b465613212021430, (packedPaletteRows 11 0x5e009a808f30099404c902a280f108788154142a090d024)) [(0x2a68137769b079439b638b4867465307a18498a95910212421360, (packedPaletteRows 8 0x2c1016042a90154203a0204902e0a17014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x037689aa37198b1424712876ba95647a3908554b6b10232823410 (packedPaletteRows 11 0x6801700474084a024c90222109104888154302a1213050) [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x2b9308640437b472517687ab68857b3a90a7168134521051340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x649485aa508b94b95232a63437a41128b35a95367010216326540 (packedPaletteRows 13 0x17820ba1044c026500124088904442062091102a86004112e0603024) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x396446757a998016254a88247673894a063857150a10232123540,
    color 0x2389a8492477463531659173086a729978a464565605121012430,
    color 0x2794326758a085a68a537592146546348179a469a010382142350,
    color 0x254907a16388069492a737566a98374869250a155831721021430,
    color 0x3a05278589783451564462a7a48197049a63192a6910732132580,
    color 0x425a743815948393a76367582739aa985672018a6501621021430,
    color 0xa38046576273143a2797259858976954830616930410842125370,
    color 0x95634397821984a847654a79472a672895a301658a01321025340,
    color 0x7932987a3087a913457a16389a385208654976545645121012430,
    color 0x7908a16453049a97364547684a57283a59720a166521821021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1296 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 1296] treecertify1090_1296 (by decide +kernel)

private def treecertify1090_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3892107a783ba0849b454ab6796a49b963a181565621237023140, (packedPaletteRows 15 0x5e080f010f4808a0845020a4401110088224241a091702415402288152056848)) [(0x369210844756a075b84b749865ba7349a73161565621235023140, (packedPaletteRows 24 0x3e005e021a8115240291054500222171080882543026109505098223c0c220492c80960442c0055016a2084a042422120568c0)), (0x2a974b3868490157a4768697429a74838a1651565601232023140, (packedPaletteRows 21 0x17900aa081d012e6001140b8885c422e209710238424c12220616c80b6045aa0054816a2034842a40ad1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5379a4b36018748242485977659a4867b99a568101262025b10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5314057a21860519468a634b529b4a9a85203697812823063140, (packedPaletteRows 23 0x5e802f2017880bc012d022680952806824341122061301436403b041d810eb004520524415210a90274603a241d0a0e848)) [(0x01693a47327867a854678304252b851856a095a3b512414013670, (packedPaletteRows 18 0x27401330099404c90264415110a88434300e108f03066404b0209501294094844a40a5180e848)), (0x317b6845a268980a15769023484a9130864757b920132124b6730, (packedPaletteRows 19 0x1e802a901528099205c8822210110478814c302a121508498222b2015810ab0044812a3025120a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x285163087a4b42b5458ba36ab6486a527493657012173013280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7599a056518367a7268b3093b68907648548784113212b25730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2534705567163b18a8a9302896b4086457b7898113262027530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75914387923820541466705985a1603694758a65ba12832063410, (packedPaletteRows 21 0xf8807c043e00a65007108a88114142d9012c08b6025ac02d5016a40b4a05a422d2096902b4605a212d0916844)) [(0x0a25893b7b84147098349a582a57b37b82650b966514321012340, (packedPaletteRows 15 0x3d202a808b3005920144226208f0903842332019810ec046540324091090c844)), (0x0a25b9733a6418a078747a5b245867382b560b956514321012340, (packedPaletteRows 18 0x2a811540499802c8826281311098844c412e2049050264032c021480e90864814230291088848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x253183057562b97846649328796447b958968a9012173013520, color 0x5837860b37b66375a5b589046501798b364939a121212028350, exclude, exclude, exclude, color 0x03a2798538b9ab46a965761b758673a25075a5b121639023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa35730228a60184989675968a2694837b0b597b127631013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b09634a8317a94b788470b699a57830876a1655011232623140, (packedPaletteRows 16 0x2c1016042a90114104a0404902e440d108b812432015810aa8055101a4215204a890)) [(0x2798ab3441356187a8907459a294875359a781565601232023140, (packedPaletteRows 20 0xbc805cc022500d240b8a004442e2117104b88124301a0a0d048b6405b042d8114b00b5405a880d2116890)), (0xa780963487b14796b282b904879437b3089651655011232623140, (packedPaletteRows 21 0x15c00ad0056402b1015820ac0856022b004f40409205c881a220d10838425c09159008c0855402a882d220a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb15833ab594a950267120748b5465048937a1a287812392014350, (packedPaletteRows 18 0x2f80178806c105e012f00512406910340c1a0492c80658032a00d440c9106482324099120c884)) [(0x2739439b46b10568a861a80792b6880953ab65ba6511232023410, (packedPaletteRows 15 0x3f0012900f4087a024ca026440710848602421298208b0045103a411d204e890)), (0x95827348134ab9087a6a07b56289602376a984656511235023410, (packedPaletteRows 20 0x9c804e20270213802aa080ca02e481511038845c30061217044b6405b0111600ea80b5105a44112096884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x256149ab37b5a4948639617b377043652aa9565011729023410, exclude, exclude, exclude, color 0x97630386a47b609579a804b764560497358128b112352154360, color 0x317848a5a377562a56205469746564b3186b3b20128120143a0, exclude, exclude, color 0xa3b781315a498276428675987b935ab780b6759044212021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0264983a9a78b704a4568457784ba325768901565711321026340, (packedPaletteRows 19 0x4d200a811724088814c30261207084b822540c0e0494c8066045b010d6016a80b5105a42152054884)) [(0x08a35ab462589604417165787628524769850b875733121012430, (packedPaletteRows 18 0x2a600728099204c502a2215108288254409e0914c8096042301256012a2094845a41252052884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x379148a5a37895141238695a7202864759679a6201453023410, exclude, exclude, exclude, color 0x045a8b77258930419b495b827b45829750a396531a821012340, exclude, color 0x8645906524903781385672a73969a47250748a7312521016430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3945a859a5b10438623293046a48ab9086745b647b11282025130, (packedPaletteRows 14 0xf01134809a020c901a44150c076083b021d6014a4075103a4415210a902)) [(0x854461359b779304a71309452b65798087546b262a12182086130, (packedPaletteRows 16 0x8c105e008e820d408994054882e204709078281c0c2a0488c08b5804a902d2806908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x213b7586857693a39a8059342a491875465879b016212021730, color 0x697534b35470832a872a307415b90876458b542112162065830, color 0x273589b45786a03a56048b2178690685479ba6a311212027530, color 0x8a5393757408672626408396a89106874597514411212025730, exclude, exclude, exclude, color 0x750a22b33b09aa854320981b98a707854695b86113172972530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa59138277486450a98608574b679820a193563744513124062380, (packedPaletteRows 22 0x2b4015900ac1056022b004b4805a04150106441710828425c1226060cc08b6025ac02d4816a20b4a012422d2096902)) [(0x96bb61348432087aa89085644598b32a0b4675a97412321061380, (packedPaletteRows 14 0x2708138046a045cc02a4403102286014122a060702456043a881d2814902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9526543378130a978a0685487a56034867a694a211421962350, exclude, color 0x05884364b767b021256577628a35798460ab7ba214131053420, color 0xa17865438503452a067849428773409285491b8613521021360, exclude, color 0x810997464336926556874742a8329584704a1a5013521821360, color 0x089716543860593456428b25844a37895065974212731031920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a7248b68a047b4680497ba2973aa730b6921565611238023140, (packedPaletteRows 12 0xbc1035201e4409108a8823424220a11030b6045ac009440a902)) [(0x23847b405687989a68695a02a943503a9b6871566011232523140, (packedPaletteRows 18 0x2f20074800a025cc012500924049103c502e2215108b8812c211e0916c1086043ac01d4408910)), (0xb875642936208764b154086998b3420369587a987a11231053240, (packedPaletteRows 15 0x5e402f0217804bc014d0212600b220a8814c120a048ac1076041b01114406908))] [exclude, color 0x430b85028a0689528941b567a634a937406741b217231563280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a463955780a8852074bab8365a380b24612464211637023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09238b681396b70479a4ab1786a472927a963b051634121052340, (packedPaletteRows 13 0x114809a085cc00e44151082842341209900ac1056042b0115480aa20)) [(0x06bb5368a3797402712a8714654358b29a768b051624131053240, (packedPaletteRows 19 0x260222900d4082a025cc022501324098a054440e20930c098284c122a0616c8086084b01295008a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a70a9739547284684948b0a56b596a6820a92655032131613240, (packedPaletteRows 18 0x70403810bc041d20128213140b8844c409e180f05078243c111d900ec1076045aa0094816a20)) [(0x27a8917649a06345a76930578231689581746456b803212521430, (packedPaletteRows 14 0x1e81112800920448826221303058124c05119014c10160422a02d4812a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x15493ab242587784b5074a18734ba850b626560032131a13240, color 0x6a3507819a7064328b427658a578196570b98ab135212021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2866b08ba4250961135345782949b98156ab0a547912313038620, (packedPaletteRows 14 0x2e901140869104c412a204b0c0b8484c2112090ec8076023aa01d480ea20)) [(0x2a496b557933089485409586724651370a6947a46813212021350, (packedPaletteRows 16 0xaa085502068097300b8a05c442e208f102184244092d9016c10b6023aa02d480ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8a650864b937559492468014393095148aba41b212136036520, color 0x253507ab386b2864706a54b675b4a87051a7549112123037860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b4685253968374317167589276b74826950a9bb734121012430, (packedPaletteRows 13 0x1840ac01152016811130088844440a99004c08a60252a021480ca20)) [(0x73b948b48a506a2321316758a275b6a87b450b5a5934121017430, (packedPaletteRows 17 0xfa000c203e008e811130099404c902644011408884344122204d0842812130221500ca40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x08579a147383b097294b8752b954a752b0a9b65314521021340, exclude, color 0xa95407412b20687b5265737b697b54a36096163123431051420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a8b07456a947b86a47b8617258a27863ba069a5634121012340, (packedPaletteRows 10 0xa809124028824c300a109305098244c1109810aa80)) [(0x01247b938baa378167a8691b69a2b237869a09ba5643621012340, (packedPaletteRows 13 0x17300494024881e221710428423c0c09900ac1056042b0115500aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2a368aa4699435b863b952a5ba41578690796b8104812021430, color 0x023ba615a79a368471b655ab7223756ba071b86443521021340, color 0x3b9546822a586b0a956b3516787201b698678a9102313831250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793504826a4a0b6141b6a785687b435879260b128a21531053240, (packedPaletteRows 15 0x4f001f080f8022a404d0426811524038821c212a091504448181b202d8206c08)) [(0x07b58373a8992a064a83b276276a414967850b696912143043120, (packedPaletteRows 16 0xaa082cc016500b24088840c4122204308498284c122a061501456402b04158108c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x27503778b4496856105692785697456098a649b312132013470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2850a34ba957b448a94a76023749569b01a581655011232623140, (packedPaletteRows 16 0xbc4045200e8117280a88434412a204f0c0b8484c141a089303068122b041d8116c04)) [(0x2b4903a873b4896a7a8974525974a35a917801657011232823140, (packedPaletteRows 11 0x5f002e820b408ba0204c01a4401140a848340c1a048ac04))] [exclude, exclude, exclude, color 0x0a959a1840271b8751ab42684a326857a0653b8432121075340, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x20484377aa50989a4685a9425986737986150165b011232623140 (packedPaletteRows 14 0x1e9007404a920448812210f090384234142a091504468185b0411810ec04) [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x216b7943658a949847502548176508397187930013232521640, exclude, color 0x7a595a3720976827035841994b64205a17b614b116323025690, color 0x045327794760863468a17856a91a846350a9698211532052470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x349ba78315496a2548204b796a578917350b61650701232623140 (packedPaletteRows 15 0x1e021290114104a043ca016481111098825440a6108b05088184405219012c08) [color 0x02a934716281917945b7806b836480672379b56134525023140, exclude, color 0x06924b5617809a87798468496532857690b9856134321012340, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x259473a514a78a8487964525973ba819706150b301232823140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17028473a9459a07985a5b984147538ba52702656032131813240 (packedPaletteRows 9 0xf4104a044c88222091102b8425c112a0613024) [reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x382b14462509b69748a09737a9549728b557806102313531240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x187b38954b227806b94a0978b1645027b39654569632131013280 (packedPaletteRows 10 0x2b020b480aa082ca01e4415110a84854142a0615014) [exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0235579985663a0441716758a294776a2395089aba43121012340 (packedPaletteRows 7 0x15201e808922058842c40a6120d048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2893a0b4707a8b798647189bba294386792a01565614321021340 (packedPaletteRows 12 0x2c105e02228109280a8881c412a204d090384234141a0607024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x798520446210869a349935684a5a487628791505a711323032140,
    color 0x457894067310148a2a5a29645889a367a59601655031232623140,
    color 0x9a8079665133690828a42089576540381a75657aa413212721390,
    color 0x923609428458097a54765738735a647a29560a566a13121012430,
    color 0x5824435a6488a7056026879439a629037245a7596712131013580,
    color 0xa993827563483a18a4156879247a67a8529603796504121012340,
    color 0x349a473677185352429514a8687a4138950a7a588600202129341,
    color 0x42a3639745184a87918a567494672265380a96587a01321026340,
    color 0x840364a7159786a8465049a737a94913a80621657021235923140,
    color 0xa93088763085a49a74187a957459253a697201656524321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1312 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 1312] treecertify1090_1312 (by decide +kernel)

private def treecertify1090_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x187b8204a43920657651737685a49b63a7618a9b5642315012340, (packedPaletteRows 16 0xbd0056008aa0114808a0424a02e481722028841440820a01044561052c00d5012902)) [(0x07a9b3724a2634a9bb941a8b670315b2904566455631127012430, (packedPaletteRows 18 0xea00f4208a084ca0222211090a842441422061702486804320218410b0055402a881d240a902)), (0x125470368628b937578b54895461b79a3278639b5640121012340, (packedPaletteRows 19 0x15022a808d280992004502a20930c0a8424c111e0615024a6805320298414b00a54052880d2414902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0395748943b124b8872810795a2574350b9b765112538023410, exclude, exclude, exclude, exclude, color 0x6a9283936708548519634716275428957447a54110256023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59317340b4a90656275125768479ba4a16b798b9ba10232423150, (packedPaletteRows 20 0x6c102e0223004d4209a0804900e2107104888124212a0895024868043080d8110b0085104248212108902)) [(0xb8667240a3a2085127965b38647a914419b78a389810213473260, (packedPaletteRows 18 0x2f4017900bc105e022f00474805a0845021a500124028822c2412108b03056102b02154408902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53a2893867945061294a7236595a4156788b7b7120413013820, color 0x1742037a898b65a9274b951856b4502a7bb8646023141513790, exclude, exclude, exclude, exclude, exclude, color 0x3675240949807585162b5879a834238764b9778110231463250, color 0x8a59747a5b4085246296847496b7718965b696b110212023540, color 0x2647851a1a5487364a769854928738762a91356030521021340, color 0xb23648759646707ba0427857a8343a9b54846a9121132013670, exclude, exclude, color 0x674730a390852984689467ab8a7431a4674b99a110232623180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3247b6a59ab305a344739881427ab9671a7956115620962012340, (packedPaletteRows 14 0x22820f280491004501a2417108884844142e0910c80460442a0214816a20)) [(0x162378ba457204573ab346b549a17a45b9a2b6525630161012340, (packedPaletteRows 18 0x22a00d4806a044d012260011408890444422211110498224c09219010c20260442a021480ea20)), (0x1346797083ba258a779823ba859148953a249b550620141514230, (packedPaletteRows 13 0x7410698034a01a480d220b888143022108f030781223200d5012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa57938b93a604817b37579268814a9b9685a646120312052370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8249b68272ba30849416791a087bb9507a468a7b5639161012430, (packedPaletteRows 14 0x2300454102a0415010e480922038601c142e090ac8056102aa02d480aa20)) [(0x2399bb467a5403a5b6473916a9724b6a176958735610252021340, (packedPaletteRows 17 0x118023a401d011e5001140b8905c442e2091102184824122a048ac80861042a0214810a20)), (0xb2a380b4834b5473a198a7a3879579b97a28b4656520121012430, (packedPaletteRows 13 0x3820bc012c900e440114098822c3026108b04858220c0c1d4812a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9258a6495309681a437830279ab5069b4872b56431162012430, exclude, exclude, exclude, color 0x2881392634b05718b9793a1687595b894247bb9160253053210, exclude, color 0x1386739250795698743a5983176828674554865420121012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31982035a4817a4b945a2a43576b498978512b875610293023140, (packedPaletteRows 13 0xf8403c0135021e481122008a034421e181508468244c092d810ea80)) [(0x01b8a374a7437519b42925096b6935496b105b265613a72023140, (packedPaletteRows 16 0x8d004d01226011280892044880e2055090a84214141e090f0444818232021810aa40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x376589b273a807a5a54684b371928ba82b456b4021126016530, exclude, color 0x23783b9689490a731675763a923578254b45656041126012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05179433476724854680869a836968510789756213152023140, color 0x756a0684395b875641738455237a38472686aa4210121023650, color 0x286434835071694578a5742957a8739a58a9756110232023140, color 0x0973887b1149b62643704299b3a7613907a2956418862023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a4315837150769846387695a792a8b97825a595640321021340, (packedPaletteRows 17 0x58208a0835021a808928099100c442e208310238425c112e0482c8086105b022d5016a20)) [(0x1433806a7286973a7b43ba84618b25a29ba866a95640121012340, (packedPaletteRows 13 0xf4804a044c900a20930c078483c21260a1304856402b0815500aa20)), (0x7a6138453b946722439b0537865927397254a456b201126015430, (packedPaletteRows 20 0xae003e081f0051500aa4055042a8111300191044482221111048881343026088cc8086104302215010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a94634a8519083423965475a76493862a63778110521026340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3778065413aa1524a25186756a788436759a865140232023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16270879249b496378baa456b197a45b823a73565630121012340, (packedPaletteRows 9 0xd4206a043501124801140b8825424220604c08)) [(0x832b2745736960798a939a05381958b08a2454565641126012430, (packedPaletteRows 12 0x8c013d200e8117300b94014421e120f08468283b402d9004c08)), (0x1468097432a59473ba85b3a7517a5262984a75766530121012430, (packedPaletteRows 14 0x1284174102a0244a0224801140b8884c30260a13048b8185b40099016c08))] [exclude, exclude, exclude, color 0x2647035445b318b797b81964597285827aa9656310326012340, exclude, color 0x264b302447598793a959a7b54197b43a2b75656031125012340, exclude, exclude, exclude, exclude, exclude, color 0x2387b75845b09431a944a9782974ab5183ab563110232025140, exclude, exclude, exclude, color 0x59ab30434510195a443798689ba4216875a7b7b120253823140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x789ba69ab04367a484b92878a64b1928ab23756310167012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x369a2785b5480479b5364b9281781b617365882a5610362012340, (packedPaletteRows 12 0x3c4015402a501322008a05c302e108903098122320298412c08)) [(0x39a408272753ab91476561a47b75b96b63a588265610352012340, (packedPaletteRows 14 0x2780078209a104d0426808930008a014242e109504818124340118414c08)), (0x487a089b2356b7835b4a7a2b619b65a6137581265610352012340, (packedPaletteRows 17 0x9c004c8026201301054808a0845022a500722008a04c122e088f03068124b401d840ec08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3921205787366b654b88497487b5769583a9356041152012340, exclude, exclude, exclude, exclude, color 0x142875b3a940a894753a3957179a85879a5b465230121012430, color 0x032468b571a874a8b64740ba247bb5a60329365131682021340, color 0x12a89677842489653b495a8a472638a67997356032161012340, color 0x0328a46439a2864a95608429685a713508a8965119532023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x127a0238758394a3987a596371b8a959478654656540121012430, (packedPaletteRows 13 0x178082a4015020a808722008a05c42261091050b8245b402d840ec08)) [(0x248b07939230856136ab7a6598a9587872b456545641126012430, (packedPaletteRows 15 0x1602128417240191004442a210110438603c2422108705038243c0c0d8416c08))] [exclude, exclude, exclude, color 0x43ab0297a257a4bb89575398a21763ba8995889130125012430, exclude, color 0x8751643934362597b85480673569b828762a7b9021154014230, exclude, exclude, exclude, exclude, exclude, color 0x2a36789b746b0a79ba484a192389b1953876551140232023740, exclude, exclude, exclude, color 0x05376424237b96894a70583248ba96870589765112163032140, exclude, exclude, exclude, color 0x837a22a05b9471b969637a5a29b3147b6a64556430125012430, exclude, exclude, color 0x275719a95048368a6746752b6189185b79a8b65330212021430, exclude, exclude, color 0x736a93525034564b71b5783b4819814679a2b49010642721630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x032926b79449a768471aab930618ab37402b96545631126012430, (packedPaletteRows 10 0x2f1007420b9404488222405108a848440c220484c08)) [(0x172893a7b903a743947858a3b1b8a2929b86a4656540121012430, (packedPaletteRows 16 0xac405e0216820f4087a0244900e440114098884c4096120508458282c0c099014c08)), (0x14b802327698a4ba4856b67831763a52a54675786530121012430, (packedPaletteRows 13 0x13840ac104c9002281711098604c141e0913044a8184b20258412c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x237a578a3905a41348786397a69823258645656041127012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a06488369a763959847125a48747365838767110252024390, color 0x2a8349a083479387aa638927136a57816446565190212021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39426478782a01396a7315162378b3881a45929b5650457012430, (packedPaletteRows 14 0x2b0413480aa104d0422808d300491004501a240d10868823440ae0915030)) [(0x173904382754a379b48b56895641b7868295395a5620121012340, (packedPaletteRows 13 0x158404a103d041a8087280a92004502e21150c0884854142a090d044))] [color 0x274107428953a463bb98632b695658694795a5613017b012430, exclude, exclude, exclude, exclude, color 0x3798093aa84a4387824752975636b9b45945656110212021430, exclude, exclude, exclude, exclude, exclude, color 0x658a764783614985294758a73a9337140845a9301221502a460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3879362750896a7194a9a2375a8318795624556450162012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0378254962731958a94a8509475a837a67408b4647132a1013250, (packedPaletteRows 12 0x6c405e00aa8085300694014480a209710268603424060a13024)) [(0x1a4592732749048a387b7b859468945b258793965630121012340, (packedPaletteRows 8 0xaa4055041a811540408a05c211a0917044)), (0x83a44381175690768b290679b52b7517b035665b5612239023410, (packedPaletteRows 16 0x8d004e102301118024a801d022a6015280a92054881228091204882244086120f024))] [exclude, color 0x36740246275318a94977a959a2568a3675a9856410321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa753150b4608a933294a25674869a8584356b9b4b6102128213a0, (packedPaletteRows 9 0xf5003a1035021e808124059100c42062091084)) [(0x753504616443ba8b2387285a141a487873b91ab99810272025340, (packedPaletteRows 10 0x2e840b4085a021ca0022817120686034241a1097030)), (0x25637a30350896497b85b9865215a97481736a948410212721350, (packedPaletteRows 7 0x368012808f11078815c242e0a09024))] [exclude, exclude, color 0x6a988b97367a342963a4805671a7683178734b4012214021360, color 0x76365b91285704a35988a356128a972386497b8110325062910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9bba045069536534925178a52764a63b7217b34710261a21950, exclude, exclude, color 0x6b529b736730641a79437aba74594605835ba90021142312670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa78307371458ab92b963b69837913671b8a644656540212021430, (packedPaletteRows 14 0xb0413808ac013d0116481122008a00c4116181709058282c12160885030)) [(0x874bb8349509a4623a75647159a26979538261565610321021340, (packedPaletteRows 15 0x46102304118088c013d200a840f40439402488022817120b88854422e2097102)), (0x2359977463074b8a39b4b73a928ba6314ab674656510212021430, (packedPaletteRows 12 0xac1046022e821140859402c9016440114088844c41262043084))] [color 0x25344796a5039815483795b4269ba77645ba9ab110262026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17339ba0ab7494a53a957318739524b5975ba65420121012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x39748028a8625516944695a469787914aa3782a76510312012340,
    shareMany (0x3b7a17246985b04357564a93262a39862849749b5610175012430, (packedPaletteRows 11 0x5f000f1017408ba024ca02a4801140788444411a1091048)) [(0x2387a07958463a94373a8458a69b72542658756a6510121012430, (packedPaletteRows 16 0x2c405e022ea0174803a0425012e6017280b92004502e2097102b8605c212a0915044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x8213a0946a47258799384549856a725a4a3876725610319012340,
    color 0x3a56187945a7907542968141086568304638778a9412235023710,
    color 0x427a102536534379838694a897791a58967a59a75610452012430,
    color 0x14634027a9378794a93a56a956377823558645a96520121012430,
    color 0x4315208a9948a34768a965769427648783a5296165102a1021340,
    color 0x3742740189365076854aa054678a9340697a15169612235a23140,
    color 0x03283a46a61949a08578499a75362893676842a46511525021430,
    color 0x23a9672a89744038a1398478935aa853942655466501127012430,
    color 0x28197a48593603a947654347586246539718aa866510212021340,
    color 0x2a5937483a84807a54971337981826379264a6455601125012430,
    color 0x03286a4943a1217587845907469456a713605a986518632023140,
    color 0x48795328396a1641a43529a756a85977165896275600312012340,
    color 0x64255108987403a75453289a67396a4834196a727a10137962150,
    color 0x137805899a42365745a32a4791629a8862379a975640161012340,
    color 0x83a4710a340796562975214638a569895874349356102528217a0,
    color 0x13739272460698594a73a953718a56326794558a6540121012430,
    color 0x071962939a4874a838354a4a5207a184607912575638162012340,
    color 0x964a0157a548683a18239627394a38978465137954102120276a0,
    color 0x163204798796a9834735465361983a54825795a86520171012430,
    color 0x6a244038934101758792879a657581939a748587a912236063410,
    color 0x4896019435857a4795232a76946a78353672aa253710681021540,
    color 0x19738a42a50a43894587a847618749563597a3565620121012340,
    color 0x68a904177245374a825369458a9793a6557296858a10231031240,
    color 0x367a02732984879a343a15521748546648159a899410162062370,
    color 0x257a046853a9984a7453a958676732548723686939101210124a0,
    color 0x82977943283a6a51a94546297865789350786a365601152012340,
    color 0x654a5710450869372396273648369479a875489aa410212821560,
    color 0x74492a82950874616a89a87395975632654a75a86530121012430,
    color 0x2102964975879a6154a3957a4668a45a653197a85630312012340,
    color 0x38046a4385a94378147517968a679257582639575620121012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2068 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2068] treecertify1090_2068 (by decide +kernel)

private def treecertify1090_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7a00a16788941349a2b74b43027946569270a53a9b21163236140, (packedPaletteRows 16 0x8c402e00a29015420aa045c4422181109068425c142e028ac80560842c015500a890)) [(0x3a995280a8a3607545687145376a48b674280b797621123413950, (packedPaletteRows 17 0x78022a8055022a809328009204c880a240d10488480340259016c1055404244212056890)), (0x045a7732438ab18b9b769829047a61898a70b2965641312012340, (packedPaletteRows 15 0x568012840d408394054901e210f1023842440c15a00ac8056081ac02d5004890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x213a57086472929b874a3945a7b9b39b38b8256041a17013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x306984708514b979582a49753456685270572ab121363236140, exclude, exclude, exclude, color 0x9530403875076442a7678315976a245680a598a121123923470, exclude, exclude, color 0x0762742a28a3980489735b67a1684897a0a9656331515012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x820a567911639903578ba35089b9a870654875ab4b21162726130, (packedPaletteRows 16 0x8d0046008a8417408a94054901a211704898221c0c11a006c80460422c0112108902)) [(0xa8b27645993751b2a74ab397b6451a9028675b935601613013240, (packedPaletteRows 18 0x238005a00ac0145202284074108a0434c00a50052206884044126108904836405b02116010a80)), (0x0739a24a8a782865416594975a65437350698b965612231013240, (packedPaletteRows 15 0x5e0086840f40499405c40aa18070848824240c2da006c80b60422c01d5016908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x473a60914b87b8366a3765428b693089a797a8a102421921360, exclude, exclude, exclude, exclude, color 0x7928b631158339426579763b348606547848aa9201152078130, color 0x62841735835758494637945b49869601787b6a9102123023140, color 0x385496a7683137b754243587b98506548757994101262026130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29564aab38140694b64529a381b5065478659ba831212018630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x027981534a57563744ba9690a3b3a8278a3048463912121028750, (packedPaletteRows 17 0x178084a10350426500b24018905c42160a0b0486818340529810ab0065205a50152116902)) [(0x087a3256b7493840b4b87b38791953a9a48506495621152012430, (packedPaletteRows 15 0x56800aa0114089a0254c01e501522028811c301e1093044b80a3b022d6014902)), (0x0971835a4a372650885324873a734895b947064bb921192014580, (packedPaletteRows 11 0x4d2026841528038821c40aa180b084a680329019280a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x427150b6b9a08936a389a7b3987a74a8b062556831142042130, exclude, color 0x045b8631a6775997a5724036389219053654739812194026580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b5501a09a71075684228475698b6347346809464621132a83150, (packedPaletteRows 14 0x270057500ba405d080a8217404591054242a108ac0895803a44292114902)) [(0x37ba9941229407558ba1840769b5a34437a858ab6712231083290, (packedPaletteRows 16 0x5a103d022a480b22098a04c422e0901044181833402d820ac0865800244192108902)), (0x51008738b8346904ba139a6b7827654954ab0ba9ab12253723180, (packedPaletteRows 13 0x94201a0234901e240f10478814c211a088903046083302192206902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x79a8b2863375655b9a529b813574680973a6bb9021172013650, exclude, exclude, exclude, exclude, exclude, color 0x396875122a4694456843857a94381873067a958012215063240, exclude, exclude, exclude, exclude, color 0x02343985a580a764754286b6a5b486a470b8646121132073150, color 0x835b02ab908668a9269485bba63454837049a94121132053160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9641aa393b27076b9473680b75327395ab50a4952621142045130, (packedPaletteRows 18 0x2302155006a4035041a810d40419800ca02a24111108848441422061101486402302215010a40)) [(0x06539846273593a06a285167382974a98487a505b821142014530, (packedPaletteRows 15 0x35081a810d4043910544826180908478244c112a0616c80b60853021d5014a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08543a112765983aa398986730537296987a764261125052130, color 0x78496085a6443058b9742036918826057294365121753132780, exclude, exclude, color 0x7196309256840338578043792983b10584764a2561212716530, exclude, color 0x0145378972b9a3283b483950a83a51a90827b56721514014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0839a7a42618396845b76684057346515b70aa49b712213031280, (packedPaletteRows 10 0x1ea0114208a0414a016440b12078813405295014a40)) [(0x0a41886bb526395047849537498645629587067a9621123032140, (packedPaletteRows 19 0x57002f1015480aa1055042a811540419800ca01e440f12088815c302e121708458181b04295012a40)), (0x75015892267893764639b34851a7465a1458bb8a0912263431270, (packedPaletteRows 13 0x178025a1055012224130c0a8424c14260913044a6400304295016a40))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b41774263a693a47a5b9063b8489525ba456a8021126092130, color 0x4155697637927068728590246a8106845798480321313419520, exclude, color 0x7046570531a0b7b9733965ba245628649096aab121343294170, exclude, color 0x936402b8a977a4b814104738945667819a739a8212163063240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19bba853a72503729378958341243786a4b59456790212101ba30, (packedPaletteRows 14 0x26810d404b98044412220550c06842041116060d0146640230219500ca40)) [(0x72658931138632487a796ba5948495a0574686544901172025130, (packedPaletteRows 18 0x1f01054202a081c902a441512098824c40ae1207050382404112e0617014b64023020d5016a40))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x723144869a5063989b7a86b53297a872b945658301126012a30, exclude, color 0x794b3b0a817045835420386697a30584674a756151212827430, exclude, exclude, color 0x78b9425250546893ba2793816437568794a8964301162012530, exclude, exclude, exclude, exclude, exclude, color 0x2a9647b94047856ba579ab25b41a809765356a7101212529640, color 0xa78611385249877439426a568a4306745892a59301172026130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ab9663113782755437329864a84593065487b944501152026130, (packedPaletteRows 17 0x15c007c043e00aaa0154808a045501265013240991034421a2041014b64013042d8110a80)) [(0x375b9127579126bab46804369268a9706548746a9b41152085130, (packedPaletteRows 14 0xf8007a003c401e021e8411410b98054880220850c00822440c158114a80)), (0x5348ba81b6596a72679921734a4795b07648578b1901262025830, (packedPaletteRows 19 0x1f0017400b8023a805d200e840740889404488122115104a8815c242e109305068240405299014c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74385643a12a79560189754b978459348a98a64102231053270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2546a9087a3517689a635a290447139065487964b031212715630, (packedPaletteRows 13 0x58808a102d022a2815108a8825440920907030b6804320218210c08)) [(0x4199738aa7613155a842530849b846a0754866a98601272527130, (packedPaletteRows 16 0x2c085e021300574080a024ca01e21070c0a84854210e0905030b6804b202d8212c08)), (0x3ba28937a8464a961450b9458a748b69603b11565612235013240, (packedPaletteRows 17 0x18103c045d202e840f408298014a022241110488815421020a0f04868183b201d8214c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x423b70696572298164198547a37486938698b56012535013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2748b83531730695460384267b41065487487a6151262027530, exclude, exclude, color 0x0937589284a1072b47b356989643672980a4656321585014230, exclude, exclude, exclude, exclude, color 0x4aa7269237853669748054216b8a08547687ab5301212418730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248b0369a730845956a17356987928a8a29606575641125012430, (packedPaletteRows 12 0x4a1025012e6007240b9101c302a121108438245b402d8212c08)) [(0x1290740ba3b3786873a684395b3786295170a4655052124624130, (packedPaletteRows 13 0x17840aa4044881e2213104788154302e09130446818340525a012c08)), (0x7a480b319b29346167830561b9b32785894074656152126025430, (packedPaletteRows 11 0x3f001f080f802aa804d202a8415410aa0455010e1207030))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x02641579a4784973a68a0545482665a80293889321163032140, exclude, exclude, exclude, exclude, exclude, color 0x84230a6a97a4859785075489a4622896016575611332a021340, exclude, color 0x741b36a3869807560b396a42694197ba488a7a8142213023760, color 0x01556394980582b4370869574b51970b64637a9221413613250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa72139895603a57643797a03852b386b824964565641125012430, (packedPaletteRows 15 0x4620030815808ac0135081e810f40489405c412e108104498185c05099016c08)) [(0x02ab389748697058b651b62a87a596b7596404275641152012430, (packedPaletteRows 13 0x75002a403d0126500714038901c440e2113090a8241b200d8206c08)), (0x682b1438a15ba02756320697349a357078465452a971182068130, (packedPaletteRows 11 0x1e201b01098028a041ca016481722058604c120a0606c08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x23868496780a9ba647910327a91305647854ab7431272028630, exclude, exclude, exclude, color 0x8423a13652a4089863509473274396078456ba6671182027130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x596b38a0b634208157ba4a30b875456087a941a68421423723150, (packedPaletteRows 11 0x2e8026a0134809a104d041a4407102b8605c212a0a05044)) [(0x098734a6a5b371a961695491078a68527b906ba75623321012340, (packedPaletteRows 11 0x46802f0049410894044880a2089090284224141e0909030)), (0x3b157639a7142081589745a8097b4560786949ba6921423023150, (packedPaletteRows 14 0xf10078103c015d402a900b410ba0254a01e210f102a86054210a088b030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5174741697540b92362535ba4ab6086457b6a9b221393037120, color 0x4825847367850491560a36574b5676b4899b367112213023850, exclude, exclude, color 0x072a5966834905157441a29762869672a887356343151012340, exclude, color 0x56789397424908a52690376544560845727638a121183023190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0987392ba24374a0615944ab5665b892a59b0ba65613321012340, (packedPaletteRows 11 0x46802f004d4088940449022440f14078603c141e090f044)) [(0x783892a75b9a13407a4b364352451b9075468ba82401212518730, (packedPaletteRows 11 0x4e401f00514808a044cc026240d11098824c409a120d030)), (0x01342839678a89603475aa5476b5a419675a07365621512012340, (packedPaletteRows 13 0x178084a105d0226809124039105c420a205308488284412220893014))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43789257616403b65362894791a80864578a792531212017530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0768253b4256a19987ab790a3483b671a7b08349a91221908b260, (packedPaletteRows 9 0x1781049402c901a44090c048422c1416090b044)) [(0x0a189534462736a56ab86ba50363289b803143417912525028160, (packedPaletteRows 13 0x13500aa04550126600322098904c44262093102486044242e1097044)), (0x05981532233670b87a9b7649a343ba97ab410647a912216064250, (packedPaletteRows 9 0x178105a102d0412810312018843c210e0891030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5894761153687589289574669487374650a624b021132032180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a6334871518a0b4378209734a7a4930854765b1b461282026130, (packedPaletteRows 11 0x4e802710138402c082e00aa900f408aa0234a0064805030)) [(0x975447a61bb5619263a32497081a98308647567b8b31212024630, (packedPaletteRows 17 0x13a009c0155201e840f40859802ca016440910808822440aa1807090a8425c142e0917044)), (0x5b4018a8938a10b249632096489ba4308546764a7931252625130, (packedPaletteRows 12 0x5c402e021b0057420ba085d012a5003102a8485421220907030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x0682136798a1754a065643a597a941873849097a4512285023610,
    color 0x1836520593764486579a49a43876487a9a895a975602213013240,
    color 0x7698a324756893407253a40392584a6075486958a811212016730,
    color 0x413573278759a0968a269940656a84106547886a9821512014730,
    color 0x02164568959a4a5283587a37460989416607597a7812313031240,
    color 0x0865731944a34280995688457a297a6a278567a66513321021340,
    color 0x3746a4018984507851a280569497a34069387516a612235923140,
    color 0x8954a938a26513608743a60a23493614908647572451212015830,
    color 0x28497321165a6a387a3495097346387a9a9584567901126042130,
    color 0x25875638a9143094784a5019a5824659706a44a76713262021380,
    color 0x963a4a9857863570127352034686a390574687864011252128730,
    color 0x76158357367a809a54609348752598198614aa494a12213023670,
    color 0x71aa5067629364723644352a095489107548698a8931212015730,
    color 0x2a70830116276954889546730a7a52309a4284569831126457130,
    color 0x065813497691265827a24873094935a570486a789a31152024130,
    color 0x2a3736499548a0397381097a52546a90854766517a81242026830,
    color 0x5386a0135742076a2362043897796430754866499781152a25130,
    color 0x874394202a9616837537a72a5309351697456a986001412512430,
    color 0x7863425a296804937a9481029a8357a9a04568a65631152012430,
    color 0x75a42a638695109439a68207544317a0754686895931212017630,
    color 0x0a45a3917438287016436879458725a548a909166912523023170,
    color 0x8659a73047408132869920856a3a7590946577366511212a27480,
    color 0x45a89562a7134088432209a367561790864757a89731212015830,
    color 0xa718723429570526484a9408a3966495a920a8785631153013240,
    color 0x26596078a71274a299875359180a5460a968748a8a12363031250,
    color 0x2417308942736a87591a554a07a19640a281675a5683325012340,
    color 0x16a9978452365077a3220539488a96107548665a4831212016730,
    color 0x472aa8369375806357490157a664879069a388315912241021370,
    color 0x3468972659735281735918430689236568497456a702121014530,
    color 0x73052a2a9810965367482136a998573689470a985641452012430,
    color 0x37a27979361084525a653402a9481390854679488a61212017630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2084 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2084] treecertify1090_2084 (by decide +kernel)

private def treecertify1090_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x0725794a4816a982b34219574345b7286970865136631031240,
    color 0x3142708a4869789a9a56b9476a7552b17886565102b16021340,
    color 0x32910ba8754a395b74932abba895a45b9782765401152012430,
    color 0x235a7994655b87846b680b3b72461b625746508301128712530,
    color 0x37290b4867344b351b75b962aa9785293795756104616012340,
    color 0x08b71834599a042b57459b7a496537569073a65126621021340,
    color 0x4153248b567803687307546b7285349758a9798621b21014360,
    reject 0,
    reject 0,
    color 0x719822037685356997640a92756a4287a6a4556313819012430,
    color 0x41583908b2839625a94665a6723a3a468979a56012415013420,
    color 0x507489a13386a54763783609881a765647795b6102212921530,
    color 0x483256ba9927582494615073a789a93856b8471102131053420,
    color 0x048377a9867a9b83645604819a26a269b794362231124017380,
    color 0x047539b77a1b9a34b39a3a590ab54789054b564112242025130,
    color 0x26a138393576b8019ba705647ab812293887b79561927025310,
    color 0x321476586835534a796306a495468791a5a9794102812021360,
    color 0x9a365024564a07834937576726952759a0b7a8a341121012430,
    color 0xb67413a559b7784146019653a9b6a3645794786102232023410,
    color 0x89b35387265847736b06548a27955a2387b9a4a601121012360,
    color 0x243b04676a28158775a835b85ba37524b698b56301a41014230,
    color 0x82450736427a281528a94656185791a5677a956303614014230,
    color 0x42a6587b347a15b83a850629213b6b4723a7635101345024710,
    color 0x652b4079a6856393a806547ba92427954843aa5301121412360,
    color 0x739a4ba56927302a876956047a297665a8b6320041121415370,
    color 0x789382645936a532648907548ba6390b56b574624112101b380,
    color 0x281405b74b2a8697769826a679a19148b7a9656301482012430,
    color 0x35a102b4b7828974b99735a483a52a835179556104287013240,
    color 0x544601a537284689a76b3497968aa39568b8637102512021540,
    color 0x3b5640985b74638493065486a9b5a38257b5949201121812360,
    color 0x7983054b378447962156a37519b685653b78256104b61013240,
    color 0x376b0947725a93ab4a95a2695b8789261725b56103615012430,
    color 0x67260518345327357480356432a8789264b8794102415b61730,
    color 0x4274b3265b8a74936a574abb7856a627b035668031121012340,
    color 0x7538a483b54b76217606ba5a74919327516b556104836013240,
    color 0x1503923a7978a2286563489975618a7695a9856401673013240],
    shareMany (0x703483b49567b158a82a695730a9524801796b916021623123450, (packedPaletteRows 17 0xfa005c403e00aa8109280492024882a210710298484c1429a014c0465405241292048884)) [(0x01265387a9463a74848967a95085229407658b755631921012430, (packedPaletteRows 17 0x178023a8024880e2407110b88154300a1095044b68013202d8090b0045405a41212054884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a6b58477b36486559a2275809534827b687b60021131213450, exclude, exclude, exclude, color 0x739a53072684675682678908590846359294bb0421131213470, exclude, exclude, exclude, color 0x476a538743549aa584982503a8280a9763b3760021161213450, color 0x467829508a345b469856a9b503bab39842b3860021161213450, exclude, color 0x897403a247351b56679b9a0a5730649a5b95656221431013420, color 0x37410835b598571a648ba196ab7a893054a979b142232023710, color 0xb9350a544748165a9674350a7b80b7352967993121321027640, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067389542a5716908296848b63b3a655374a97438921251017260, (packedPaletteRows 15 0x5e022e810728039104c422620550c048485c1216048ec08a5805290292814902)) [(0x29435103778a09865621aa68978a593ba42504655813126024130, (packedPaletteRows 17 0x58087a404d08268087280b88254142e0897024b80a5b4011810eb0095205a502d2116902)), (0x5a431209873bb76a4684b157809826307481a4658923125015430, (packedPaletteRows 16 0xae005e102a900d420aa041cc01e500514028905c1426091704468125b021d4814940))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0753871958446509947bb7a13a47b958a064aa9812212021570, exclude, exclude, exclude, color 0x516820a79ba7186324a9b30835960854a6b4849321251065230, exclude, exclude, exclude, exclude, color 0x376914a349a82506937873aa81930567487655a215412021430, exclude, exclude, color 0x23a86148079b23173a354985468a8470b2b53970101792541a2, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91758032a769a388a4939756263594286a750ba46541521012430, (packedPaletteRows 16 0xc804e01270049404794004502e2047090a82854122da00ec08b6025ac02d2116904)) [(0x473a9205469708a8a29387a5b7684182659709535621163013240, (packedPaletteRows 13 0x9c00ad005e022e811710828811c242e0916d00b6025ac02d2096902)), (0x9185b03247b8a7b349847569829652a5738b0b796541321012340, (packedPaletteRows 13 0x19009c022ca02a480722008a014212a0a1504866021ac0192114904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x48aa82370b346596285046737ba4b2957875b60021131513240, exclude, exclude, exclude, exclude, exclude, color 0x845a639b5a2294615810a4b39b284385769a1b0012631863520, exclude, color 0x783b2016a650759b8297856a84297b86106ba1a315213093250, color 0x54370a696a88a05609876a683538059741947b7112232123460, exclude, exclude, exclude, exclude, color 0x3694085480564a65b54a8963a485136790a897a112232023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x047a8834639224597986a75640b9a7635608a2951621131053240, (packedPaletteRows 16 0xad005e02128409408a9404c8822281111088845c121e0296c80a6043b012d5010a40)) [(0xa3587b29417308a7696b86b185724a92986b35051634121052340, (packedPaletteRows 12 0xae0056200308158043a1024a002281710848601421158112c04)), (0x093b7749286484207a7566a8b949b3a352a96b051621131053240, (packedPaletteRows 15 0x5e80268417300892054881e220f10878821c2122091104436405b02158090a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x841590742536029478a365736987972683506b3124531016240, exclude, color 0x7a48b0178b331a46b8166509678b6039a84754a132242027310, exclude, exclude, exclude, exclude, color 0x6745a5747a6a1309390685795146309615a48b9132212024370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0x8432365a2560b868a2b984575a499b365a17a56401231013240,
    color 0x17243b98409b63b685a80579b32525687b65856743121012430,
    color 0x5b6b184783532769a5870736829b89a5b446597401121024530,
    color 0x872339a5709853a897104869758443a759641b5102251421380,
    reject 0,
    reject 0,
    color 0xab95881a3589640162340654792ab546b81464b231321028390,
    color 0xb8a93365561857046ba40573887a73968447ba9112212023650,
    color 0x02b53a488634470576b5a679853a47b6801a765321821012430,
    color 0x072182a3b3969b48346b8b023a368780a694656471172012430,
    color 0x273156a472b047854ba352aa867394a6578a556301162012430,
    color 0x87654081a36085247a4928637564614780914a2135232073150,
    color 0x432178a9a4873965a7430a42868974863a97956201162012340,
    color 0x6788b45a2b337498539a068454a64250b79abb5231121012380,
    color 0x324987bb9a370a488b4a3796793ba8469b45656021121012430,
    color 0x657493723150486946965877598b3871548b9a8102232043160,
    color 0x876a5b917230766ab7056482b8a5538497b384a321121052360,
    color 0x2847379b158063899a965746832b5267b845679103124b42130,
    color 0x4239876386b7b4ab39045797294591237b65356101828012340,
    color 0x385224a8b079b593857293ab9a38a924b864856401151012430,
    color 0xa2847729a03748659ab683987a26946a8745656301121012430,
    color 0x2783927486b046b369a8b847a79b68a7b6a5356301121012340,
    color 0x2a40603783a54876a47898a407b3875a6336503115212521640,
    color 0x8a6524aa37404b79457958ab29389825a779856301121012430,
    color 0x6931865958207814645731948325243658739a4102247073610,
    color 0x49a30877890534ba49574a88a457735a8035668112212021340,
    color 0x27b3478591479aa48509a4b49a258b239595b56301821012340,
    color 0xa9b5972682a469373b7a064587456a53926758a201131015240,
    color 0x84b5a3198b7072437a384951829a31a95b23b561025a8021340,
    color 0x27548a99b43738438778459a9b54397a5018b65021521012340,
    color 0x4705291896437a357470a698a1655a4863963a8102282651470,
    color 0x38723824509b53ab791987a97ab627984b65456403121012430,
    color 0x7b34884a92340652376b935a536b95b760465ba021121619430],
    shareMany (0x037b6a27289384936641b7a81098712607a9b4565913124042630, (packedPaletteRows 10 0x2f4007408a9805ca0224815120a88144112d9010a80)) [(0x17948235852930647b476a806995802684b976495673121012430, (packedPaletteRows 15 0x5d082a8207240b9105c482a22070c0a84854140e0915014a6405301295014a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x541b7064a959438b73a937560a850576488ba69132212021430, exclude, exclude, exclude, color 0x583a9b696a20b793754a290b4465025a67ba764321151012390, exclude, exclude, color 0x56436b79324758a3b58065445620896347b937b021121912350, exclude, exclude, exclude, exclude, color 0x371998648b304b7983a4b407879a0ba379a6365221128012340, exclude, exclude, exclude, color 0xa5430a27a60853265374159584823467a091734168261081250, color 0x5786313253479898b5657404652834967b7b8a0021121462350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa125703678a4b8386a7478562645a3b82675093a6541521012340, (packedPaletteRows 12 0xac024e00ae4813102b8605c142e090702426404b02258092a80)) [(0x9145608b7b23a4643753b7588259b276485b0ba66531721012430, (packedPaletteRows 13 0x13c009d004e202301138049c0154900a20950c0a82854122a0888c80)), (0x91b5803a7324a3b846747ba926a98328697b0ba86541621012340, (packedPaletteRows 13 0x13c009d003e2027004b30059402c90164405108a8221c092d8110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x43867843a9b09652169712471593560748b6729123152058630, color 0x768a589b627524ba915073a7280437895649691132131056420, exclude, exclude, exclude, exclude, color 0x64b84791936234985b675735685798b640a54b8301121057430, color 0xa12586776a30645a37a8b8b32727485a6094b65431821012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a6b79375191a34ba607548a2819543082969b48901527427310, (packedPaletteRows 13 0x78022a1005042e600d280b8a05c442e211710458123320198114c04)) [(0x064378a92376a25b9854109895267195380768745612354014320, (packedPaletteRows 16 0x6a103cc00a5007220b8903c442a1809090a8284c122a0883024868023202d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x061a437b983954b38a3985b85b1365084754678172212021430, exclude, exclude, color 0x04b738587369a4b68939058a95465816904a564112242025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8274069635a0893467a9246958a19385a027556141382012340, color 0x47ba2b3693131879a690724546536047ba2a906101562452310, exclude, exclude, color 0x58646033721636477a954874a901754a98a489a102312528360, color 0xa6b9a63b720148930754882a47302795a697b7b141321026340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x915a3649ba5ab077b5207546643b8230764984ba8021231613250, (packedPaletteRows 11 0x4f002708138089c013c88161817090b8422c1221a00ac08)) [(0x023b784a9b3760a678b8a93ba28391b9284a04565641127012430, (packedPaletteRows 9 0x158082a4035080e480f110788144141a0492c04)), (0x64b58a179a13a0823b908546786b93902b5a7b56a021231937280, (packedPaletteRows 12 0x4e003e021b00895004a10250212809130059104448061813090))] [exclude, exclude, exclude, reject 0, reject 0, color 0x0967653a4a76292498a275483b4a8506a9549b9321131015620, exclude, exclude, exclude, exclude, exclude, exclude, color 0x571872b6bb0632167a4a8712836734a8b6a9436042531014520, color 0x058943a8773b9aba376485056437106849a9646112272021350, exclude, exclude, color 0x3a76508569a7287a056489b3768a921b37789b4121235135260, exclude, exclude, exclude, exclude, exclude, color 0x3651096a709786784279a97a3448ba326064b8a221131043690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19440237aba967887a4b3890726b320864b9a6895635121012430, (packedPaletteRows 9 0x15840ba084d02124811220a8a014212a0914c80)) [(0x023b378743496aba65879ba092b6818a023b66595641127012340, (packedPaletteRows 11 0x1540229011280a9101c480e2051090482824122d8110c04)), (0x19440627a530a48a368b893782576792a65406855635121012430, (packedPaletteRows 15 0x4d202684174109a043d01125017110b8485c140e090f024b80a23202d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, color 0x842951a978470139a7056481784a069347b5a7a231325025310, exclude, exclude, exclude, exclude, color 0x908a533745804a78846b77b69434178690674b0112232923150, exclude, color 0x427893867106899b45647b5795b4285b39a5656031321012340, color 0x0a893b79a73b56543b61a4056441b03a7539484162272021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b1723944879a5b0383a798ba774a893ab8906955621125012340, (packedPaletteRows 9 0x158404a405d082e811122028843440921809090)) [(0x04b428b5975819703639aa74658596437a6507395621821012340, (packedPaletteRows 12 0xbd002520128415410b9405c901a440510838824c24261095050)), (0x617348a69a8b27401b49307546845793975685b1a921321028340, (packedPaletteRows 12 0x6c403602170053480ba103c882e2413090384214122e0481014))] [reject 0, reject 0, color 0x783402ab48290547a478b95a82917a95b095356131b28012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 0,
    reject 0,
    color 0x75a3891738910b3ab794085471a94307569ab4b221428028310,
    color 0x483b731429610527a29657048b0245398668997151327084310,
    color 0x2ab44028854a76b33b755367681967248a68956031125012430,
    color 0xb4570479983834a563b836570a3905674898b75112212021430,
    color 0x9376635986404817841b705a83408759365b4b7112232026410,
    color 0x7901368747ba608ba9ba465654a5013b474ba59132232423160,
    color 0x6b370a47952146b35483967404650b35a9623a5221751012340,
    color 0x3898732694540752796825986a69463857b5456021131013420,
    color 0x09a575638b943785634978b40621706b5989356142218021340,
    color 0x23945266793407388417651b89197426a878956013525012430,
    color 0xb47506b3784068a156674a59578a376b40549a9112232023b10,
    color 0x39842a96b239a44763746a8a4b203786595a8b7061121012340,
    color 0x3884a75675a70b28a806b2593615b03a68ab656221137013420,
    color 0x437156b6a423a8b7482805454680923567783a6021161572340,
    color 0x5a974583707634647b3016896a48605937869b0112252325410,
    color 0x38794a43815a0775980a7544a8207569a898356621621012340,
    color 0x832054a6a37938741759a568042503518779856214616012340,
    color 0x04834529536713b869780b6a658769405229756123451012430,
    color 0x048342ba59371258799a8b027a875049a3b9a56132451013420,
    color 0x0347649372861565ab4b560b3995a0472357aa9121321024760,
    color 0x3897398761470a75490a549a86209635a765a56421321012340,
    color 0x9a340b675a408953367a6729489a17538690756241152012340,
    color 0x7842a35658b17603453b3a87597bb428a6a8656021421012430,
    color 0x7832467689a4834b9a3a9769371a40297ba7b56021126012430,
    color 0x85720587b05194716b9678b4163694578064aa8132232063510,
    color 0x56a7276342859a348548623846176854a095aa4021173017520,
    color 0x4243778ab30985a54608561ba76910248785956123625012430],
    shareMany (0x0138253795b6947492a7804383b9257468039a486921561018520, (packedPaletteRows 12 0xbc2056009e8207280b92024882e2805110b8605c142e088b024)) [(0x04a76438b33b90a85ba175862a697568294709877923121012430, (packedPaletteRows 9 0xb8044a1034c01a240d102b8482c210e090b044))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a879763a582a973922986096857367485654ba021131016420, color 0x49760858338975538b2796056409431678a3267121142042350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x027356a4376b08b784ab273938b287643064889521151015620, color 0x75625784710b968b9a0a6379483b805a79a8b9a621521012560, exclude, exclude, color 0x0b874866520a3a52a364823784764a538094349521171017520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a580b2734103684673357ba832a5728564b0ba86541721012430, (packedPaletteRows 11 0x4e802710138409c044e01270055480aa10550116500b220)) [(0x9a5b0a73241098b49763b95a82576278ba450ba56541721012430, (packedPaletteRows 12 0x9c404602270093802aa101d042a810b240388814411e1207050)), (0xa47804b6938092432a9176852967a97a523805b86234121017340, (packedPaletteRows 10 0x2b100b802ba4025021e50170c0b8485c21220913014))] [reject 0, reject 0, color 0x65851738690481926307546b2895390748476a9241321027350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x4125960879638743137a9065488541939a5877a4a821526026310,
    color 0x42983361768510457789a56048579024839579a4a711326026310,
    color 0x4127590632798368a38a7a54a85498a32659769a5601721012340,
    color 0x39478402a9731a58685470694762a5458306aa765621321012340,
    color 0x2789a40a39480746a6379258a3679149865a08525631162012430,
    color 0x2936407428a907571a945178a56343a78562051a8916231063240,
    color 0x4721a0579834839a6a6380a924698473796a05855621162012340,
    color 0x4281374989a6304a773a6978466a92826398aa535601127012340,
    share 0x075b879a49238340ba4539a48748912385a903a55621127012340 (packedPaletteRows 8 0xbd0035201a840d4106a0234a01a480d220),
    color 0x7239848a89656a3943a47935a25371045289a4565601126012430,
    color 0x423a107436896985a5694870859a40863174a7a65712132023190,
    shareMany (0x74b83a5b568a473a3580764868a7530647925b539221121016380, (packedPaletteRows 3 0x3e00928409408)) [(0x78aa8940327603593b806748462b7230a94755b3b461121912360, (packedPaletteRows 7 0x3e801700514808a0445012a5015220))] [exclude, exclude, exclude, exclude, color 0x374582796a219878645765a632649a37508b6a9102531013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0514423596a88790379a97253986a786a51402a86513462012430,
    color 0x8627a356168a51239545704824a87790234a64a99001321476350,
    color 0x7693247a28086933a85940751a584a02357688565641129012340,
    color 0x2143793968086a47856a50798a7259025a7386585641321012340,
    color 0x78a304352946804a53a86457a69a6212983506585611727012340,
    color 0x756a1273a93730948864a5804785a034852964699421121065370,
    color 0x2a564073352a01498a476576978a3846297507986813521012430,
    color 0x935802a47a291075339357898673a279854a0a466541821012430,
    color 0x07348a6736729154a59534702953865804329a659811421026a70,
    color 0x0394a8a7933974584a54578072a9818702a396535621125012340,
    share 0x2a6b9734795a407a33b95a9021854690372b5a6b5614651012340 (packedPaletteRows 0 0x0),
    color 0x8a956753a37128a04438936a97724832185745641401126026530,
    share 0x35546a174789b069379a5870646450648a739a9b9b12212021350 (packedPaletteRows 0 0x0),
    color 0x8a497236a352549628519a689548637608295289560413a013240,
    color 0x692307193480a573574573644a8637842596096aa512281081930,
    color 0x3764a51a4323a8989747635092875562974a8456a901121026430,
    color 0x8203a628491975a36a4798569a5746072385aa795641321012340,
    color 0x83023727a9106a53945764899a784682937a0a965641821012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2096 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2096] treecertify1090_2096 (by decide +kernel)

private def treecertify1090_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7244338199a756048675a05684ba657a945371976512321021380, (packedPaletteRows 16 0xbc0415080a8111220b8844c302e090101486805b08118110b00b5105a48212116902)) [(0x217840387a9b95a4384a56a479495b87293b8b515610321021340, (packedPaletteRows 18 0xb0405808bc013504225013240391004441e108d05068183c091a028ec2076041ac0294416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x247a439bb8998457825a0b5a489a7b358ab7556110321021340, color 0x4763a38059885b6692b705674281540438a7490112327421360, exclude, exclude, color 0x0429a376318840796b73b9aa784229ab7656965141a23023140, color 0x8944701367b04238570568475286304867169a9512321621350, exclude, exclude, exclude, color 0x247439683968478254057a9896a23a5968a5656110327021340, color 0x693a0418ab44576b279350a949745297a61567b210321621340, exclude, exclude, exclude, color 0x38a685a252b766a29b9308771b6a571486b794b120513031520, color 0x6379738462493927a608564a864742a9373485a110521021360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa38590124798b45282764714968a94b87267a90165b3a31031240, (packedPaletteRows 16 0xad0056020e84074082a022ca02e480b22008a05c302e0a13048881213081d500ca20)) [(0x13963b487a2b956887a2308175a6a569b28a69445620797014230, (packedPaletteRows 16 0x1d000e080701175003a401d040e811712008885c41261812c80b6105b04158106a80)), (0x167953a7743bb3858a1650824973ab86125b87654620414012530, (packedPaletteRows 14 0x27400d48099804c90224401110388414212e0a1504836404b081d8114a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x724a88a3954095a937540b7484a8973908a5565112321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a5906a35b69b3ab3845a64895245683416b74b6810212021350, (packedPaletteRows 15 0x5e081f004728098a004441e20510844824540c2a028ec8076103b041d5006a20)) [(0x21b7389b3964957bb5763a68570245603619b5846a14212021370, (packedPaletteRows 17 0xfa00aa08250222601324088a044482a220110438605424260a13048a81854051d8412a80)), (0xa165b8343589980bb2465209b6584560b61947896713212021350, (packedPaletteRows 13 0x15c00ad0056202b0415810ac011ca022208f10248242308258212a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01586a5973629b428474298054b8890176a9356313612021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb185a0a38497a8b3372944759829b57739a509376512521021340, (packedPaletteRows 15 0x5e802f1017820bc010d20128201140884224142a0908c806610330211500ca20)) [(0x186b9745a42108359ab626ab71389a65716894562b02124094530, (packedPaletteRows 19 0xe0222a0114808a081d0216808f300a9405c901e240f108788154302a108b02436401b080d5006a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x42137734659b58752469948a87520b687589b65103621021340, exclude, exclude, color 0x129686a8273349b7a49303a5b935278569a4556470121012430, exclude, exclude, exclude, color 0x43762156294074586978a649a4385a6379b9aa5101232073140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43869ba773611a9b29b0248a769a74681397ba765610232023140, (packedPaletteRows 13 0x9a004c405d400e8101110b8845c40a2109102456402b0415810aa80)) [(0x4376ab95795117a42b90247b589384b813a79ab65610232023140, (packedPaletteRows 13 0x9a003a405cc01a500d2406910044422209108498242b201d8110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x41b37074835b1647255487b683b5965183a2356210862023140, exclude, color 0x4836705459891847a2267a9284a5a1965819356310253023140, color 0x43579a8484b679b202695b48376921396767556110235023140, exclude, exclude, exclude, exclude, color 0x3694ba817491872a2439ab89614a587640a8b8a012763023710, exclude, exclude, exclude, exclude, color 0x4267a457391149a278085742989a3585a69a656310832023140, exclude, color 0x4219085936a76a4248a489568a928971a6a5356310123023140, color 0x438196735267254558907646a589273861a94b6120834013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1379045a732625744b9b8435968516b692b57a9b5620613013240, (packedPaletteRows 10 0x2f02158028a043ca00222111088824532021820ec08)) [(0x148904b5b7a374a8896637849a3957b26397ba595620218013240, (packedPaletteRows 16 0x1e005e200701158024a101d022e500f240088814411a120508468285b40299006c10)), (0x23b7648aa852182b41b0149678b3a758237659a55650631013240, (packedPaletteRows 11 0x16008e900d300088834422a1815090a8424b202d8212c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x085a9477318635b3b62830475b763847a689456121265024130, exclude, exclude, exclude, color 0x09a446a6b38ab0543728945867922b7160b5358129163023140, color 0x236541695a47ba92807a256b85766857b1498170132320389a0, exclude, exclude, exclude, color 0x1720359492a86a796270a48516a8748679a8656342131013240, exclude, color 0x038295b378479869b4a390618674690257a5656421213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x68170493341867576a249075382b385a7569293aba20214514680, (packedPaletteRows 11 0x470017040d8028a40550102600708418245405058402c08)) [(0x327a08468345377a819b1576a392a58162a4856a6540127012430, (packedPaletteRows 15 0x5e040f0105480ba084d02022217090b8284c122e0617014b6805b08258216c08)), (0x5638074a354617b2158290b45a7b958183647a899a10232723150, (packedPaletteRows 12 0x6e0035401a840d4106a0404c012481722048245c0911a006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8539a41648b219b50b8759a75a933726844a8b9120231034250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92a73685b168b3a47b85837401b381410476b4650102125425630, (packedPaletteRows 20 0x9e004e202704138109c044e008a840b4102a0434902a4407120686044212a061502456403b08298214c08)) [(0x1926705478b4838739a3689a7428649a416254560930127a26130, (packedPaletteRows 16 0x1c400e0816901340459405c902e280f10258605c140a0911024b6405b082d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x724a39a54054793a7b0b794457ab81035a69556112329021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a8b2857b374356815b3401496786b478326597a5620121012340, (packedPaletteRows 10 0x270055480aa1055042a8081110b8605c242e108f024)) [(0x2a8309b478456a7934195479a286b811736859a25650312012340, (packedPaletteRows 9 0x15480aa1055011e500d24068a00444120a0d048)), (0x28937a3648a53a49146750149678b2667b295a985650121012340, (packedPaletteRows 8 0x7c80450112500111078843c408e1817048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x295876475a63984648398053972a16487646519031212025430, exclude, exclude, color 0x03834a74ab12b8527a675380bab792038a7b556181626023140, exclude, color 0x9a601652a848721b38b75a63979a614b2835758120b230361a0, exclude, exclude, color 0x754b786373145124a3036a47865b4862b19a8a82102b3016270, exclude, exclude, exclude, exclude, color 0x346099a830784179a379a426861587a560527a8241312062340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4843295938bb36a15364086472b6a96b728579b5610521012340, (packedPaletteRows 13 0x11a00ac103e009290054089940449002220710438814c24261097050)) [(0xa84332a5974b164365ba9086742b76879ba35b875610521012340, (packedPaletteRows 15 0x2680271015808ac011d4022900d4202a04450126500111038814c3026120d024)), (0x389429b745a815a9a79340874672458673285b865610321012340, (packedPaletteRows 11 0x1e202b04178022a8035012a440111068423c122a0615024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a84637a38b946251b401496789735bb68a957ab5650131013240, (packedPaletteRows 15 0x16800b10138082c015504268111240689004441a210d10248601c21120917014)) [(0x397b04868a3268a424bb84397649a71172685a795610213013240, (packedPaletteRows 10 0xf00574109a023ca01e4401110b8485c141a0917014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53749584762a9458a7b3408751a73b839a98a6b210215013240, exclude, exclude, exclude, color 0x384923a247856978075b346586476471a8a5676110213053290, exclude, exclude, exclude, color 0x56a8382431746a570689754375a87a65234b5b4210214013280, exclude, exclude, exclude, color 0x9640695372835a3451a846b8b5a943b659381b51204210213a0, color 0x0749a3175960443557416bab6a42257a90a5318623121027340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x450317683667458b2a3a60b48778a9228574395aba10321421560, (packedPaletteRows 11 0x260213004b4207a0404c0062203102a84854141a0915014)) [(0xa7b5984a3658676b27306514988265a28754317b4310321021760, (packedPaletteRows 13 0x13900ac1056042b005350099801ca02e481312008884c42262093102)), (0x5a9a4683371675732ba0769481647b22456838b1b810321024570, (packedPaletteRows 12 0x5d002e08170055410aa04550112601328099204c88022209102))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x948a0379526491683a5796a82641876570a5278321312015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06547337599a064237528a6479a6945179a6085ab913212021340, (packedPaletteRows 5 0x158084a103c421e2043084)) [(0x294705b4867b6a184a9305478b851b4a782696975631213013240, (packedPaletteRows 12 0x2d005e200b04134809a04550102280110438485c211e0915014)), (0x825a0349179b45a38467148a6bb46a73ab6701656572321021340, (packedPaletteRows 13 0x11a008c4046022300454202a044c9016440114018811c21260a13048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x45360987474296b8a345697873b27263189b365110825023140, exclude, exclude, exclude, color 0x053452387b6041548319657827a963259079b97468121012340, color 0x3247991a8768468a029b7a4a863983ab96b9665140132023140, exclude, exclude, exclude, color 0x46605749748831473981a652a9657a8264a5958120323032710, color 0x09b23693a04b548214758695a26b7395a089aa6412521071340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x24887052993656a4713a4a4972869583167856a35610712012340,
    color 0x2a18703499625a743894545a87498255763a97a86510321012340,
    color 0x2435a01798a378593921aa6847358793a56799486510124024130,
    color 0x02479819a374a60937684a874946a579538a05866512321021340,
    color 0x4367a09863948781524a24569797a36271a6858a6510235023140,
    color 0x02378a963985840796438576319aa175341765046512529021430,
    shareMany (0x8731942b264a54674a659379a50bb1a78b9719b36502163013240, (packedPaletteRows 9 0x11c008d0046202304118108c0155020a5003220)) [(0x6197a73948b3384a9284b23659078ba274258546a501216016430, (packedPaletteRows 7 0x36202f01174801a100d021e5017240))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x26158346a984478586a3707256a445637a1587a99510312021360,
    color 0x02145a76384a690797a34469a582954a895207935613521021340,
    color 0x034837a44a172a896795963804a289492038a7866511525023140,
    color 0x031a4a69429356574822875a46968471a7890753698321201a340,
    color 0x26540327873a72698a4a1496854978a38a2979a55610136013240,
    color 0x43a5074a78249689762a1689549356a193a576255620138013240,
    color 0x738a069534594792641240751849a38a1867965a8110232723640,
    color 0x12483972833a648756a0a35681a96859a25475676540121012430,
    color 0x283a074274a5476961985a379684895a138759585610216013240,
    color 0x1a27082372985a6439564a4856976718193a293a6540715012340,
    color 0x27910397a5488a43683454679a4982172a9183a85610525012340,
    share 0x8a217263653a4617b849780156364b8ab542353ab410247083210 (packedPaletteRows 2 0x270211802),
    color 0x577406a83623479a657619548382396a235874913810521021a60,
    color 0x192487427886a9974560a6435865a94782619a355630213013240,
    color 0x6886024a45a19568a354139076487429a21896555a10323932140,
    color 0x4339058687919a3462a872a01689546a1934774a5610252721380,
    color 0x17852946623443a778a9327964a468939086a9a55601812012340,
    share 0x6297758a4b52856346306398455392131497229bb810718012760 (packedPaletteRows 0 0x0),
    share 0x769ba48337ba9662941285047337ab18165795974a10212028630 (packedPaletteRows 0 0x0),
    color 0x9264375143854637a911856a944682a265980a597903121082340,
    color 0x34038448657359915861a92784697a4827a35a795620161012340,
    color 0x6a0293238789a6371481924a76987647659a0a575641382012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2116 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2116] treecertify1090_2116 (by decide +kernel)

private def treecertify1090_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x715b8904229a81ab53891397b802465028574ab76a12353034190, (packedPaletteRows 10 0x1f401722098a04c4211a00cb006510324819220c902)) [(0x52468103939597a8b37167658b09465087524a748912123024160, (packedPaletteRows 17 0xb8205c015d081a500d240b9105c480e180709098225c092da014c20a6085ac0214416902)), (0x08a26142967837097391ab8362a54655476b0a989712143034120, (packedPaletteRows 15 0x5e042284174108a042d010a4417110b8485c1416088f030b6805ac0194416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x25307679a989583794353810762683804765540114242621930, color 0x6794a4389860754816971740a623a908a9586a0232131213870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58603039a6795247959a38406456024a8579aa7112123423160, exclude, exclude, exclude, exclude, color 0x388540b26b4a5546719a264036480a568b269a9121313032540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x019ab5869ba334a89a374240b848b86b350297316512561021340, (packedPaletteRows 14 0x1f004541059802c4816220b10878813b401d8090b00751022481d2090902)) [(0x0a8731b349763b5484b26240874595927863bb786512951021340, (packedPaletteRows 20 0xae00060106a015480aa1055042a811540499403c9022440310238602c21160494b00a5103248292094902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x024771389168a0bb3a1a6953b9a69b742058465432621021430, exclude, reject 0, reject 0, reject 0, reject 0, color 0x419b3765aa395b76a243647579278043953519b012421021360, exclude, exclude, exclude, color 0x425537a864786297912397408a69895763ba536021314014520, exclude, exclude, exclude, color 0x0139a487593848724a740954a92975a038a8165312521021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8843576b25736ab719823604ba93415b9706854621412012530, (packedPaletteRows 14 0x2b80155009a0455011a5011240b9101c481e0a10c8076104b042d5008a20)) [(0xa2598b4a679b05925b8161970a8246530184a95876213420143b0, (packedPaletteRows 17 0x15c00ac101e012ea00d280b8a05c442e2107104686034240e108702456405b080d5006a20)), (0x0a88735474236a89b31962b608379371579608454621412012530, (packedPaletteRows 14 0x2b8015500aa4055082a8213408aa0234902e441712078605c09258212a20))] [exclude, exclude, color 0x03917564583a847876b92873601698102659b56423157012430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2809316433a486397898275614565761a940a74051742125380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38496a145a320864276a848736596a91987407b5b521213073260, (packedPaletteRows 12 0x9d001e0096901140859404c90022815110a8810c2106048ea20)) [(0x2479372b3a576839819540986b7a165a38175b895604a12012340, (packedPaletteRows 17 0x58802c0816009290094101a04349022240f10878813430020a0d04456400b08295006a20)), (0x7a04691738750854824ab25801695361b9764b986431232923750, (packedPaletteRows 17 0x15c007c103e00aaa015480aa082d022a808930009204c5026210104418122b04195014a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06873975538543921b9665074b4832705889b4a142121028360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x312479a328396a8bb9784896737b50486791ba575601412012430, (packedPaletteRows 10 0x2f0415802494034902e441712098844c408a1201044)) [(0x2497b63484a3b8969a5183b9a6182012a54b8a8b5603126012430, (packedPaletteRows 18 0x1f40058806a8025081e600f28079203c881a20570c008221c0c26048ec8056103b012d5014a20)), (0xba84a87236b90854149ba548727592014768997b6231213013a50, (packedPaletteRows 15 0x5e01270047480aa02045022211110258481421020a0b03066404b0815500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x69327aba1890574b476946b815b88476507a419352131063720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a79848b19358a04b2704937b854720b987a57656512123023140, (packedPaletteRows 12 0xae001e00aaa015480aa082d0212600328099204c88061096c04)) [(0x98446569a5b3058472813a4965b3a285367903a76712121023840, (packedPaletteRows 14 0x2780138028a403d082a500922008a02c421620550c0184854211e0616c80)), (0x3b7184a6893b9ab45270453a89a47209816a77696512123023140, (packedPaletteRows 15 0x5f000f0051480ba105d042e811740449804c9016440111008282c091d9012a80))] [exclude, exclude, color 0x0513968473b79b68b430986b8428931057a6765412126023140, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3844a5b567805842b71537964764823750b7aab612121023840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x215847a9a96506387823078495936b890251a6455631214014230, (packedPaletteRows 15 0x56202f0089500ba0254a02e20950c038485c212e088f024b80a53402d9016c10)) [(0x28743526a847780969a903861516704192687b945613525012430, (packedPaletteRows 16 0xac405e00aa9011408398054a0124807120b88154302a1215084b6805b20298214c04)), (0x3958a476296407281834028759ba97840396167556213a5014320, (packedPaletteRows 12 0xac800d082e8115140a8905c422a208f024b6802b202d8216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x39482085457ab7261a7246976b19b68a75a8956021514014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x879573635842786a193a7969b21a6520786bab6021513013590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78b4143bb708545821aa6508743a8204716936a99532125023180, (packedPaletteRows 12 0x1c803e081f004d102b86054242e1095050a80a5b08198216c04)) [(0xa865471b1a08547254a243067867930485619b539831212023570, (packedPaletteRows 12 0xac0856012b00514808a043c88122109102668033082d8216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x421979a8b6b3ab3825a0429871a88349ab79436052537014520, exclude, color 0x4a95a262407483854908a5b9b58510b629b686b1123230314a0, color 0x18267393b97a8b6828910b77a8437b91a6a9656040432123401, color 0x36457a6737bb62488073945a59298451a648b95012923023b70, exclude, color 0x140672535b7268a49b7a6217988a394670a93b8023181619420, color 0x86409750874427562934158a855713869036895131272023640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b3a243587087461728146025949b805396479855962131013820, (packedPaletteRows 15 0x5f001f0045500ba405d082e8217404a94054902a4413102a6405308298214c04)) [(0xa68783b37a086429b47169487a4ab3749251054a9b21236013280, (packedPaletteRows 16 0xac022e009a900d4201a085ca002281112088842c40ae1817090b8422b2015840ac10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x1746a22739a9648675587a231890a6471389456032515013420, exclude, exclude, exclude, exclude, color 0x58773391608642645763947584694527909b8a8121213053260, exclude, color 0xb75561387087487a61092656b9281065baa689a321213053870, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07139746348b5a8b649136b0788540961269756223157012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a28456b39877384971638470265b471260896295631515012340, (packedPaletteRows 9 0x15500aa404d082a821540849804c8812240f044)) [(0x0692284a7583b63a13a474970256a593690588755614917012340, (packedPaletteRows 13 0x55006a4035022e4813220b8a014420a2085102786024242e0a17044))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x03987153374850946278279683a589a750b9465142616021430, exclude, exclude, exclude, exclude, exclude, color 0x97a08462751075434a89308656825098744a786121323932710, exclude, exclude, exclude, exclude, color 0x497b8403703752536176154896b95361ba3ba81102624524370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0874289332b81ba7a5364b690796b4920a6b56755613421012430, (packedPaletteRows 10 0x2b04114208a0445011e601522028841c24121095030)) [(0x07a4685b92a338764517a20856b83196450878725631412012430, (packedPaletteRows 10 0x2b400f4807a0434c026501524068843440a61813090)), (0x046428baa2733974751839680aba919806b478745631612012430, (packedPaletteRows 9 0x158802a8034880a2205102a8604c242a1093030))] [reject 0, reject 0, reject 0, reject 0, color 0x2684402ba7536abb58738213b71975486a78656031452012430, exclude, exclude, exclude, exclude, color 0x487974a2853085413a4650678a780176546ab95321312012380, exclude, exclude, color 0x83a90785a8b92b6647031752967b6a9028b3965121565023410, color 0x12a784949b853b57437158a35694a57b205b78a032121029430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a6584723a470862b3940ba97828b13908b769855621314014320, (packedPaletteRows 6 0x1f00554081a0234a01a4403024)) [(0x479586412956085137253b076969710694782b8aa712343034150, (packedPaletteRows 9 0x178028a8015200a5013240888844422e204b030)), (0x0a24457668b918059a33792a6876b82594760b9a5613451012430, (packedPaletteRows 9 0x178023a085502228085280489044410e1203050))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x03a44a0767b90b57362583a7b561b95a40b7969123412521430, exclude, color 0x0789379185450a76643a9759a5258476905684a112423023810, exclude, exclude, exclude, exclude, exclude, color 0x075859323547aa92964a1073a44720b953647b9112326064510, exclude, exclude, exclude, color 0x320a0754a0871975687495a589a75386204988b112324924310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5ab4308a7608549b256165987386b28b436a04a16912321021450, (packedPaletteRows 11 0x1e40268415410aa041cc01e501724099101c421e1093024)) [(0x2043904637a0b6b568376a84526711987534058a8a14212521b60, (packedPaletteRows 18 0x2f040f8109a805d08266015240b9104c5026241311098842c40aa1807090782854111e0617024)), (0x95a4302772085425896834967a461189456706b8b6123130a1520, (packedPaletteRows 6 0x2b4013802a9201c48221205030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a76396b5a80499a7b11498762465593b1760b870701252125340, (packedPaletteRows 11 0x2e012a8209408aa021cc022480714038901c40a21811044)) [(0x184709b54695a378a13a06487567b23957b61397562412a012340, (packedPaletteRows 14 0x2f1015810ba404502228097280491004501a2101104986054240a1093050))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x62749876b187593458872914563085942b59ba5012361046370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x046ab376278045a7647285b2b452419680ba88b131213053a70, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x183263074982a796a458279a365684a1675987956502413013420,
    color 0x4718aa367983059a2694598305673a10547825786512416021430,
    color 0x8a63440895460758972839576461a2371a9685167a12325021340,
    color 0x0276a34196587053a28a8429678657186359049a9512314074320,
    color 0x52409608739a357482743905482146568391057aa711862126340,
    color 0x97354719a5870864125a828401598940a974646a6a31232023710,
    color 0x341674695a980a86298539670451570253968857a812324024310,
    color 0x2637951486433a875478a8a542456a08795311a39701262026340,
    color 0x0348789443197a06a26a26759857a96a384702966511832023410,
    color 0x85475389971835a296120746854651936478a36a6a01212024350,
    color 0x495623a532840765a74a8607498495027a8616787911323012540,
    color 0x783a42a898520616953094538a5692016a987a476531264014230,
    color 0x254a68706908544719290837658341309276475aa931215613280,
    color 0x63593458670874428157019356a98147026989a68721243013250,
    color 0x6994103a3587839672a862748a09465874a31a345a01262124390,
    color 0x8569072a4395986aa41792a73605510a475697285631412012430,
    color 0x6293304a798556938a576716824651478a039257a801a42124360,
    color 0x03744a6535765804827275386aa89824197609686911213023450,
    color 0x489a590736604735246019843a86a20a35896a717612521321540,
    color 0x24567915737836a93788a519024653086491793a6801242124350,
    color 0x82679534286a0973a943674905a147a10a2967885631525012340,
    color 0x2a38a29774894506134a66954a878751357929585601316012340,
    color 0x7a816247382445a7173a8935169852910a847a495603626012430,
    color 0x05906342263a580485784219764a9389a5640a957a12131683520,
    color 0x67a67a0857805624953024637a519308149759844913212321860,
    color 0x16374675396a52a15474392a169a85a8369208292904751013740,
    color 0x722069854a0836935744815976a8769382a1037a5614925012340,
    color 0x35a07467a2076943685728945189229538a709a85614361012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2120 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2120] treecertify1090_2120 (by decide +kernel)

private def treecertify1090_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2749319a843bb74987ba3a95823a6b50568476575610212021430, (packedPaletteRows 19 0x460806a00f4808a103d02125013220188404412a1207048b82254052d8410c0885804a48252112902)) [(0x9b86b34177484a8b8a75929a5b15ab9065748a765610212021430, (packedPaletteRows 21 0x13a003c804e008ea017404398034a012480d22038a01c480e220710808823c240a0606c20360422c00d4408902)), (0x9574613282836a4b75a1bb3946384a70658478a6a410152072130, (packedPaletteRows 17 0x13c009d004e082701138025a405d0416810f220088234300a1207048b80a13402d8106920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41985b8926340a493a76596a587ba26572683906a831521012340, (packedPaletteRows 17 0x9c002c4026081301175001a105cc022480722008a05c482e220f108b8823c12258104c04)) [(0xa3278089246bb4734715664b5a9b75885b2763015631521012340, (packedPaletteRows 18 0x2b8015a00ac404e022b009340808a0244822109304888124405259012c2026044b01215010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x92473879a86ab6538a5bb56476a20253b87a565110321021340, color 0x287533096b867a8614956426ba5404187593b75110272423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x523604597a714318478a6294a6857819a364694120932032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb285a0678394a9474713a74b68947863ba8601696521321012340, (packedPaletteRows 15 0x5e802f10178209c045e008a900540859802ca016480b22008a054121e0292c80)) [(0x6b87552492430875341b84a6b58b6a42586701a9a731321012340, (packedPaletteRows 17 0xda006c4036081b00575009a405d011e500114058842c40a6181309098424b08258112a20)), (0x71a4862b24538746a345909a789587a368572b955601361012340, (packedPaletteRows 14 0x1f80058807c010d080a501522088a034481a2113048a81253202d8416c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2188904a9ba3357863945b685a4565a0614b975ba410212b21380, (packedPaletteRows 12 0x2c103e0082600d22038a04c300e088ec8036103b0119500ea20)) [(0x2167b04a54363478b5783a857245683a6154b6a89810212021370, (packedPaletteRows 13 0xfa00ba102ca00e4817120088254242a0612c8066104b0125500aa20)), (0x216855767a933748a3498b8a5245609a315676499710212021380, (packedPaletteRows 15 0x46802e821522058905c4402208b102b8485c0c2e028cc8036105b0129500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0284363959875039467a8a573378a54980a9856112412021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258603b67a53768a379598a42465a7b4857b858110212021360, color 0x398aab74b73260857298745ab506832719b4668121324014350, exclude, exclude, color 0x453759a3685b7213847a15b97262b04a73a87b9160421026450, color 0x8134a9376b842654b9186424652653a987ab879020351251340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43267b8573a114a82488b357981670a5742b6a545610623023410, (packedPaletteRows 16 0x9c043d20268117300694034882e281310808825c40a6091101496401302258092a80)) [(0x3728905aa43194864652498a67a451a835796b565610132023140, (packedPaletteRows 17 0x11a003c045e009ea00f4807a103d04224401104b8814c30260905030b6405b02218092a80)), (0x314850baa83991644a2285b96b94a72691b8aba35610263023140, (packedPaletteRows 14 0x1f008f4048980449012440110478423c1112060f024780a3b201d810aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x43267a9484a21b57a87528913a03b8745a9a756110832023410, exclude, exclude, exclude, exclude, color 0x3644736a8798a7192515715a967095346a29456012532023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1289039487a567a23577b591a5629b476359849b5620161014320, (packedPaletteRows 14 0x2b01178043a10150422500110468605c212e089702436805320218108c04)) [(0x2b9747a3386b182a615a8b47857690129768594856a0514014230, (packedPaletteRows 17 0x17c002c40160092a007480ba105d022e808f24008821c300e120304868185405259006c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x729a05763a49b59a41886a75b152812b48a696895640127012430, (packedPaletteRows 13 0xf820bc043e008a901141008821c300e120301436801b080d8116c04)) [(0x478989353514b762ab724168ba143079a4835ab65310232029710, (packedPaletteRows 12 0x4c1026009a8417408898034882221011048881340919810cc04)), (0x1279034ba883a639a877b93168327b298746a4565640121012430, (packedPaletteRows 9 0x178042a403502264801104b8425c112e0494c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1237a799a4863678a49718962a08456792a5856320161012430, color 0x3259a344b8a652987158a6ba810487a25ba8b56110423023410, color 0x3645876b574762411856b87b36403b85a7294a5012132023460, exclude, exclude, exclude, color 0x56a6730341b4521875b186a497a63278658b978020231513240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1399b272a8836943ba928a416a48b0763ba89a8556401b1012340, (packedPaletteRows 10 0xe900f28008823c301e120501456402b0815810ac04)) [(0x1288b36a973a94437987468a921a707a23819a975640616012340, (packedPaletteRows 14 0x2ea0054802a081c902e2817120b8885c4202209710256402b0815810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x831407a68a785729649263857a134896a729565130412021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2436991840657974567b875b8337015869a8286104132532140, exclude, exclude, color 0x194053248754998a3686a5164728387659a5356270121012340, color 0x677059a4b5936493562843158b326918a7b47ab110264027950, exclude, color 0x2970b54394b86b853861287591a863754b96465110252023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x749420856352b6793817409b4585794a3b0961965621381012340, (packedPaletteRows 14 0x1f100f8026a405c900e4405110288454410a2055084882454112a0495014)) [(0x7b9b23968953187b4a37567428a58b908736538a5610612012340, (packedPaletteRows 13 0x59004c103e021f00455004a105d042a8109220088214409a1203048))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7458037165475826b42b675b53943ab6749b864110232023150, exclude, exclude, exclude, exclude, color 0x073b3a441b82ab72478263a9a35850a6b7a6865184152023140, color 0x2a4737295285a784b5b983a195478a7b203ab56014813013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1784234bb75265a8386a7a386195b0589a7424965620171012430, (packedPaletteRows 11 0x5e202e901541069201c88022085102b8485c211a090d044)) [(0x1b4793a824566a483815773596ab50562794a8965620721012430, (packedPaletteRows 12 0x1c014d402e9017420ba085d0126600722098904c4202208d048)), (0xab844327329b165878596978ab6b90589674129a5610452012430, (packedPaletteRows 10 0x2b400f820ac021d202e8087280192004410e1807090))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x438907b492a76a952ba172687a53bb3984765ab65610431013420, (packedPaletteRows 10 0x234007480894034900a440110498485c211a0917014)) [(0x9b8a34754b8226a5ab2648a918a6b0129678572b5650914014230, (packedPaletteRows 19 0x4e800f20138809c043e008ea00d4101a045d010e601124038a01c480e220710808820c121a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2b96073235a75a545a14b65794394ab6274b874110231063250, color 0x5a93b8a82911657487759a32a718372064988b4610325032610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a720a4b30b7973189973ab5b28382957a401566a81421012430, (packedPaletteRows 6 0x168115220b8422c12220891014)) [(0x5b372046a40a8341a5317586965a77a3956808976824121012340, (packedPaletteRows 13 0x7a005c015d402e84174109a045d010a2105104a8483c2126090f024)), (0x9746a4803719b6629a7246588b61a07a94813b835a10212324760, (packedPaletteRows 6 0x2701138020a0254442a20470c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3524a98458b466497658b92b31098b35a2ab665110236023410, color 0x9453837746b3198416587b7528267b93508566a024121012340, exclude, color 0x628847a3637738454065ab5318179045685b990012412521730, color 0xb83057a4815345b929861a814959ab47837a297120342032510, color 0x754364a18a76937538b51854760274658aa8996210261084230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9758046729239ba41728973636b8742658ab0156ba31421015430, (packedPaletteRows 15 0x4e082701138049c01550822820f40459405488022815120686024210a0911030)) [(0x815a0b79239654a7643498a52687a325a6890b366541721012340, (packedPaletteRows 14 0x2340118808c10460086840740459404c9002280510878483c21260907044)), (0xab753b4369069751a3417586964752786a39069a8b24121012340, (packedPaletteRows 13 0x15a00ac045d201684174109a045d0112500f22008a01c408a108b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x24536a9187a46509983a7094525183a0658477a68413212021630,
    color 0x321a47098a4906a79283465747a69897362a05616518321021340,
    color 0x6740a39157347682a6425a69a1984436095785879510232823710,
    color 0x2467978358a13a6483945a3976912a70a74682146510525021430,
    color 0x8927354839542536a189216783673946728545464a00121017530,
    color 0x57a89043a71407856325798a64456319584a02894612312021370,
    color 0x073a9426218738054695856787a96986547306575a12431031420,
    color 0x05271348476529a898a870959a3653895107aa696514132023140,
    color 0x0427895a93649a34167684755a92626738590156a781321012340,
    color 0x278601453a6447385378967267589931a5684a49591023202a170,
    color 0x24370972945a4681965763846a185a586297138a5610253013240,
    color 0x3475018685a756829432694a54a797a34986196a6910232021850,
    color 0x02683859a3a9073a96593a281759684726510726654145a012430,
    color 0x743a20a59824089743516864a965974936a70a285611372012340,
    color 0x1847097384a27a836a495362913a9a29674859545620181012430,
    color 0x0369364a9a5774081485256782a7945983a60a895721631013420,
    color 0x24370185735849a6a495361286a71a973456898465102a2023410,
    color 0x2785569a37694539a67a48624861371804a599a30410212321560,
    color 0x7a39086485079a42163854799875653679280156a621321015340,
    color 0x7996340a47a1a785821462476a583940361897556a10232823140,
    color 0x7a14324a6725489a836752804a98165583617a575601362012340,
    color 0x3aa903788516935472846269a5546569137a464a4710212021380,
    color 0x534a620594a38741463a9827781930671895327a3910612872640,
    color 0x86740543366985275895917432764982a4763a374910121023850,
    color 0x847693276a482932148a548959a76982537601566a01321015340,
    color 0x47029624a98a45a187592876785a96513879a1975630352012340,
    color 0x89037a4685968317534395765a36774629580a896521421012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2128 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2128] treecertify1090_2128 (by decide +kernel)

private def treecertify1090_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x427a88a79b40a298734913904718158b45907266b021353135240, (packedPaletteRows 10 0xa900b404a94004902a440b10466102b0219480ca20)) [(0x2844b301598197a4a31566534702b659307564879081292628130, (packedPaletteRows 15 0x56082a8411408398054882e210b0c068485c122a0615024a60823021d4806a20)), (0x6a5241b9786078429347639074184a9565709268b021353135240, (packedPaletteRows 11 0x37002aa015480aa1055042a808124018900c42214816a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x598833527aa6708675190243834a79068547b4a121162062530, exclude, color 0x61458648739642389542395077591b058746b9a371212021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a48b9825193960423945053468746510678978bb012213531240, (packedPaletteRows 13 0x15c006c103600aaa015480aa1055042a811540489403c40a94814a20)) [(0x50a8064128a194763415a932048746575806aa75b621363732140, (packedPaletteRows 13 0x11a005c084d040a501122098884c24260613014b6105b04254816a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3b82457846059851740ba258392b450a977aba7112313032480, exclude, color 0x2867b2aa353a68b6194710b9673975a9b545659037121012a30, exclude, color 0x7238a57986042675796890a52ba33689a7594a6121135038120, exclude, exclude, exclude, exclude, color 0xab306382548092546a08ab6294569047856b386121143953120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7536b1a72699643aba93534507491b7076548a498521212041630, (packedPaletteRows 14 0x1f00574205a04348802208709098284c112e061702486101b02214810a20)) [(0x9281649367a7a863b3a5134506a735b06754885a5b21172082130, (packedPaletteRows 19 0x4e802708138209c044e008a901742049805c8812281712048840441122057030b8124308218108a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x43b7021569560a892460475568b405a869896971322134832b0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a59193376369948a586a72671a50478657a856401212021430, color 0x1a28245b83495479a3938b17958a68b05ab5a56304121012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4859b025a413049563a53a49782897a176850798ba12123032140, (packedPaletteRows 9 0x98087c0145201a840d2206818330415810ca40)) [(0x06374a2818b3954ab5648a05b3274988b50a695b5612123032140, (packedPaletteRows 15 0x35401a900d40879800ca01e480f220a8845440921209030881253041d8112a40)), (0xa38742456b1056979ab4b578365728417685083ab912123032140, (packedPaletteRows 13 0x15a000c2056042b010d4803a103c8802280909048184c0919810ca40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x736ab25746396b9260185a7958a75708398494a112231035260, exclude, color 0xba3152696b307457b98a05793285769856698560121238321b0, exclude, color 0x08324b9b7a48b09a459a45897153397ab075856121238031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4736519b9283455b6388045392a7836057846b862921172047130, (packedPaletteRows 15 0x36801301098027a40550206600d2801890544202209504808223308298214a20)) [(0x2b5691389647535b8373749802431a9076845865a841212021630, (packedPaletteRows 14 0x2ea013480ba085d022e808d240691004411e180f048a6105304158112a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a9872154663534528376899a37408496a7194610224103a250, exclude, color 0x4891a4b534638b76513527a499b7a5058746678201182062130, exclude, exclude, color 0x763944127b85619b85529475b879056748429a6301162082130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6927831a65b8726a0147895387ba5820769a67b153239093210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25801039b963746872a65473b894682a749604658931125b25130, (packedPaletteRows 11 0x2d202a808330009200c480e0915044a80a0340298214c08)) [(0x14a9392a83574806b96a0679312758a0759a868b5632121012430, (packedPaletteRows 12 0x4a80252012840940479201c421e1815090b8185c092d820ac08)), (0x1b78204b73638a74a6969538019325b0a86b74565642121012430, (packedPaletteRows 11 0x5f002e90174109a043ca00e48151209824540c25820ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x23a887b94a710ab5844790582a4b3501597a560193232523140, color 0x12082a193b3754657b7863504a6b595a9b45669034127472130, exclude, color 0x142886b7565072869378b9193b46279b86ab736054141014250, exclude, color 0x0481a36b653729a1269038b845296b80453b9a5521143046120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437910a5a58697b5813026438a7826589702529b5631174024130, (packedPaletteRows 16 0x4e005e081300574203a044ca0264411104686034112e0617024a6803b082d8216c08)) [(0x043b381a9a789ba729429708a3158b779508b6275641512021430, (packedPaletteRows 12 0xac102520128087300b9101c500e210d102282854092d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x405b587246a153625a390678a6b4786b152746b1023831382a0, exclude, exclude, exclude, exclude, color 0x47287b6a6420b38ab4038a5b513608576b69856131472021430, color 0x042763a8b3a0675b3978a2453647ba756028b65141162023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x346179495743aa289550697891a70765487a856281612021430, exclude, exclude, color 0x2899a43760a83a573065972a753807654875456141212021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a381568b28509476933926578b51839b76507295641412021430, (packedPaletteRows 15 0x57002f0115500aa4055082a82154089a0234a02e2107090b82424091d8412c10)) [(0x123a977a88075b3945868b05a1b782305b4674565642121012430, (packedPaletteRows 16 0xbc044d401a820722098a01c4826221310898824c409a120d05088221c0c258406c10)), (0x09371886328ba9b27a33927b68671b34b679aa595641412021430, (packedPaletteRows 8 0xc205e080302158029a043ca0120494c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b690a1883718a7ba7613708ba354562740863699321423062150, (packedPaletteRows 6 0x17400b840aa105d010a2095024)) [(0x06b71483a943259848b67852a70376a9a07562955631418021430, (packedPaletteRows 10 0x2f40035006a405cc02a501724018841c30120493014)), (0x524b071987a3478b69834b0a392716595a0b8725a831912021430, (packedPaletteRows 11 0x2e8017040b8102a105d0412500d220b8881c301a060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x579647286569304385b1085792b50968738a9ab132121032650, exclude, exclude, exclude, exclude, exclude, color 0x94340b626b83a47a3708a746b7aba7206367856121128032140, color 0x12a75763a8457685b34061b3ab2884967576859032121042730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24761394b68873045a3b7963a2381ab075648ab86401212a21730, (packedPaletteRows 10 0x1704174805a1025021e500b22098484c14160613014)) [(0x9ab8139476a80579325682053956ba40856474b66541212021830, (packedPaletteRows 13 0x13a009c044e0086a00f4803a1055012e600f280b9201c880621110c0)), (0x0a38431a64729408843b778a361576ab657a097b5621512021430, (packedPaletteRows 9 0x11420ba021ca012208910268605c11220497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x21854a745653908a7936742693170756487b996301212421530, color 0x0974742b28496a55a920a848a597a7508932656131153032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0648154939b56724a138736a0b7358928037494bb921126078150, (packedPaletteRows 10 0x1a900f40839402c9012441512058604424160a15024)) [(0x07381589a67975285462650943b39464b709884b6921312031750, (packedPaletteRows 9 0x178081a805520128095280188454300a1217048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0278549864463859566730918a382757b034439112921072560, color 0x368973b7851075952a2a5934695a287698a68b8012213013750, exclude, color 0x79258a315760879892368475a813a79135b6539012216065280, exclude, color 0x8b1027b4234683412904b3653487a365b87a397051152852140, exclude, exclude, exclude, color 0x038767a515308a6556813abb358687ab30943692122710b7250, exclude, exclude, color 0xa86731956b907b3236209581958a0856476bab8371212021630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb9681383730986a76b929b0a43431b508574656a7a41212021830, (packedPaletteRows 11 0x5e100b020b8029a405508268113404698054880a0615024)) [(0x463a15a575b84627a687249803857a3086745b679831212021630, (packedPaletteRows 9 0x9a004c0426008e500310808825c40aa1815090)), (0x87169846325408635913046298579b3087645b9aab21172057130, (packedPaletteRows 6 0x2301118027a401d040e2213104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x253787b44017668503698b4a8725b2087589565141326032140, color 0x3697385605472185294073645376076845a6454181212029830, exclude, color 0x07219957958a32182830b75478328b607965b56341145024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x06895217856873545394a4a6083a246430967a697912121032580,
    color 0x97642851a46089638743720549145270976585a6a821313031640,
    color 0x738a40168739375a25687624350a16a94058647a5941212021830,
    color 0x792680a543903a4619548a1438963a69887a05468625121012530,
    color 0x04a839053567204957293659a718465a768402679811342126350,
    color 0x7325a0514688643a158393450769a47076548948a821162072130,
    color 0x842340952a8967a435a0a7253479845a370985786511192032140,
    color 0x68794031593957132873245809756830568474a9a821162046130,
    color 0x0393147998a285032a6a7235987568a85a7906a55641412021430,
    color 0x74341097683a49327652563709981a3056748598a681212021430,
    color 0x348a1967570859a491382307a597a2307a4895686521145042130,
    color 0x61750338974a569257a2349a068a913067845586a941212021730,
    color 0x8265135437a0a37429376906a825a719506a77485641912021430,
    color 0x48639051a4707a6329754721365a58989a4601a75631292021430,
    color 0xa935271443a70938826793a245164855706489866401212851730,
    color 0x7869253a85401749a5740687595349839064a946a612231013280,
    color 0xa625019763804593a82890a4756735a45897654670122314312a0,
    color 0x744693698309878237a2350a499a745085647587a511212021830,
    color 0x74a9186752340637853190392856368a965084759721142042130,
    color 0x34257018597934684879287594a364508a7566a5a912213031240,
    color 0x752860473268349747935a3806a93860625a992a5614151012430,
    color 0x63468923357908a49570a4563824765580647a547812121012930,
    color 0x18369a35257a7672698034285aa59135708468766941212041730,
    color 0x7392854908531a5a1673849602160a9253687a746901214a24503,
    color 0x8a209675837546a13751873a96936a8047a856585642121012430,
    color 0x4714393a88a305758a6605a723a31870756489875621412021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2180 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2180] treecertify1090_2180 (by decide +kernel)

private def treecertify1090_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3651749628984206b87450479379185a021576895621353031240, (packedPaletteRows 21 0x17820ac025d081a820d408aa0244902e4417120488454412a1095044b81854092a0294c20a6045b01294810a20)) [(0x7283643a61503897594b617568a2b74b568927089b14521021340, (packedPaletteRows 18 0x1f4001840ac0415082a810930039401c88022817104b84254122e089701496104302298092a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0234786996980a452194a583874665a38290516721131053240, exclude, exclude, color 0xa648697423094ab783a276b925b737a59260521135121065340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24783536ab7b8a0476a91067549a8276253b839a1541121082370, (packedPaletteRows 16 0xbc202d4012810b300b92044882e280b12058842c409a109705098243411020286a20)) [(0xa92b41a57384397a2b5630468767b4587b2a535b5601621021340, (packedPaletteRows 20 0x9e0056802b01158021a804d202684134109a0445011e501724018812430020a11024861013020d4808a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x12563b29680749a483a5981a98638a4596b4856302151012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90648647785570a4b3162370152561495b2a6a5b8012393239470, (packedPaletteRows 10 0x2f0415802ba10050112440d10218425c0c214810a20)) [(0x50879a7241b8b4652346536078b291694a0759786012313531420, (packedPaletteRows 17 0xb802aa805d022a600f280892054502a24151109881443022091104446104301114812a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x924677a8643089a718341987aa368a249645656023121012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x560495771583924489260572b617489056694a0312713831420, exclude, color 0x30180537670295a79871482465968a1430a278b215362a61350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b4136289a648a75869a8013751b6395480a627a5612352032410, (packedPaletteRows 12 0xbe004d202e84174107a045d0106500924068812430258094a40)) [(0x0941372ab1748b5a874a801365a87395480a727b5612352032410, (packedPaletteRows 13 0x135009a404d0826820d40889103442121817084682453022d8090a40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29854a36583068984b16975a935472b564456b6013121042830, exclude, color 0x298543912aa06853a8594694538762945a456b6013121042830, color 0x7391bb926452b6a550467b315940219738a6794021436731250, exclude, exclude, exclude, color 0x0a87526a34695695940a789327527a901645676131124042530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x840370189b5206ab56358974b26586a2735801567641321921340, (packedPaletteRows 15 0x1e80230049480aa1025022a4415120b8844c30261097048a818340529808ea20)) [(0x21784743ab597838ab9695474958203269a58b515601321021340, (packedPaletteRows 15 0x16082f004d410a9404c901e210f104788134141a060101486103b021d8088a20)), (0x21774843a899b63826b6b9474967803a6b758b515601321021340, (packedPaletteRows 12 0x2c0416012f005130079404440aa1813044080a4b02298088a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x362859b97247858b61567a63727b83a590b9a17201131053420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x732b20984855a74b1630568768a53864a2059957ab43121012430, (packedPaletteRows 11 0x3f001f010f8049c015cc00a210d0481818440925a004c08)) [(0x0b76732a98738b4545ba30788965a1548a07b2465612152012430, (packedPaletteRows 14 0x2f8013480aa085d021a500724078843c408e18130843824540c06028ec08))] [color 0x018359445997a0824aa8649b4a7278365068156231321021340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x098b32a8574780ba34379ab19a5354a98124b56712152012430, exclude, color 0x028439635b673047647abb93581547698094256812152012430, color 0x431809ba4609a78572ab66a78427869140983b6123643023150, color 0x096773a87985b1585b076b32593581a079649a9221136063820, exclude, exclude, exclude, color 0x9367a982a7b7a055860756438619029378a5b8b121235031260, exclude, exclude, color 0x48910763950784658b957794b262537980a5856231321021340, exclude, color 0x4997427b58603753086748639b30624985a5863121231051270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437a10589ab2986824ab46057914b02935ab885b5631626021340, (packedPaletteRows 12 0x3a401d082e820330099403c4206208310228243b401d840ec04)) [(0x0433781bb97235875969750462b4919206a38a595641825021340, (packedPaletteRows 15 0x560092900d408394044881e280f10878823c40ae181708468245340298414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x41573959ba8473784b492a827b2078359bb9156021381021340, color 0x04293a636584a67a53069a79522987105a7a965114523023140, exclude, exclude, exclude, exclude, color 0x293035aa46587672844a76578192613ab0156b0841325721340, exclude, exclude, exclude, exclude, color 0x2734998aa754327874a85ba65458b372901568b001321521340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16492aa844036939768057818239778206549b745653121012430, (packedPaletteRows 11 0x5e009a820d408a9401c482e20550c078424b082d8116c04)) [(0x04327b9633895a82ab668a04b57141950b632a78564125a021340, (packedPaletteRows 13 0x17808ac01252006809122038a03c481e220f104b8244409298412c04)), (0x0b293168a4875ba3429790658567a295b307a17a56413b1021340, (packedPaletteRows 15 0x5f002b04154207a085d021a5013240888424301a1089050482414110a0284c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa957b327a848ba7308754987ab3245809646bb5141321021370, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x018438676a929304974a549a76a5746795a38b315621521021340, (packedPaletteRows 9 0x15808bc011d401a501124089105c409a1085048)) [(0x0837931849ab540828a57a5479647a275ba3019b5621321021340, (packedPaletteRows 13 0x178404a4045041a811330039405c9026280d10898823c212e0a0d048)), (0x704a341898b2b096a349b8b046b69a5653a891565021321621340, (packedPaletteRows 12 0x7d003e401f080f8207c043e00aa8407300494044140a0915030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4253a158469a66a74936085b6a758457319b207102372132460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b35109aa374398b897457840b972082b57396735641521021340, (packedPaletteRows 7 0x160806a01548089100c40921815084)) [(0x2039931aa844780b58a64865a7b727628359b1566041321521340, (packedPaletteRows 11 0x160826a0014100a021c8826281311098844c409e1089050)), (0x68a013677a527809b4938074564563a09642895a5821321421370, (packedPaletteRows 13 0xda00bc10360086a011480ba1054902a441712018811c212e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1a2086773669a3b97b8281904ba23784654ab3b042831941720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8644953476905a538208147b8a507a98639a623112252071640, color 0xa734894557a1b38127296054566503a2b8169b0021341624370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5978093668b304a7491175682b64983b79260ba8a624121025340, (packedPaletteRows 10 0x17400b8085c022e00a6820724079105c408e1811044)) [(0x9a5710543b604369798469858b472239b8560ba36521721021340, (packedPaletteRows 11 0x46022700435003a40550422811540459400c4092060f024)), (0x9a57108435804a677b346b5a8b4a22375ab80ba76521321021340, (packedPaletteRows 12 0x9d004e402708118089c024e0086a00728059100c40a20909030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a2159b478306438696274bb568289563b202735641981021340, (packedPaletteRows 12 0xad005e022a6013280792054882e2103102786044211e090f044)) [(0x9a5b1985a024567843b367ba2ab634728ba50b4a6531821021430, (packedPaletteRows 12 0xc204e082701138049c013d0822500f22008a02441062049084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3b64295720874412a96578a7395794a68076aa9182131063420, color 0x0247a7a58190439b915ba38b9aa57b9340b9756142532032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1357402958a0849a46356178862a348a75620698a723121065430,
    color 0x0289473a8a6a5843794354569a6a9823210976835611625021340,
    color 0x87449026253568391395706574a58142340683a46791127082350,
    color 0x91574093628429855386707564867364a90288a1a721321041350,
    color 0x196283498374735939a488a17a526a02658795476502161012430,
    color 0x49239a68a37061497845708623157804752937896511526023410,
    color 0x312a97a88640692a539640589485a0893526a7515641321021340,
    color 0x312907687458074aa83a9567645a2287935609515641321021340,
    color 0x08231496a45a56976837a804285a7397082a56575641321021340,
    color 0x548776586829049326a30478a471609a251461a96021353135280,
    color 0x392a84754206584967aa704584a970713a9266575611325021340,
    color 0x2634471958aa85046327805a749a4560362581568971321021340,
    color 0x329a1758845204a9a98644908746508a376256595671321021340,
    color 0x087914783a565a9483945a82925672a609375a735641261021340,
    color 0x244803719a670948a7985a625968137965a40a656511232023410,
    color 0x07561934a9280374a3836a75832562a875460a866541521021430,
    color 0x8a694838442076532a979a84a765920739a861569601321521340,
    color 0x46290a3881690a433254657168a59786382a57097814231051240,
    color 0x276548a99673985a719431506882367825467a475603121012430,
    color 0x8a43259667804739593a8740a6645a057361836a9812152012340,
    color 0x56240826347603953859a486a5972498367a083a7a12151014320,
    color 0x4780041938a5869657370a94a925763a790251565a21321621340,
    color 0x18369573827a3483a7447a95942865267a890a916501521021340,
    color 0x4a293aa960794534675720689856360784a198275613152012430,
    color 0x83109694a074834a89336a955937674a58260a846521521021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2192 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2192] treecertify1090_2192 (by decide +kernel)

private def treecertify1090_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x072a58962376b091a344961a75b84a537b29a6051634121052340, (packedPaletteRows 17 0x15a00bc043d401e840f40889804c8822281112088885c4222208d04838225308098116c04)) [(0x0342885791b450576921679584798b3b32a7680a6512931031240, (packedPaletteRows 14 0x2f0087420ba02249012281308448245c11160497014a6105304118114a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x358942510878a943147096527a94904a3528ba5712321081370, exclude, exclude, exclude, color 0x0469a874737a0836428496a97a6435296870526112321051340, exclude, color 0x8b3040956872386a04a6957b56245a2360489a61123214813b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a69342935085457a67359a6887914a62714b6a5b01213073280, (packedPaletteRows 12 0x2c10460222810d280491044420e205308408285411298112a20)) [(0x3ba50609247085481278471b6a7b8349367b0164a721231683250, (packedPaletteRows 14 0x1740175009a022ca012440d12068844c21260889024880a2b0815820ac08)), (0x3452b9b4739085b4a515a93468861a4186790a866921213083250, (packedPaletteRows 15 0x1e009e90094042940148802281310898812c242e061702476103b0415810ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x834a5147ab06762718a548bb78541685404695b231232063170, exclude, exclude, exclude, color 0x214530498666a5b17962458863745b3740b7940081232753160, exclude, color 0x34600a920862816764817598a5349357a075919521231783260, exclude, exclude, exclude, color 0x342b937a640868658671954658b45937b079447121231083260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a75329bb1779635624492750b8b516509b736459b12314031a20, (packedPaletteRows 14 0x2b8015500aa405508128211408aa022424120a0f04886104304218090a20)) [(0x3709828b415540b65270724a63ab8154a678b6458912313631520, (packedPaletteRows 13 0x178207a403d0226601328099204c881a2055048080a5308018094a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x984755ab34087471b93860952594072684a3426121213083750, color 0x6155a913760768749a9a58698448379510ab572231232083160, color 0x8693a584750b7782a04685bba87610ba525b424121214036780, color 0xa3917567a248419750748929832341986a45868021235035170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x834a9270b8207517b486078575614501ba6299ba4a31213563270, (packedPaletteRows 15 0x46802301118048c011d202e5015240a9104c40ae120b0846818330211808ca20)) [(0xa185bb438690753726947b9526978723856b09366514b21021340, (packedPaletteRows 16 0xae0056802b0415808ac024e0086901128008a05c4222120f0842824240c218412c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8104540632076526a895a84ba9149a8510369ab231213853240, exclude, color 0x32608899a4675546815974972852967034b7474101321532680, exclude, exclude, exclude, exclude, color 0x8ba61639086946ba48a71a39b4320475891b979201231483260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x406b55489813707562a97658837a918327690a766012134234150, (packedPaletteRows 13 0x17a004c082600ae6013280b9205c8816211104828184b04198116c04)) [(0xa84984565613702b509784567532b13079682b6a6012134234150, (packedPaletteRows 13 0x15c00ad0056041f0115804bc01452022811330099204c8812204ec10)), (0x5a94667884715028938049757a5280429567197ab012323134680, (packedPaletteRows 13 0x78105c0135402a9015420aa0855011a204304838185b04258116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a41b394586085916296047a7b5a430b176454a78751232023190, (packedPaletteRows 14 0xb020d8086c0155201e8107404b9805c502e2417110b8811c210a0606d00)) [(0x847729346b5085581169047aab674340a2698ba69021231a83270, (packedPaletteRows 16 0x8c041e012300494201a0834a00248171023842541216060b02436802b0415810ac04)), (0x3584861b6457809a7093a856276541079a682ab3ba21273023150, (packedPaletteRows 9 0xbc005a1024c01a501110888810c09258210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x537b4669208726175798145b98a348b523640a491a01231483270, (packedPaletteRows 12 0x3e00160817010b80269405c902a204d090982444091d8116c04)) [(0xa641488960872b1569752b64563b43901457875ab801232753160, (packedPaletteRows 13 0x15c002c1056042b010780498881c4112204708408284c0c2d8406c08)), (0x654128a950874b165826975ab53a43901468b7849a01232763150, (packedPaletteRows 18 0x1b01078046c0155202e8115280491014482e210710488481c21020a1704848185b08118206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x579a362791246941659872658b9782563038b8b043121015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90673481b4aa878264928b074a4b7597a8b191565031232923140, (packedPaletteRows 7 0x368027004d28069201c422a090f024)) [(0x04189513879a46279a434a7605b96a260a7197385621525023140, (packedPaletteRows 12 0xbc0425200e820940898a05c4226204709088425c121a0487014)), (0xa4b4539173689027b8a0284b5939574985b171566b01232723140, (packedPaletteRows 10 0x2b4015810ac04560092900942059802c48261091048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x872a084a4896a4291604a96583765458a265756131239023140, exclude, color 0x94a048b364567865212ba8427a347a50b61566a031238723140, exclude, exclude, color 0x326a07589407173b594873a75849425a90b8994112523038170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78941346647b26792695a844873998501715650031232b23140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0518276a847429931483a7028b61b7b846029a4bb921363036410, (packedPaletteRows 9 0xb5005a402d0816820b404991014409e088f024)) [(0x5a7ab891379086928572950a76654170365a846a8031232623190, (packedPaletteRows 13 0x179004c015d4006809730009205c502e2417110b8845c41122043024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56820ba9104437b897068a2a7806837b1484979312319416320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x348604a5b74508721b927895a95349b3157861566801232923140, (packedPaletteRows 9 0xf820ac045d2012840f22008825c24261095048)) [(0x279a30a74b504851984158676b829b829a530a5b8743121012340, (packedPaletteRows 14 0x27400d8083a803d2016840d4087a021cc026500d10838815c112e0497014)), (0xb35a4389754a706271a27b8989a540791358a1569841232023140, (packedPaletteRows 13 0x17a00bc8036082f0101804bc0135080e810b2204890340c1a0481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2813035a9407674691782397846719358098756451262023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01389476ba77b08a34791586a9652253b96706185623521021340, (packedPaletteRows 13 0x158081a4025042660131409890544226204909048283c12120611024)) [(0x7ab640733870855a1184956765b822356978084a9a21324024310, (packedPaletteRows 11 0x5e801f010f802aa400d041a8115404b9805ca02e480b220))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x48303075490867a529a4758a8721b9a730ba997112314584320, exclude, color 0x9135071648075598793817389228539670a4686421324024510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0187664a250a7146a8573736583512968054a89921324034170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb379268a4085425b15ab4276a56341348769096a6471232093150, (packedPaletteRows 9 0x17808bc025e008e900340479100450161215048)) [(0x0a7b482831a093145814965a659a837569280b975824321016340, (packedPaletteRows 10 0x1b01154806a0455011e500f240791024420e2097102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7846932a0766518397684ba61413a8457092ba8241312072360, color 0x89604ab947096b73495bab47562516897056707121323532140, exclude, exclude, exclude, exclude, color 0x9ba4a6087a31962049865586141680354a85a6b321312052390, exclude, exclude, color 0x93805629a6817546195785284926a7839085a7a434121012340, color 0x097184baab0853851a79bb9a57329758a071956243521021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9432a074395086186728653a7965814721945a07a451213083260,
    color 0x3674804923607652a187682954a95345948708459a11232073160,
    color 0x0a86353086738727419421890a456590a34879a47611252925310,
    color 0xa736909425a08616a7248975951748241759048a5731213083260,
    color 0x703a547045669a247289375689657361894505a69011212823470,
    color 0x432753968a9a17485a078369986a72a8179656975601523023140,
    color 0x07674389a9456081a84576a939a54623159701569a21238023140,
    color 0x2747530a38489a1644967a52a839486a179501566001232523140,
    color 0xa1459084639557a824971506835760236479868a7621231034250,
    color 0x836a38a740861245750a437897514741025a64596921213053280,
    color 0x3947048164a9572619a72a59048a734093a78156a851232023140,
    color 0x25a013875746808a41978a46526544916375094a0731232623180,
    color 0x3a280489674a575261a95a878653470315682156974123a023140,
    color 0x2387048979a96791a60754825a63438516079156a641232023140,
    color 0x833905746489548a6916a4077a28360a25798a712612521031540,
    color 0x75a907975085428612a4867958a941394867064a8631232023150,
    color 0xa9307389615580245a60841967872a44a02379559512321741380,
    color 0x07904a65a32570851a2748156936594a348706981821231473250,
    color 0x895a25693474807451860a75323a5087469a1963a312142016850,
    color 0x834790a867305232461548677526aa86723505632914121058340,
    color 0x26a4387584906a524408957a739649730a5866525912131013240,
    color 0x166a814a927392584730a651a5968342756a95898901420320413,
    color 0x8793414a608512576246097a6a374301a8695a687951232023140,
    color 0x875480469a4729761024956a789a59613a0581566031232523140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2240 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2240] treecertify1090_2240 (by decide +kernel)

private def treecertify1090_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3148a79b864457697949b0518667b8329305b8750621231531240, (packedPaletteRows 15 0x55402a6017280a8a054482a221510828821421120a0904886400304118114c04)) [(0x129b487946287063a753ab07516543b7b09526850632141514230, (packedPaletteRows 15 0x46100a8407410b9804ca022481512048824430261211048a8124b04258100c04)), (0x4789164b52807694637809b62439458a3501b8752612132035140, (packedPaletteRows 16 0xbc4056011e900f408aa024ca0222215104a8421c122a088d024a80a5320298214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0648427581a90637a68167a985ab95725867390b7a21531031240, (packedPaletteRows 16 0x3c101d081a810930059402450122409110488414212a090502446402308118206c08)) [(0x0b219483495201658b3793685287ab648576910a5631742024130, (packedPaletteRows 13 0x17c00ba4035082e821740499803488262413108784844121e0614c08))] [color 0x06a845352827b715ba18a67044783590a825b56342131013240, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1683398a277869378a20a7394a9463791a68456042162042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0329982530b1658441867595b489879532b0a65742131017240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x90a86b426a39043b4a74629758749a8173856905b012132732140, (packedPaletteRows 13 0xd300689034420620950c0a8283c122a088302456105304158114c04)) [(0x238b9a76b10a48756984705a92894b7a370951850641232523140, (packedPaletteRows 12 0xac021d400e900740819205c8806180d0906842240c2a0492c08)), (0x41b720a9638b75b78698a9670569ab4a045862b50621241541230, (packedPaletteRows 16 0x3c20260806900341039201c502222070c098421c140e0915044a8121b080d8206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x745867b2036193684529b08416a39b04687aa48112732032790, exclude, exclude, color 0x46a9a88205917a642187469594686b5394807b8132352052310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0364857954128563728344921a0b176a4b08a67a5613782021340, (packedPaletteRows 7 0x4d201a5011108b8824c30261097044)) [(0x87a7430b41393b672b697158960339b8565928750601421521430, (packedPaletteRows 14 0x2340118808c2016080a840f408498054a02a4815220489024412e1217084)), (0x9a87473341663085286b51580793b23677b824650601421521430, (packedPaletteRows 12 0x9d004e20270413808aa8055200a8415410aa0424c02e090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x784942521b85436b891468975b576325867096a031231031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x193928764a8ba4038b46970649814560836295a5a6231210123b0, (packedPaletteRows 11 0x3e041e821724039105c502e180f09078285c121e060f014)) [(0x3890a97b546278497462549708636851826709550612313531240, (packedPaletteRows 14 0x2f1015500ba4045082a6017280a8a054482a2215108188214302e1203084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1754796938834a7981350756294a81a35078356242616012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089717449683620a24953567486839775283960ba312531051240, (packedPaletteRows 2 0x12900f024)) [(0x02b6974643518709a592b5684743ba63985726078712531013240, (packedPaletteRows 14 0x2f40158202a405508128113300b9405c902a441311098841c412a0615024)), (0x0a69184946b36a0228453568474ab98852739607b312531051240, (packedPaletteRows 7 0x5540269015420aa021488261207048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb2457654173920b74b086459a64760a591277a1132513036240, color 0x8a9794761538432865168574a57265283790b5b041621021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b70473a92664ab59b525a0b978a4671b9a703650612312512340, (packedPaletteRows 11 0x3e800f10118088a0424c026440912048884442220903044)) [(0x3b67703ab24480a5895208496a9a48119a68b3550612312512340, (packedPaletteRows 13 0x78804c203d402e8213408694034881e280f12078883c421e2093048)), (0x396740b8523ab0747462479b5aba45110ba793650612312512340, (packedPaletteRows 8 0x8c40452026810d28069204430221211084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94803a3186a074262117a54687a985365870585242131073240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a342b99a4850b793b1b1874a5675a9859673a051623121052340, (packedPaletteRows 13 0x178107a1035020e500f22048a014420a209309088422412220497014)) [(0x3879a40962b475689b54706893b56181029b67550612313531240, (packedPaletteRows 15 0x260422a0174088a0254c01e5005240a8a054482a2215108a8821430121209030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8490a76290634728547895aa459825967a30536131231051240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x218963a7a544976364a2580741a9a367879253653501231091240,
    color 0x0286a687612a9405357945397a684588145972094712313031260,
    color 0x04287a9359aa6402783644689a9a7286958732052113121065340,
    color 0x968010827453a4763264056a2786a45743510985a512132738160,
    shareMany (0x92778a9ab34539846a1b1978a56a8473256789051603121052340, (packedPaletteRows 7 0x26082701054804a08150212500f220)) [(0x02478b4931ba98473a51697a4859a62825976b0b6531721021340, (packedPaletteRows 4 0x2a105502228095220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x2170046a36885791a8776a89423495a983a761056941232523140,
    color 0x08a77496374209952a319365a8a8157249a157045631626021430,
    color 0x81070a4a74306965492965718a74385326957805a921231831240,
    color 0x374984a3597851625a486029a718976a563709152001232163540,
    color 0x0863a3717453248a897a475a98039a15740965145621528021430,
    color 0x265807a91a6309487a839a59876246589315760647132120213a0,
    color 0x02851945a1334708763a21576868a72a768295092943521061340,
    share 0x7a68b8923618651447301278959b56735b470865a912342052310 (packedPaletteRows 1 0x1810),
    color 0x7a529069a809532874a019467536574a482569364513281381270,
    color 0x02378631aa960428947147698a85697765a823059a41321021340,
    color 0x28934086a728763536a751967308a5394468a2557402141519230,
    color 0x389709529544638a63714542780946580637951a7512162012340,
    color 0x68850a44976a09627432958a46974382a95378053612131015240,
    color 0x95380a68324762897534731608a48752064739556912191054280,
    color 0x324784974186a323956168594758a79a963528096501721021340,
    color 0x253804975a748649a16906721573159649a8073856123a2032410,
    color 0x4286934170967875384908a5466791228706391a5613525021340,
    color 0x4818a81520a764752649647a8164759296375805a732131093240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2306 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2306] treecertify1090_2306 (by decide +kernel)

private def treecertify1090_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x367529379860a764a34145a39b82a7392a567465b810124012630, (packedPaletteRows 9 0xb28088840414220913024180a5b20118216c08)) [(0x2844379a7289a5b31950158b76b96287b54a96545630121012430, (packedPaletteRows 15 0x47002f0107500aa40450822808928038881c421a20530c0a84804141e0488c80)), (0x132827aa743739486b9098356198ab5b92a874565640121012430, (packedPaletteRows 14 0x2b10074203a0444c01e4805108a8485c21020a0f048b82234092e0284c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2749843768a6594201b79355893785b24645669130121028430, color 0x8975a6652497a3674a8396526485157480735a4012123012760, exclude, exclude, exclude, exclude, exclude, color 0x3a974a48b20576a85328947a782b6738a521556140361012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a362b77523046b184a19634873a45787b52a9765620151013240, (packedPaletteRows 10 0x2f041548069101440a21081050b8182b20218412c10)) [(0xa329295734bb8619863015b9378b6796b25484565640121012430, (packedPaletteRows 17 0x15c007c4056082b0211808ac013d200e810f280288424409e180f08408283405218404c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1574b939a20647a8b1b967392635621894b65a52301a7072130, color 0x4237a93a84a8794608936478276961928a9b756110623023140, color 0x98b36542378517642749568169b7716ba0687b5043512012340, exclude, exclude, color 0xa327784b08391b5313965b88562928956764556470121012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x927a5877b3a905815b310ab689b63a7608ba74560b32121612530, (packedPaletteRows 15 0x4f002304138084c0115200a810b300891024408e0a0d04468122308118208c08)) [(0x2985346a7039a617539b13795a896277258464656540121012430, (packedPaletteRows 14 0x2f0215480ba084d012e2207108b8485421020a17030b80a4308218214c08)), (0x5208369a46807b913681b50734b784a7a64b84650432121712630, (packedPaletteRows 12 0x5c202e081701054809a1015020e211509098183c09258212c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x43988a2708456a69a6278945349771a38597265110a32032140, exclude, exclude, color 0x7291a8a3359948a60263b853859a84561a65256410192042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4569164763837a9b8a427027a48b9b428a693ab8b810217021640, (packedPaletteRows 11 0x1e1016a00b4805a102d0416808724069101c50020a07048)) [(0x2387ba3a39665a987859609845739731674a24655410215021630, (packedPaletteRows 14 0xb40158802c105d401e8411300b8a05c482e2217108b8815424061081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa5736553026472974163b7a95798b965a49ba46140123023170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1477b32b5963a94319b504786b94659361758525620712012340, (packedPaletteRows 13 0x9a00ac4056082b01118021a04349012440f108888104142e0913014)) [(0x925a8b4a35b0b7344736a7596bb46793765901896512a21012340, (packedPaletteRows 15 0x4e800308115002a4025080a81113005910045022241111088843c242a1089030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x755896280374628345427966941837459894bab110232031560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83b375194765746125802435966b84a1638474aba610282023150, (packedPaletteRows 14 0x23100b8409a401d021e6013280b9205c881e240f10878814c21020a0b048)) [(0x837b946237505476625a95841b4a83956987016ab712231013240, (packedPaletteRows 16 0x8d0046200308098088c014d402a820740499800450262413102a84854141a0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47366345908753274588207a69a36141579a395ab910212a21580, (packedPaletteRows 11 0x26042b01098028a083d0202480722068903440a21215048)) [(0x95ab862470467a253943a71b987649bb8257418a6710251051290, (packedPaletteRows 14 0xb04078105a045d01226009280a91044500e2211108384804142e0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38b95ab9265845460462798514ba476135a846a12031201b390, color 0x157634068977a1386857a1485a24278560ab5b9423321012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x23894236751a38498647501673599a77926184565a10125082430,
    color 0x2487aa487230389419368169a7a695797a6485466530121012430,
    color 0x4285a393147a268975803645798975479a5289676510123023140,
    color 0x3295457a739a35714a8107384968a4998475a4568602121012530,
    color 0x58292484672a457936501938649736865a37238a7a10174012590,
    color 0x1727a393948457486120354a895698a9a26718a76520163013240,
    color 0xa9157a6450274653248384179a4762827a5966958610323031540,
    color 0x12a88769335678a9643934a5018734a60a4585464002121512630,
    color 0x24963a551988a374685490368a927981675a4456a710212021530,
    color 0x753a87451399463828476026147595a486539639a610282021370,
    color 0x0234a6541382760959a74a958665984786a208619813521021340,
    color 0x788a264397501758269509a64746a799426a8a486513231013270,
    color 0x457336a299865a61382067984589473287193a785a10215047260,
    color 0x2a798176336a7898365839a502a51396895a75464001212521630,
    color 0x538937a47160846a74928a2498569a6472839a756510235023140,
    color 0x876571838a40693552376295a784654a417964399410212021380,
    color 0x244a06739a580954a37689387578396986a4065a5612121012430,
    color 0x857459aa2434a5383640371695396272a56789786810121072430,
    color 0x17843099387341284567298653a5378654a904655901212627430,
    color 0xa7946854748a73293810264597761a53561485a38510212026370,
    color 0x3a7298945086a3a19731378a96928652674856545640121012430,
    color 0x7537617a4690859268a2384975a81938564704655a01212921630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2308 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2308] treecertify1090_2308 (by decide +kernel)

private def treecertify1090_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa69504716a448639b5883b650a78520158a493499b21213021460, (packedPaletteRows 10 0x2b004d4206a045c481e0917024280a3b200d820ec04)) [(0x365548716249a6577960b795838abb71a8052a822421313031690, (packedPaletteRows 15 0x4e100302095006a024c90122809120088824411220530c0b8424c122e0496c10)), (0x127b0ba789663584a65398750195780a42b764565642121012430, (packedPaletteRows 8 0x3a083ca00e220709068241c0c220494c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0679b5263a40845718367595ab24b5a7607648ba32121012430, exclude, exclude, exclude, exclude, color 0x9874b67954a03a472a0958b8a90593ab8736560131212521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb1a304a6851963a279320974a54658539a0617355641262021340, (packedPaletteRows 16 0xbe005e202f0417810bc023e00a2809110498604c12220891024880a43201d8412c10)) [(0x216759a3ba49b7ba398a8b790245607831a4689664312120213b0, (packedPaletteRows 14 0x3008940859803c8816280b120588804411620490489822332019840ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8a478a37308293b602694b74566013b78597556151282021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x198b309520948aa576484369b16b32a4786904657032121a12530, (packedPaletteRows 10 0x16900d408b98004902e440712058602c2122060ac20)) [(0x6ba508776396489354680359a2a751b92a0864892721213031b50, (packedPaletteRows 12 0x4c015d402e90174201a024c881e180f09018422b08118208c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x62793a7a3879b8165ba9563ab51b57209845659032126012730, exclude, color 0x3465a715469a59487923a5b2ba90158764689870213130416a0, exclude, exclude, exclude, exclude, exclude, color 0xa95427152360a9b84508b5286905b698a4789b4321413031a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8b76314763894b6294a27409ab4b7b9a0769ab5631212021340, (packedPaletteRows 9 0x138021a4055021e601128089103c408e1803084)) [(0x08b4397951aa83b74259a297540b7a910857a6785631212021340, (packedPaletteRows 9 0x17a00ac202508228211408b9401c480e2053084)), (0x01673b8a86b24a9382a347b8a40649bb018799a65631712021340, (packedPaletteRows 9 0x138024a0434901e2207102784854210a0a17024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x986a47a3692511823a25a687945635486176857001342124390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x510bb27838a74875322b189044657419a5a439a031272451380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a6b0bab31430847823752865b45a1873ab609a65641212021340, (packedPaletteRows 4 0x7c0145080e4813102)) [(0x8b955a0a41779643325a62b5a74651a3760b46390701212421350, (packedPaletteRows 12 0x8d0046202308118208c023600ae901740899401c880e240f048)), (0x7a680b3b31430b76827a42589b4581b8975309a85641212021340, (packedPaletteRows 9 0xfa007c0155402a9015408aa0234c01a4409048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0158964634a2560979587925a6b58368a1740a474921312081350, (packedPaletteRows 9 0x15802ba043c880e209310228605c12220607024)) [(0x0868479739a563a89b627a8503b41156029ab34ba912217017680, (packedPaletteRows 11 0x450212600d2805920245012240911048821c40960905030)), (0x0b48a8b1356265076a785762a47483715b4809425921312041360, (packedPaletteRows 7 0x55402e821740838824c40a21207024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7598739b4830ba7b752450a894658639a7a696a1312120213b0, exclude, exclude, color 0x7980656280429367435976b647257481905b8a9121313035260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a97840b4045b8697824809673756168792b52565021313631240, (packedPaletteRows 12 0xaa8055082a82154081a025ca0264811102b8480c21020889030)) [(0x729a85456607a9b34193980746465057641a2187a612353032190, (packedPaletteRows 10 0x1f041742089805c8822281112088820c40ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8679464a3015714a27782459382671893aa585a012235036140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a791645a423087946538923517861892647a84a6503165012430,
    color 0x34971688a542037673506a5789a75548019239546812126034170,
    color 0x683786a12954933976220496584569a134857a575701212081360,
    color 0x2109680769a035a87a5a8675924565a3917808539431212721360,
    color 0x268a593831597aa5376940a65245616a074983747001212421350,
    color 0x027539a389a78574a15526790845689307461a861661142042350,
    color 0x79358a8270a6548153619a0537378204967a86475642121012430,
    color 0x2a6509a38497345a94687807459245896705aa785611212021340,
    color 0x0458a3735a67a948896a5635890754280761a9761621123023450,
    color 0x0884635154639a877a53470a484a5a317806592a5621612021340,
    color 0x294a981567267801496014789586530529486785a513237043210,
    color 0x83362a04a6098359426016357a984a20485397a14715281591260,
    color 0x356a8547992068a82532085179465894a31761797601342124350,
    color 0xa59809a23157645884723504193a43a3768409246912271071850,
    color 0x7883364951a249a867459192045845795763aa275601362021340,
    color 0x48950987a5230769673a4a2389865297a6480a475613161012430,
    color 0x6008896732437246a3525408a9a755687a04394a4912171518620,
    color 0x168953a67947482a7699246a5845634871950738a501212021360,
    color 0xa67504628309755371969357a84562791a8609488a12123032150,
    color 0x8234913a609a57a597690678246787850963127a5641352021340,
    color 0x965a0658339a84a29532459a064651a3796487848701212421350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2312 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2312] treecertify1090_2312 (by decide +kernel)

private def treecertify1090_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x289472694683ba9714ba3b87b873607b824a96a45630121012430, (packedPaletteRows 13 0x58088a1055041e601328078811c302a120104418182b2015810ac04)) [(0x127b9a338b703874a68856b1793b66284a9b74565640121012430, (packedPaletteRows 11 0x15400a900540899804c482620470900822540c2d9012c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3145b7268486183465a4745687a071b368b7679012232035140, color 0x2397468b658591ab9b367a752304792b6565a56430121012430, exclude, exclude, color 0x7293a7846b015baa842574b45b6785397a6b856130312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a9597a32530874ba828b754872b8b3a7490b736521541041320, (packedPaletteRows 13 0x34804a044ca016210b104b88154302a12050306640230819810cc04)) [(0x01a5b388496a077629437a65275a9496752a09b56531421021430, (packedPaletteRows 18 0x231005808ba800d202e600f220b8a05c482e2117104988144300e121108438181308218110c04)), (0x08b27354326a08516741976a6a78236495780986b742131013420, (packedPaletteRows 14 0x1704138025a1045040a4415140788154302a088b030b6405b08158116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x192627ba5b389738a94836ab79b56078a24694565640121012430, (packedPaletteRows 11 0x5e1007041348039101c480a21170c088480411298404c08)) [(0x14293b68573a9ba9354b638128956058264b96b85640121012430, (packedPaletteRows 17 0xf840ac1055080e600f24078a054480e210f0c078283c12020895030a8123b081d810ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x24a689367905456a83157394317a715648b5a9a010242721630, color 0x876354540978325386986a4a76436195a7749a6110232021580, color 0x21647b7b93a86a8493a721a69b07a1846b8ba56340212021430, exclude, exclude, color 0x46576708649378461a27975b83839145a6a25ba210132032470, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27691b4976304a3b3847a83a62a3879b847694565610212021430, (packedPaletteRows 10 0x2b01134807a085502062111090882804112e0497014)) [(0x186973b284304a973754aab531b3a2594ab874565620121012430, (packedPaletteRows 14 0x2f010f5008a0845021e600d280692034881e210f10298420411260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x026a7b47b9394013878a67b9245a782ba0ab956114623032140, color 0x37a5532b4694341376167585a92767ab5097bb6024121012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5288433264049759b57586491768427169a696b130215013280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb563461153886a34324ba28a1698b04756983a8b7a10252025410, (packedPaletteRows 6 0x2f101780449804c42122041044)) [(0x8575679493827386314b218249b3a03647985a459620161015720, (packedPaletteRows 11 0x460096900928029203c881a240d108a8815c12020887030)), (0x1969834274a037584865a7a56136ab5726498a495620121012430, (packedPaletteRows 15 0x5e012b00515009a404d042e809130088845c4122205708408223c0c2e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x39783916b543a8954a5487646520a5783ba786a021621021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9b3268a1428b157a473794b6190854ba32479741203a7032810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81599b7a3540ab367a43a75926357476a9250b466521921021430, (packedPaletteRows 12 0x8d0046200308118088c02460086900940408a04c42120887030)) [(0x231776ba3948461b498986a2b9a370a74896b6895610232023410, (packedPaletteRows 9 0x17808ba041d0106501124078903c40a20901044)), (0x8936027218960834451167587b48952ba3760a79b934121062340, (packedPaletteRows 9 0xb8048c014d041e810b40449102c4116108d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a68756939b072593416857983a25b29a680b717a13821021430, (packedPaletteRows 8 0x2c102501226015240a9105c408e180b084)) [(0x8a2513a9b07853b48325489a3a7947208a69349b6b10271971250, (packedPaletteRows 10 0xf0111802ba102d040a500124018812c2416060f024)), (0x9158847a60a459725a33786926a93476a5280b466531821021430, (packedPaletteRows 11 0x4e800308138049c011502022811108b8815424121089024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4365996218aa3187a587159382756072495689876510423032410,
    shareMany (0x8195b4394a7a433729b4b56a265a972396b50a366501721021340, (packedPaletteRows 9 0x11c008d0046202304118088c024600869017410)) [(0x97543b5b2388648147318576ab2952798a3503a75604121012340, (packedPaletteRows 8 0x9d004e202704138026a4035021a8097280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x17473a883250a647589a368192653289645a76975640121012430,
    color 0xa969827734573a3186513867287950254689a5466540121012430,
    color 0x87252576403645673484928151897346189a5a969a10132032670,
    color 0x128958a37376849365aa75917693a02a695485476540121012430,
    color 0x37465629a4801a47a45738265979a8627398a28a6510315012340,
    color 0x3564863a14907853423a72859669a9871645a79a5a10212021430,
    color 0x0729a58419a6370234a59756856799a3468705617812431031420,
    color 0x34480969761805a42a525876568317a345680a986511232023410,
    color 0x8549678a237a542137a786145349802648953a619410251036270,
    color 0x0258a1693937042a3673a5898975a7489a250a786541521021430,
    color 0x5684982274938a456a15347618a39670937862557510231019240,
    color 0x7245246875a347591a938a86059837669284769a5603121012430,
    color 0x25379847368029146491781972456567a1834a864a10352025390,
    color 0x493872124698a56736465847a6853027819535399710124032160,
    color 0x257a073624548941386168578795aa982375058a9634121012340,
    color 0x76394953702874248a65a6318a536682a5937958a310121025940,
    color 0x28745843909a374198617a5397a28a26954786a85630121012430,
    color 0x8394718790643a4a35639578576a974586290a956521821021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2320 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2320] treecertify1090_2320 (by decide +kernel)

private def treecertify1090_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x083194b45b7a096293897a54725ab296517b0b735641123023140, (packedPaletteRows 14 0x2f00515008a4045081e811140469104c422620470902822340c0d9014c04)) [(0x092a753658180924639ba42843a86186935a0b765641152023140, (packedPaletteRows 15 0x5e009ea0134203a084d021e601528078a03c4412210f104b88134242d8206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x039a7546b8b705b89274b93648729152986709385621153032140 (packedPaletteRows 14 0x13010d4803a1054c022481522078810c21220a09048b8122304298114c04) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x537954789a68a51026974634784a925378248a8021131032560, exclude, exclude, exclude, color 0x4810a8a69745835770425a6897433710a865956221135032140, color 0x471ab97ab5a013570815b7a369903746b269256221435032410, color 0x07ab94489475a75987b042948b152078b983256321153032140, exclude, exclude, color 0x691ba14578974634627098b24620796158b869a521353032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b75369a971284054989458372674b917865083556211b3023140, (packedPaletteRows 12 0xac401d402a9017420a94014901e44150c0a84854210a0913014)) [(0x0b14785357b2894a45aa92046b87a356b109592a5631132023140, (packedPaletteRows 11 0x560412841740879803c501e220d104788134211a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x017a78348a824659655970268a3770198a29556431132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0928384b417471957a61560982876a246309769a5631235023410, (packedPaletteRows 10 0x2f1015804ba403d082e50170c0b84854212a0895014)) [(0x0a487968351253079475738496b46168394203456921125028170, (packedPaletteRows 9 0xf500aa4055082a821540499103c422e090b030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0637a893158a64898679a15a792593746074619521321027380, exclude, color 0x0a846a847678a25472405969743589107a69556131232023140, exclude, color 0x0b885391269486738506739a371739602494539721125625180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28740a8973110b644b664b82a34b93b196780b875691232023140, (packedPaletteRows 7 0x560222901140899403c880e2095048)) [(0x491704838b620b7a7a9b9718a5169837a96b069b5621832023410, (packedPaletteRows 8 0x4d0026201308158084c0226008e9003280)), (0x089a374a831728044272b9a56798b13b975a0b9a5641132023140, (packedPaletteRows 10 0x2f00554808a10350222809324099101c421e0a0d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a1805a76375946398394a052987a906218a7b585621123032140, (packedPaletteRows 8 0x4d0026022f004f280b881442426108d030)) [(0x49182857a036a5864a7406953976460591738b575621132032140, (packedPaletteRows 10 0x2b02178029a1055040e810f28028881440aa0615014)), (0x38480ba91a4b76b46279840a7936810a973856525621132032140, (packedPaletteRows 8 0xac203d02126013280986054122e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1947a9ba8397658a746b1298baa23786b035656043121012340, color 0x0a564bb246a75617806357a38b2305a84958a8b312241731260, color 0x3a808a4774879584b9503b97252015a98795756121323032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa378840897b29b6b81947947b272b9368015656413321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42395841758214a678046a5278a363a1968576955601732023140,
    color 0x095a43934781640a653a7184871a562489750795a821263063210,
    color 0x06583a6847120972a27496a8a93471387a6909a85641132023140,
    color 0x024a6a5578397a4677250849983463789605aa925611162032140,
    color 0x784831976027a86a93a90462952742065a978a395641153023140,
    color 0x0768a69149342a05857932876a79a585789602a35631152023140,
    color 0x071895aa4894260562725947a8a6773a819508975631132023140,
    color 0x0568a34348112a798677965a791684370a6989a85621432023410,
    color 0x378446058a7905a6662479857685419583740a590a21132923160,
    color 0x8973672a404958458304a269a5247928051372785611356032140,
    color 0x3589a17a50276868474603959a7542098657aa835641123023140,
    color 0x95a803443711075a685572864a34a69761a984078921632023150,
    color 0xa228347139a456978647a304826958a7582a69765601153023140,
    color 0x3698894431a07618641208594a73a75a06983a465912272073610,
    color 0x377a46884911259a2562567a98136634a5078a575601832023410,
    color 0x692a436387157a728a38056982a59175968a29585601173023140,
    color 0x95a80177237498649743860549a652085a67983a5612213031240,
    color 0x7208613459084a89a29a5864356a7a83791506795641532023140,
    color 0x25a3413789a16568739a740572684081567928795641263023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2336 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2336] treecertify1090_2336 (by decide +kernel)

private def treecertify1090_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x467538613942767abb824a968a39406b18a97a279510132028140, (packedPaletteRows 15 0x27002f020d40859802ca016480712038825440ae1217050080a3b201d8116c04)) [(0xb87a4272a5876416561437a834a980538627993a5620151013240, (packedPaletteRows 13 0x11c00bc405e042f01178049c0124c012240d1107824040525900ec08))] [exclude, exclude, color 0x3852767894175649b86479ab48043526b949bab120231013280, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a372b98995b3976a08673a1b72566254a7b94565640121012430, (packedPaletteRows 12 0xae005e0222901540839101c4822180d08498240405218206c08)) [(0x46853968a17b2b14802ba947793b8b37469a8a679710232023610, (packedPaletteRows 14 0x1380098084c01350816600b24059100c1406090101456102b0415810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7253869447a8a7450394856245a887562a651a6110323021740, exclude, color 0x2a57863b07aab64550782873ab4071863964bb8113232021650, exclude, exclude, color 0xa356940783154b10895276893585a0b396467b9224131016420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x361a49824b67ba89a72017b365975a8b6791aab35620193013240, (packedPaletteRows 13 0x118204a8035081a8109300294024481222091082860440c220481014)) [(0x27974563825a84816a314a796569487026578b595630121012340, (packedPaletteRows 14 0xb01178027a40450812600728099204c88122417102386054122a0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4b1794234a379a5b9375ba4987210b781989a56120525012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x258534a6479178a38477902a4645607963518b689a10312612340, (packedPaletteRows 9 0x11a002c40160096900b4205a081cc02e2055024)) [(0xb59334b248a1877ab488702b494560897351a629a910312712340, (packedPaletteRows 9 0x178046c01152016840b41099404c900e240d102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4768655ba4376283a5b28466b80847395127ab311053201a760, exclude, exclude, exclude, color 0xa7309461589a237298468297a51893a65082a28145312071340, exclude, exclude, exclude, color 0x947bb37a1966495331b695779a25674b80a8556820421012430, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x29664538a457695bba942436180ab35146a588b110232023590,
    color 0xa8b39853a7221754158766957a723a958095bb8440131013240,
    color 0x9b6265496788a7410954ba84757184635a4785b120132032190,
    color 0x3a619b5ab5268943158675a389896734a041975220831061420,
    color 0x1827a9b7833b593b45082a1485b753a879a9256240151012340,
    color 0x601369489357123548815475469407a86ba95ba120362829310,
    color 0x94629873596a875453678a275384672590156b8310421012430,
    color 0x7836ba472b5b6957a563858a19015837ab95339120812021760,
    color 0x9ab84397765847535489b6745b32576890156b6210321012340,
    color 0x275983176486341b8a51876a276468375a205b6340121025340,
    color 0x7392959b344868167417809684b986273ba7856023161012340,
    color 0x46331858b72967a8598597664507961834a479b120312021350,
    color 0x49a275ab943b75730458653b8479068143879b4120a12812750,
    color 0x473389648a59576a05748a45165a14372626767120318021390,
    color 0xa346843a751631b5b163a589ab4582967091b16270241074230],
    shareMany (0x59276313489167842a84b1564ab9803a824b9b647910235053210, (packedPaletteRows 12 0x2d002e009aa011220a88834421a2095090a8280c122a0601014)) [(0x714b02a3269865a5b9186ab468b592359ba60b585694321012340, (packedPaletteRows 10 0x1f400f8807c083e021f008f80239404490221811044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7b4682311764b83841957a65786a8b742053a0b210263a43210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84a5198362379327556374186483902a45869ba67910521024a30, (packedPaletteRows 10 0x23004d408a98054a02a481322018900c408a0901014)) [(0x359b48aa61492431b62794a8864370861739bba67910232026140, (packedPaletteRows 8 0x5a802d0816820b4085a025421220901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x29653165384671a25a87962489a7401387a6574a4710532023190,
    color 0x14a332772549893a50794a619568aa479652868a5620151014230,
    color 0x69352567457a3864742a9561a9814017493a874a8a10132032760,
    color 0x08983a657934314681475869256975326987067a7a42121015340,
    color 0x167884a97323485489302a94514a526365978a956520161012340,
    color 0xa96583472839753659258a76244560176438923a4710412091350,
    color 0x06749383125a686593475638837a5485697205912a12421071430,
    share 0x3b78a71549b4572a92156897b963197ab38508a56510232023410 (packedPaletteRows 0 0x0),
    color 0x975449a638942a875a23786468a137108a5693560310212621540,
    color 0x02579734aa3819648418a697289678a7296309656534121012340,
    share 0x47a5238836974a9a527568479134a95629a53805b810231016240 (packedPaletteRows 0 0x0),
    color 0x1a28389936467a72936845073a57348471982465a501216024930,
    color 0x588649a3479258632780267549456951367a8a767910312021340,
    share 0x633518491b726a76483a9571a2769572b6390897ba40121025340 (packedPaletteRows 0 0x0),
    color 0x9a35634832659a4757682543487a10419786a298a710612012930,
    color 0x467853956a37352a7048135629a46637a42899788a10121024750,
    color 0x297a68273389a14731369a58983270a5846976745640121012430,
    color 0x8aa13346906598a744179a8679582638579201565627321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2368 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2368] treecertify1090_2368 (by decide +kernel)

private def treecertify1090_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a73469b89a1780567b95287414982a27398a82a56133b5012340, (packedPaletteRows 11 0x5e20030217480aa1025020648170c028420c121a060d024)) [(0x87b2093a3270716496a4a5789169a45389a701255614362012340, (packedPaletteRows 10 0x2308118088c0125041e8117300a9405c900a2207024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b490238437631a93862957b8aab5086457911255615462012430, (packedPaletteRows 14 0x1f0053500ba105d0126601128098844c409a1805090682404110e0601014)) [(0x17b345787290586441a9240b7562920b9317aa9b56a3315012340, (packedPaletteRows 7 0x4620229013410b9204424221093030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x986a245b7a40b1794797085b2ab84302b58191565613327012340, (packedPaletteRows 13 0x138089c0145082a600d280692054502a2415110388254408e1089030)) [(0x0b73458689447b0598a82b9429476a52938b71265613351012340, (packedPaletteRows 10 0x300975006a405d022a808d280684834212a0895014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b87693749036a4b180a4792b34a649058329615312231821670, (packedPaletteRows 8 0x7a103d022e50092408890444222204d024)) [(0x0b98a3b374607527652a043874819190468a7689a713212421630, (packedPaletteRows 10 0x1702174205a085d022e809130099402c4416060b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04739656b0739a7531ba4a3b942854a96014bb9612291051270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1470b352860987a9527896419864582579360b965634151012340, (packedPaletteRows 9 0x178024a4055080e500d240a89014442a0611024)) [(0x1a9266827348b5b79098437175389826790454655703121412630, (packedPaletteRows 10 0x2a9015420aa0855022a8087140288434302e0611024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7239b4047385841835769926858b725960459a6603121512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x148029a342997a97580a3761a73687a6480296585623141014230,
    color 0x089284a537460916931576a8a7238927685406a55643121012430,
    color 0x0394aa52947a031788153769926752a8569407695863121012430,
    color 0x456309513a402765987783a9455a489916a40a748621123023150,
    color 0x89a324747587150a519907864a468036a29851a56526321012340,
    color 0x19402853a4884a6795779654a864970a3916865a5623312012340,
    color 0x79840873a62029586a14973516a375872961094a6523164014230,
    color 0x7aa483547904a3376839057a21875095168425696512213021470,
    color 0x6258727840a623796a04568215694437059818949431132015760,
    color 0x8a02739934a6480751a70948164976a3608297a5a812231613240,
    color 0x3272748987a836051a561893a7a96379a64854565604121012430,
    color 0x5a7a365357407681941243085684a801764a96894912213023750,
    color 0xa59728a8724345061463597829638687459a24a95603161012430,
    color 0x213439a754865a637185039a97a83a48692578925602741014230,
    color 0x279094a376a834785805167aa29654867502935856141210294a0,
    color 0x63a463a289652779817856a459a742573486048984021310132a0,
    color 0x4709224780974662818465a7a78318a15329092a5635536013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2592 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2592] treecertify1090_2592 (by decide +kernel)

private def treecertify1090_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x068259ba7239a41879474a36054936b30b629b385612515013240, (packedPaletteRows 11 0x56202f004d4204a0444a01e2205102986054211e0a0f014)) [(0x0b745929863674397a8248a5b1a716880a9671235631565012340, (packedPaletteRows 14 0x302158084a805d202e8405410aa0424c01e5009120488414242a0905014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b6728425790a71864187564a8a529a38750a595643121012340, (packedPaletteRows 14 0x2b004d5003a401d082e6009280b91034501a210d10468814c30260a11048)) [(0x0b1274aa28b9354193538509a76b779a840b18595634125012430, (packedPaletteRows 9 0x158802a805d041e808510828821c241e108d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3872069a7b6983485a76a80b19a5b014b5a67b545624712012430, (packedPaletteRows 12 0x3c8056200f0407808bc010d0222808510298603414060913044)) [(0x029823b37b4406648a9a78b378965b5642a7019a5613721012430, (packedPaletteRows 11 0x5e010a811130099403488222811104888154241a0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa57348595766142a612078944369a89a03576b7a0610232423510, (packedPaletteRows 11 0x56202b0211804bc011d40269013280b8810c24220891024)) [(0x87b45389ba151629612078943769aa39047b669a0610232423510, (packedPaletteRows 13 0x99008c04460123004f480b980245012210910258602c112a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27949ba375866781504975328546916034798a31b810262324150, (packedPaletteRows 8 0xac0135081e810930099400444122043044)) [(0x2b854a137496137a605974329a4b767035198a987610262325140, (packedPaletteRows 10 0x16a017420ba0835011660112808910044416210b102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0879a67a947521546137048a3865aa5982076b925642151013240, (packedPaletteRows 13 0x15804bc0145200a840740869404c5026241311038845c409a1809048)) [(0x0b46a823ba94178932590a849815631a890567925643512012340, (packedPaletteRows 9 0x174202a085d022e808d300894034481a2055048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x671593a358173a854a56043228964420869179470710283426150,
    color 0x0a2344865709198a7819a3645679897382a603a66524171013240,
    color 0x19a02865a494568754370248a1946788a20692696533151012340,
    color 0x235910aa6893546a57849a658254684671a907830710212421350,
    color 0x283702487a50a44397549658a96879a5328605166516321012340,
    color 0x084834a35a8604a52a43528792675265197805797911263063140,
    color 0x2586a7537516a781496a054234687019348574897910232423160,
    color 0x8a907576a028159844186957734a6a25837602656934131013240,
    color 0x82a456967a80849834774905a1291a7307291a835613525012340,
    color 0x257324993a6405146a76a75489891a6962731a785601325012340,
    color 0x4968635987a3a127681520768a546a48057317390510242124360,
    color 0x351728623499374768524681a8795819056a769a5604152012340,
    color 0xa45028637284166732839a758375a6507984176a9a10542142630,
    color 0x47359a857276a82438590417726480681349a9466a10325125370,
    color 0x62a89359202718a544176859834a69a5368202955674131013240,
    color 0x9402624687898a759615a704a89540783a6291975632a31013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2624 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2624] treecertify1090_2624 (by decide +kernel)

private def treecertify1090_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1a6204989094864a1537485a1998675365780b5a5623321012340, (packedPaletteRows 9 0xf8101c013d042a810d22028845c409e120f030)) [(0x71408ab879054bb9523214958aa4952379a8b6515623371021340, (packedPaletteRows 10 0x1f080f8207c040d202e84132404910044402208d102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2691036a5078ab38b548597642456b38915607985614212021340, (packedPaletteRows 8 0xbc025520264807220b88244242a1097014)) [(0x156036b743a97247312947850689420843691b9aab2812a018370, (packedPaletteRows 7 0x2d401684134105a021c90124413090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x35076409b671736a7b835a9b958a6b2150a6595218213018270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1b42069899763439487057816278578542069a4b5635121012430 (packedPaletteRows 9 0x158022a8045202e8417408ba021c882a2053048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0xa6181a4089372463257683b7a5561497b0b9695034212b21430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285035169409719761978562783a53764a850a59b614232023410, (packedPaletteRows 4 0xac0145200e1093024)) [(0x2a6037b854091aba617956823869595ba36707945614232023410, (packedPaletteRows 8 0x8a4055040e8103090884224112e0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x087336654a9a524970516749582359704898656112236043210, color 0x4525803768945a7617a9405839a7976a439a370012281413250, exclude, exclude, exclude, color 0x6576281970574180796259854b0345986b4b2a53216320b3170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8439197065ab275627b0693913ab0b6174986575643212021430, (packedPaletteRows 13 0x15820ac084e022b00958021a40450822810f24049101c502e240f048)) [(0x09576a5487093674217846a58a69323a84590b956512231031270, (packedPaletteRows 8 0x4c205e008e841341078845c40861209048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x749a089573976820b35646457381602459b565612317a042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x92a057938a74a18731739806836250278564a5466546121012430,
    color 0x499603a37576842348512a45098a179516378a697801272521340,
    color 0x059729a2a4176968754534870aa3887306a19365a914212013640,
    color 0x48656373717a052598a21684a9143706849358a99301232526710,
    color 0x3a80439a7904752682651987579a179653a404866511232023410,
    color 0x0378549368042495a415769858a6797625a30a916a12231031240,
    color 0x435079507698267456842759a593439a461807a882112320a3150,
    color 0x9642736756a8048415a5084916a34853809672a50512231a13240,
    color 0x9783245a2639a719a7871509832837569845a4565604121012430,
    color 0x847361557296086324840623599a7085914a7a579712313041860,
    color 0x2860297a3938473765a7590889a3670482a964565614121012430,
    color 0xa34640a3406827265895764a9568a2a8359707895012131713240,
    color 0x5861475a17289324621907a537685453a96787698a02431031420,
    color 0x87a379a605983841a13607a979283019524784565624126012430,
    color 0x5308645057938a641789a2459674819358670672a321132072140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2688 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2688] treecertify1090_2688 (by decide +kernel)

private def treecertify1090_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x19427a4890b6a7893ab30b8691b8a9370b84a6a45623121012430, (packedPaletteRows 7 0x249022440510868811c241e048f014)) [(0x0697a154b28509349a649b57a2b7514a937b082b5613312021340, (packedPaletteRows 10 0x2f010f5006a4035041a810f12048883c40aa1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7b548569016744564650398987356a28973a9a9132214013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa49073457b04988296b2b389757631864b5706955613212021430 (packedPaletteRows 12 0xac4056102b0415810ac02560092841724089100c41061097048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x21965376aa057849873085b278a13b170465a85a5634212021430 (packedPaletteRows 14 0x2b08178041a4025082e8087280992034481a220d108b8823440ae1097024) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x014624b991786679a570a31895a5127049b9756323456012430, exclude, exclude, color 0x09149828503653723576852679765824908a1a7413721061430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x298a3658310769457b3a015879618085b7462375561426a023410 (packedPaletteRows 13 0x178102c044d4026820f4089a020c902a2815120a8815c242e0a17030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x78055a64912364286940156427a076389549891123371075320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b895708953693a216a4978956a42a5386b07b1a710251861290, (packedPaletteRows 12 0x3c081e020b00878024a1025012e5017240691044421e2045084)) [(0x4a7582808963365246741958b9734823a67b015b9310231671240, (packedPaletteRows 8 0xbc0455082a821540879102c42162097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x298b53a8739a7568b3a02a78b6160a5b8745604710212621530, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1840a324870536943a589547a156724a65870a386527121012340,
    color 0x35747863aa8107514866089247986076a59219a32412253013a80,
    color 0x02517681a749034a962157689746aa96852702698533841041230,
    color 0x34409a7319071429521569878a67579835a405646518232023410,
    color 0x67594478095379a460a31972358742890a634413a312281081670,
    color 0x067841a978054159715897466948a23759680a815a32231063240,
    color 0x83697786554719259a4420a168a94383758a01950610232123540,
    color 0x72a983897639041748381376a5295a8a257694565604121012430,
    color 0x48a938597739612958752786016453401a86967a0610242124350,
    color 0x48a277a6834695813455a3879726a12a047696545603125012430,
    color 0x04825567aa9583376678194545297729381403879a10626142350,
    color 0x73932894570aa1985108935725a780258794a674564a121012430,
    color 0x5884a3703675926382901687a47593796415a7636a10242124380,
    color 0x7072734109a631985a582974982648219a3706985643515012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2816 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 2816] treecertify1090_2816 (by decide +kernel)

private def treecertify1090_3076 (α : Type) (reject color : Nat → α)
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
    color 0x0534892893a369a717486927064a451a720987a36521816012340,
    color 0x7940256493a1039853a848a546a6475836a903a86521612012340,
    color 0x0477238a946182074a963a4897857a4962a803a55621613013240,
    color 0x294763a3708654a723931605985a9838462574516910721521430,
    color 0x28701735a493866a749159a40294657069a37a875631262021340,
    color 0xa784375276904398391688096a1465427903675a5612521012340,
    color 0xa3889756439037187256325807696454659a197a5610242124380,
    color 0x293a29848a715476748a3642916745a3058678965601352012340,
    color 0x45429788a363790467305269149684aa1765872a6810532152740,
    color 0xa7a673243754921426a3945a67856412067589285601513013240,
    color 0x738043756290a362a519786413a329885769a5a84610424127530,
    color 0x74829823609584a19341056738978562057696575634121012430,
    color 0x7208a38270a57413a8962945879745183a650a565641312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3076 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3076] treecertify1090_3076 (by decide +kernel)

private def treecertify1090_3080 (α : Type) (reject color : Nat → α)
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
    color 0x08437a9985271583a5934a079812a4286a0156955623417012430,
    color 0x3892054943a0a76881771a8593a35157a24906795642126012430,
    color 0x4906508370267427953592468a715317a5940a898a16312421360,
    color 0x09a3878533670989146247968a154a18725305726542a16012340,
    color 0x489247a68530a56991a731790485a877069238a55632121012340,
    color 0x428a3793a87146058914661a84977489567329725605351012340,
    color 0x98a32a9492713605716341637a2786475a982a785605451012430,
    color 0x3a820a363790769a874764581a974459823608465912521012370,
    color 0x24a87a39365957a83643276a8579a145086796925601412012430,
    color 0x458a0196704a83297439234578679738541a08a63715212025a90,
    color 0x97824495361538871a932857a6a7914a867502565603412012430,
    color 0x96275a9480a9431487320a87564a7873021597895631616012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3080 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3080] treecertify1090_3080 (by decide +kernel)

private def treecertify1090_3088 (α : Type) (reject color : Nat → α)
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
    color 0x04792467825a39044858736969738258a97601a85631521012430,
    color 0x56971803724a65a86593a6844623982a540799a40710721421560,
    color 0x0879a46391a30253248738593892624857960957a261421017430,
    color 0x94883a037455479aa259426187698717531908a50610232123540,
    color 0xa8469432879935741597a405867a851186a373725602612012340,
    color 0x873685095a42a873a9753518926454639108732a0410462126350,
    color 0xa645789829776a0365342517397a5053168492a69810432142670,
    color 0x23a049668a45894157315768a962382475a6056a9573121012430,
    color 0x586a4976578904327a6257a197a81054136896a34910242125670,
    color 0x26a1841a904793984531586735762529468a089aa673521021430,
    color 0x89058239aa9675316547380a651a808a641951725642492012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3088 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3088] treecertify1090_3088 (by decide +kernel)

private def treecertify1090_3104 (α : Type) (reject color : Nat → α)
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
    color 0x45a095637709a5a431574986874263267a4909686821321012350,
    color 0x07913347a2a608857678a154a865493a857601565642321021340,
    color 0x49637a8641329a07749806194a5a7460396a8575a512321021340,
    color 0x948603a14a50914689772519862a895458a20a585631236023410,
    color 0x54870459367069256a327a984596a357a4190a488912312017360,
    color 0xa6a328524574987a94a7461887965782093651595601621012340,
    share 0x96b4372248585979b15687a487b9632506789b965601231013240 (packedPaletteRows 0 0x0),
    color 0x94a7069560482a37485a1476a87592783965069a5612321081340,
    color 0x56547a6237493828a12789a347a92938670453858901641015620,
    color 0x3695883a608a45a371a2047645726706a23589735624151012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3104 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3104] treecertify1090_3104 (by decide +kernel)

private def treecertify1090_3200 (α : Type) (reject color : Nat → α)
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
    color 0x6405637278a5986341a984058279354a76923791a301421521680,
    color 0x87506396a402a931542186475993a865a9723605a924131018240,
    color 0x73519874667a0352493236a59898a453678a48a5a401212021790,
    color 0xa6820595437061734a80671a956a585049a639434912827372810,
    color 0x894a647362308549735317487a239689047251595701621a21630,
    color 0x46503a937a0384546769451894827283569705a78712621012340,
    color 0x265593a37346985461608497a3672479058238a17401721821560,
    color 0x5866547089733792479315686a7849483256015aa321241091270,
    color 0x58435376830542a97268a4931369aa59164809a67901212421530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3200 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3200] treecertify1090_3200 (by decide +kernel)

private def treecertify1090_3328 (α : Type) (reject color : Nat → α)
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
    color 0x3759a5a6464879275984271806a843183a6751950610232123540,
    color 0x19734258a4859783415a1704696458a9761a57965602382012340,
    color 0x4a7865389098362835a72591a66453475a1909616a10242124380,
    color 0x5450667a8a038928371851799a732829754607691934121025430,
    color 0x97925526aa7813763062819483a943a46805748a6410532172590,
    color 0x8a79443989753245a64a51877958428736a901565601321021340,
    color 0x48365673269425394072851696a7574513089593a810842127360,
    color 0xa81417a0947325963701695a625a818305a729755634289021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 3328] treecertify1090_3328 (by decide +kernel)

private def treecertify1090_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x385443a7876170a95a246126904859a7640958367a5651232023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6146 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6146] treecertify1090_6146 (by decide +kernel)

private def treecertify1090_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x564932a58426a78939137418409652a87498756a736650121012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6148] treecertify1090_6148 (by decide +kernel)

private def treecertify1090_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x345a96174391a06872954a827054664505836971675781292021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6152 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6152] treecertify1090_6152 (by decide +kernel)

private def treecertify1090_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8349206a9275367847846995a03a7235045769a85a4651121012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6160 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6160] treecertify1090_6160 (by decide +kernel)

private def treecertify1090_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7459275a43866084567338207948a96102189756a59961313012540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6176] treecertify1090_6176 (by decide +kernel)

private def treecertify1090_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6208 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6208] treecertify1090_6208 (by decide +kernel)

private def treecertify1090_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x27537a5867984038246305914674986760345298369a41121025370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6272] treecertify1090_6272 (by decide +kernel)

private def treecertify1090_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x73859a2163a64873a86549a1537982356257a048546170121042630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6400] treecertify1090_6400 (by decide +kernel)

private def treecertify1090_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x240a39389aa9845635477218409457619085631a872561652012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 6656] treecertify1090_6656 (by decide +kernel)

private def treecertify1090_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x731098a745094a6485639a6418784a75367592a0516652321021340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 1090, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1090, 7168] treecertify1090_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090 : Classical.choose (branch_form_goal 0 4 [524, 530, 1090]) := by
  apply from_cover_form_goal 0 3 [524, 530, 1090] [1284, 1288, 1296, 1312, 2068, 2084, 2096, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 1090] [1284, 1288, 1296, 1312, 2068, 2084, 2096, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 1284])).mp certify1090_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 1288])).mp certify1090_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 1296])).mp certify1090_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 1312])).mp certify1090_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2068])).mp certify1090_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2084])).mp certify1090_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2096])).mp certify1090_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2116])).mp certify1090_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2120])).mp certify1090_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2128])).mp certify1090_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2180])).mp certify1090_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2192])).mp certify1090_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2240])).mp certify1090_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2306])).mp certify1090_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2308])).mp certify1090_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2312])).mp certify1090_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2320])).mp certify1090_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2336])).mp certify1090_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2368])).mp certify1090_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2592])).mp certify1090_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2624])).mp certify1090_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2688])).mp certify1090_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 2816])).mp certify1090_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3076])).mp certify1090_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3080])).mp certify1090_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3088])).mp certify1090_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3104])).mp certify1090_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3200])).mp certify1090_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 3328])).mp certify1090_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6146])).mp certify1090_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6148])).mp certify1090_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6152])).mp certify1090_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6160])).mp certify1090_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6176])).mp certify1090_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6208])).mp certify1090_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6272])).mp certify1090_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6400])).mp certify1090_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 6656])).mp certify1090_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1090, 7168])).mp certify1090_7168 ht

private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1090])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 1090])).mp certify1090 ht

end RangeProof1

namespace RangeProof2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify2114_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8126478793508924b69a04b65194b3639b7282565675131013240, (packedPaletteRows 15 0x46202b0211808aa0824c0022809120a8883c242a0a01044a8185405099014c08)) [(0x41b73526839b68942980374b1597465825769a875610263013240, (packedPaletteRows 15 0x4e020681034041a013ca02e4817140388104142e0917044880a5320298214c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0xa3140918a6486275802497a7468998701665756193232023140, exclude, color 0x2418567839a2b849630b746925963b175868956140312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa61918583b937a752b303b948a394a52a16954565460217021630, (packedPaletteRows 14 0x1f040d420b8a00c421220570c0884204142e0917044781814051d8202c08)) [(0x1249318a80934673a49ba763828937b6b17894655670212021430, (packedPaletteRows 12 0xbc080e022e22150c0b8485421020a1703068122b0815820ac08)), (0x483796b3ba5836274950518ab3b8a191724a96975610245041230, (packedPaletteRows 11 0x26022290054208a0245009e4805220a8a01448020a06c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x319662a4987483ba04738b98ab937a962198156210264041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82633677b3a095b4b574aa75063295a1a576b4b85614212021430, (packedPaletteRows 11 0x46802310118208c0825009a481722038901c42061081044)) [(0x072a137b5633a89493845692085aa8789a06b4565614215021430, (packedPaletteRows 12 0xbc403d201e840f4107a022500ae5005220a8845c300e0a07048))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, color 0x2387b35a740ab53784a9ab5718398248b729965110425021430, exclude, color 0x53474513280b6357469869483a69986a5b85968210212071540, exclude, exclude, exclude, exclude, exclude, color 0x537a1325694879458b86b340a493748529a75b8210216061230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb258a64837604735473ab784b694a783ba6801856512a21012340, (packedPaletteRows 11 0x5e802f10138082a401502164401140a8884c4226090f014)) [(0x87133b6478909473953a4ba6522169a62ab71a585640275021340, (packedPaletteRows 13 0x11a008c1046021e811540219800ca00e20570900828341126060d024)), (0x03b59748719a8304432752857a185a97a35896935641212021340, (packedPaletteRows 9 0x17a006a015cc0225015240b9104c481a20550c0))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6274138a78184b799a408a6b12b37963b4a874655a10232023410, (packedPaletteRows 10 0x1b400d880bc043c8806210708408284412260613024)) [(0x9b74138354a09176264a8261b76379a8a74b94655a10232023410, (packedPaletteRows 15 0x3e8027100d808ba805d202e8111404ba015444062107084082844112a0611024)), (0x3248a7117399b70485960ab512b593a05a8b97455614232023410, (packedPaletteRows 11 0x5e021a8215300491044481a2215102684834141a060d014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x028345a436940a1969437a2986757a965031856171252023140, exclude, exclude, exclude, exclude, color 0x038674a8694ab2b56b201985a98698456a456b5113232023410, exclude, color 0x3980311745a798a5205981ba578b7b359ab8a56414232023410, color 0x388139490a175274a7261985978674389546595610232023410, exclude, exclude, exclude, exclude, exclude, color 0x8562a8396797b6457b5386217468ab217443bb4010213213a50, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a4a3299609853594362374a68b63141647a975b6410212081530, (packedPaletteRows 13 0xb8208c0455402a8815408aa012c881e204509008285c120a060b024)) [(0x726ab39820875345936540896793a14174923364a810218471250, (packedPaletteRows 13 0xda007c041540168217300694004902e2817120b8885c422e204b090))] [reject 0, reject 0, reject 0, color 0x452a1a635437663749706b49286241b71aa939701521902a540, exclude, exclude, reject 4, reject 4, color 0x94b5a39778587941645290b7186431465826456120312082370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x739038a6897435324920578a698716507946565146212021430, exclude, exclude, color 0x5048a23625374859670451a73859437829943a9120a81716250, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x32765584963a68977a19318904a689473a547456a402121012530,
    color 0x7450423538a7086451764836a952a89612794a979610213213750,
    color 0x73284413986aa7942379895a31a68736972485461500121026430,
    reject 4,
    reject 4,
    color 0x325085947a20766145274836598671441987aa379a10213683250,
    color 0x01865a8742335406873a696475814a627278a509a953121012340,
    color 0x912653786a9378545a4380384796896762a91456a420124012530,
    color 0x21895a36a4839487893a7763a1a37967290684565604121012430,
    color 0x849722a5719a3578a74065924394a8628a9573656510183032140,
    color 0x824a93717649835a7643085a729318a7a84964566501212021430,
    color 0x367829aa2398437698595a38077a1850259a14565614126012430,
    color 0x04576248975a969831a7a10284a467518a0692955633162012340,
    color 0x718a328950a493a3497903a8618276529a8674655664121012430,
    color 0x31962823948a95a86359503a616a7832a60985467004121512430,
    color 0x5764268914503748392a748a1695738968925675a610231031240,
    color 0xa5389376789526032475180461931398a579a4657902124148530,
    color 0x2576a4398340687a41798872569a46539716468259103120123a0,
    color 0x823a23593760684a67a989a873a59737829564565610121012430,
    color 0x273462978460983a574a168953893a498276445753106210127a0,
    color 0x9a57089263436a731858164579a42793785a01936542821012340,
    color 0x24473a95662843983a103974a679865a679588755610123027140,
    color 0x396a525385893a84679174a963a62879760a84567002124142530,
    color 0x3557a1863a448659247a60624739497791a588679810212021540,
    color 0x654a7838415048a692376a4975a87523279a82915610361021340,
    color 0x23843614a570a598764580a912a91869837a66457610232923410,
    color 0x47785133a09674a629829a468564893869a733569a10212021740,
    color 0x87439392604a58a59487a6249168a7195a6382165610352012340,
    color 0x8493a16470698549a367a94825a8157359a805876521312021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2308 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2308] treecertify2114_2308 (by decide +kernel)

private def treecertify2114_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa13856b2875b49739a47b9a6014560923ba643896472121012350, (packedPaletteRows 12 0xac4006012e881130089202c5016240b11008825c121e0296c10)) [(0x0198364732b5b384b8aa84b5014562ba089369356562121012340, (packedPaletteRows 14 0x1f10158107a403ca016481310278603c241e109505058224b2011820ec04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareMany (0x13a82478a9bb89046713804a67395767961b24659b0321421a830, (packedPaletteRows 12 0x6c101d202e880b408a98034882e280512088425c1416090f044)) [(0xb12703a36958697453784a029736785981a254566541216021430, (packedPaletteRows 14 0x2f4017880bc1056042a820728008a02c480220910c0a84844142a0613024)), (0x61059472978569a3378658430572a9b72681b456b803214214630, (packedPaletteRows 10 0x6880340809201c8826241111098824c4096090b044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareMany (0x061754b34a6b35094a72596748857a679b1307ba9813232026140, (packedPaletteRows 15 0x56010a820d4086a010cc006500922058902c41162057050882454110a0615014)) [(0x02b737484a5a596b4657649302981156074985986812313017520, (packedPaletteRows 14 0x2f40075002a4015102e6011280a9205c882a2807120886054142a0915044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, color 0x073769645a9410725b62359b9aa5379b405ba48113242023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a9630278315796867704a53297a6248a94655a014215214630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 0,
    reject 0,
    reject 0,
    color 0x2178636595a389a76437970246584568471a9a985901312021360,
    color 0x042a3679341661097985317a458659835a72089a5621524024310,
    color 0x075688435394a957241a7720a9964163a8054a894931212028570,
    reject 4,
    reject 4,
    color 0x7594003952708786a523a46957a74281546906849411213683270,
    reject 27,
    reject 27,
    reject 27,
    reject 27,
    color 0x823a78919a358734956756a842546961753a06754a01212021380,
    color 0x086a2a69428a908653438105477454205a1696595911323732680,
    color 0x025869a8314809a46934675a3274617346a809a83951212021850,
    reject 27,
    reject 27,
    color 0x6598385724101498593741092a784658a703615aa721362062390,
    color 0x069738aa35454607741861537689693849a304a58922121012460,
    reject 27,
    reject 27,
    color 0x2a65348a82445309375096257478a5039716a89a9711612062340,
    color 0x5036067a41808587a597285946456189a67409746921312421350,
    reject 27,
    reject 27,
    color 0x13a76897456345784873a856039229a25a6979a45601218021430,
    reject 27,
    color 0x900763934a824a86654768a903a51451079828755812313217460,
    reject 27,
    color 0x95843672a038654367530798a17a128104796a875612425012430,
    color 0x49978285a0863417a3484167a9547762a3980a956532121012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2312 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2312] treecertify2114_2312 (by decide +kernel)

private def treecertify2114_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a21734648a86b05b7a4b7a198427271893503565635126012340, (packedPaletteRows 17 0x15c009c044d022a8095402798044902e2413108788134240a10890509824240c2e0484c80)) [(0x215ba8458363a89746797a6b86924072695a87456430121012530, (packedPaletteRows 17 0x58801a100d042a600b280b9201c502a211510238281c1202088903048125b20258116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x73a487598a560b4602685936a46019578359ba8114272023140, exclude, color 0x215839386b096b5b78a873996a277298ab7b664530121012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0784297432475a65698049b4a625a09b7135656113273013240, color 0x48a9345776513295526983946803574a6167886110232024790, color 0x485786240762561819745756482345a976956b7320131013280, exclude, exclude, exclude, exclude],
    shareMany (0x21787b3b268a49389769a731ab3270a596b484655640121012430, (packedPaletteRows 15 0x1e080b0089402898034902a210f10478815c241a0a0d04808224b080d810ac04)) [(0x215a7b992645383896a83a95b386a09a257464655640121012430, (packedPaletteRows 16 0x2c043d4006840341079801c881e240f108488134302e0901044880a3b08158114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, color 0x3275376456a156488172976b2440a53b76a96b8024131013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x876332b426908473a591493b681759bb689712b85640172012430, (packedPaletteRows 12 0x8d00560823010f480aa100d021a4407120388404112a0615024)) [(0x81a2387439b0b94775349b7238275b862a5b992a5640151012430, (packedPaletteRows 13 0x11a008c400d08068207300a92054880e210d104684204111a048d014)), (0x094551321a93870463482168577b5a2873a50a78b724621061340, (packedPaletteRows 9 0x135003a204d082682134089a01348816204d024))] [reject 0, reject 0, reject 0, exclude, color 0x038472565915704281944826734993785057aa71a1232083540, color 0x324793ba8b958747591887a1975b8059b1ba456042152012430, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, color 0x87a9376a18569278344957654a8236785016595021321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3987186756a0ab4848795659722b6b4271968ab95610215021430, (packedPaletteRows 11 0x1e800f1007820bc022508124415102b84204112e0497014)) [(0x36984537ba1b34a6874261837a2890a7148b2ab75610256021430, (packedPaletteRows 13 0x13a003c1035041a805330079405c9026441714048815c142e0901044)), (0x36a783679a5058435b19719b7a456287a6935b899a20121012340, (packedPaletteRows 12 0x3d002e081a840d4106a01549022241110828825c408a1081044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x0367980529086741255967883423748590b4a49161231573260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324798b183667154856ab5927591a04537896b675610232023410, (packedPaletteRows 10 0xf01154104980248826204309068240411220615014)) [(0x084979a514363802b7516758367292854a760ab19523421061430, (packedPaletteRows 12 0x8a8045200682114088a012ca01a4809220b8903c40ae0617024)), (0x50b88a7734148915245128769673b34b69085a9b6910232523410, (packedPaletteRows 10 0x2f400f8805c041d012e501722048a0444222204f084))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x724386968918745a67539357160435798694356110282023410, reject 4, reject 4, color 0x534027949b08672504579b75348920354aa149b181231683270, exclude, color 0x567921243a08b71a848ab5613b84b78a244569a310235053210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69b0471a35497a3679b644768552736a908a5b9251321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5207854399857663b8ab7432746ba16038459a464810212321570, (packedPaletteRows 13 0x13440aa0104901a441314088840c41222057090b8284c121a0617014)) [(0x52a7365697368543789897461487a0641895395bb810212021570, (packedPaletteRows 10 0x2b40054202a081cc02a500922048901c420e2041044)), (0x7258863b60975393b24157866589434079682431ab10291421350, (packedPaletteRows 10 0x1f040d8082a042ca002480b22088815c302e1217084))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9587b90468246932168577285925a9378067187314321061340, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x192753562843647a8419a4a517a98457329586795600321012340,
    color 0x538a1479731807646a245245819a8046a95738939610262523710,
    color 0x07392a9514288405486a256756a733a4876906148521731031420,
    reject 4,
    reject 4,
    color 0x734862899a207598246074855a6344390567aa146011231573280,
    color 0x063521771468a4094629815867398679873a2509a724531051240,
    color 0x6124357856a038a934859a736197a34a945685467920121012530,
    color 0xa19843592a7053a63579476391387672958a45464820121012530,
    color 0x987a835436104765a943278572589561982702a76514193023140,
    color 0xa87351a4168273523641576879a65264758906959803421021430,
    color 0x4297a363864045176759a1825a196638759a47588510232023710,
    color 0x92a586778433a64789335a96a1725029457a16155610426012430,
    color 0x214a697780784a983458a951a96237528496045a5633121012430,
    color 0x219a26347a75487469a83a619758308a629574875630121012430,
    color 0x8a0923435429567a547a64698167984732960855a610231813240,
    color 0x247883a93850a3466a74936751a72589247584565610126012430,
    color 0x8a63a25725804736347162698a6454537a9815989710142012360,
    color 0x82399a87a4605473638a4987a732624768a954655610121012430,
    color 0x925a26771436043a56443817835a706782935a913710821892640,
    color 0x584603719a5398374867936a9358782746a90a156a21421021430,
    color 0xa73653857709a3239569265a81596096148736874810212a21750,
    color 0x0284759834a9017a164a4769967822896a7301656731321028340,
    color 0xa33a798971402746648534758a8645956837016a5821521021340,
    color 0x2557318947379a45a28474a829456093618578696810312021340,
    color 0x2487319489508156748961727356aa53479686a75610232023410,
    color 0x253781674035467392554a969467aa68297436a94810281031250,
    color 0x3264a75a3a9638436752897187591081745969725610452012430,
    color 0x3904714a8254978a356465899528a52839670a156871321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2320 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2320] treecertify2114_2320 (by decide +kernel)

private def treecertify2114_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0254649a613b0737a96834a2b4a595718946089a7831252025130, (packedPaletteRows 15 0x4e042f011740869800c9012440d1406884344086180b08498185b04298116c04)) [(0x4831a489a754012b707294a83897bb01378a56755651232023140, (packedPaletteRows 12 0x4c045e0122900d402a98054422e208d10298604c212e0292c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x075623bb8140934796241a5846927b849019648521381056320, color 0x07545686b45019373629478487b714985089a18221313036520, color 0x56092308a9b4174271a4334765462b57a9b85a8031261576230, reject 4, reject 4, exclude, exclude, exclude, exclude, color 0x93a567684162929445186a64877824a05917a87021531053260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a5879674816409427248b57638b45761850b155631232023140, (packedPaletteRows 11 0x56802684134109a044d00aa600d280192054880e2111102)) [(0x5284346b8a991b0545a0a87462a6794681ab51657931232023140, (packedPaletteRows 15 0x2e802f10018105c045d2026881124089101c422e120d08498284c111a0481014))] [reject 0, reject 0, reject 0, exclude, color 0x93680748361578442a20165a778aa370687a556141232023410, exclude, reject 4, reject 4, color 0x029b36274607559878109646587449a875874b9131231583260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5765424364690137b764395a89a1592876091ab821323072140, (packedPaletteRows 7 0x55202a808b280591034421a2049048)) [(0x09a74693475b5106524264719a8b4651387901b57831232023540, (packedPaletteRows 12 0xad004d20268055300a94054902221170c0b82844122e088d024)), (0x7a9b3078641178695242489b07645081a3496498b931232623170, (packedPaletteRows 10 0x1f1001804aa405510168415410aa012c8816060b024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, color 0x059765a41264a09234359762a7b56a7190b7918421313037420, exclude, exclude, color 0x5b8689631b24a26a42568799a11a9b56803a5ab041812025340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9378a67418b937ba6a3b27582a24a7501845650013216216430, exclude, exclude, exclude, exclude],
    shareMany (0x087539447ab95ab1a2828305b83741370589a61a5641292023140, (packedPaletteRows 10 0x2f0111480ba0435008e600f24079101c40a61813048)) [(0xa23b03749a686497798548b69648267852a30156b812321015340, (packedPaletteRows 8 0xad0026202b010f4203940045016120f030)), (0xa8b50472b397b39a49a5376839782972548b01566812421015430, (packedPaletteRows 9 0x7808ac02452022805730049100450161213014))] [reject 0, reject 0, reject 0, color 0x4195394a8418ab77a220b9489ba472895ab7556031283023140, exclude, color 0x586406727954893413567a82379a748260b587b132621015430, reject 4, reject 4, exclude, exclude, color 0xa74665132705398238875465948a5862a06a1983147210a1340, color 0x72b580825746893574a24b1645643710a539b0b103162162380, color 0x0a45b2215a7390836865757862837ab450b1568124631031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015b4988475306b67a9b75819642b283b79503866523121012340, (packedPaletteRows 11 0x56041e881541059802450122215090a8283c122a0615014)) [(0x04877695a972ab635365470ab4a1515208479295a812313031260, (packedPaletteRows 11 0x5e021284174084a0144c022480d22078843c40a61813048)), (0xb2a703483548977a59851ba44a97b3576928018a6912321051340, (packedPaletteRows 9 0x17a004c045e010a811528008a02c121e0607024))] [reject 0, reject 0, reject 0, color 0x03a7274431b066b57568b4a845676a3140b4918521312052370, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x41365394784981a5972205736489a64728159a655601283023140,
    color 0x924733944731a90665a801795256a08765493a855611262023410,
    color 0x4236534a8791197aa588765979a581089367a9685601232023140,
    reject 4,
    reject 4,
    color 0xa2490376967085792681047557394038256498a44611231583270,
    color 0x4672825739498a01a49093854686a455019862a51531213063240,
    color 0x32485a6189471a5698760795424953873a968a675601232023140,
    color 0x84356086527970683a90457926764a09543817842912132135860,
    color 0x4732596985768a421a9714568945730276958a685602131013240,
    color 0x09347a5782a485169861749552896295867a0a766534121012340,
    color 0x5307679a35819a064891375678a544628975098a0a21243643210,
    color 0x82477383a65948a8649a0752957a603591a766155611232023140,
    color 0x873508779651a8248942650739a54a01367581695641232023140,
    color 0x0147378a2298a697a6589401395748320576aa655642131013240,
    color 0x032446795a879104a56682a7543749689731a2055611235023140,
    color 0x378463a45910179a586a05874298476a038761657621235023140,
    color 0x0aa779581733580962929865475464831a75054a9413212021360,
    color 0x0364a47381a491058795947a7958a17a398509855621232023140,
    color 0x459704873a482a5663a67804a83646083275959a2612121013540,
    color 0x87a90387a951962869524807345a76017389a1655641232023140,
    color 0x574a9533703945a2829804a564978304861977a68611212027350,
    color 0x038757849a930631a16875494a5875269a87097a6524121012340,
    color 0x73954583716694782878429506a8465a3915716a5601232023140,
    color 0x405786064599712a734359724a84516a97820a150821363236140,
    color 0x24a54383769856717a4958429876a1380596761a5601232023140,
    color 0x805745068214753917538a9464a98a671408294a0812363236150,
    color 0x7308a154965147a28206589437968981360578a95641232023140,
    color 0x49837274309a46a68768a9145a298357682909a56812321017340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2336 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2336] treecertify2114_2336 (by decide +kernel)

private def treecertify2114_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x798485a6a2336409a1310465892987a028567ba95635121012340, (packedPaletteRows 10 0x13200f8802c045d009a500912048845c40aa0615024)) [(0x0a4342972386b7a417b28579048765990b53ab985615312012340, (packedPaletteRows 13 0x15480aa1045022a8047300692034501a180f084682844121a0893024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, color 0x6959a61a2403746a71381095442839386a86775243121082690, exclude, color 0xa79b94342a04379163017594752a205678ba556635121012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09457aa8967657a834607918713419206a65256232185013240, exclude, color 0x280747a995a83a1318746097a95602876538956635121012340, exclude, exclude, exclude, exclude],
    shareMany (0x023623ba897476859548519407b71178029367b55641325012340, (packedPaletteRows 13 0x158806a8055200e5009240689034421a20550c0a84854212e0911030)) [(0x03a852328796974548b72604199ab17593068b165641352012340, (packedPaletteRows 12 0x3a105d00a26015280692044501e2211108888134301a090f030)), (0x039628aa826ba74347917504867b6256370198b75643128012340, (packedPaletteRows 11 0x562006820740299404c901a20570c0a84854212e0a17044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, color 0x01b6856457268097a19532b7637b79135087958423146034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x014259289797b6386b6518407a7570581978356343126012340, exclude, exclude, color 0x7830a545b9b8691b136980aa6508942a6565256242141014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072823a478b9a4b3156b720a689453520a879ab95643181012340, (packedPaletteRows 10 0x1e88034206a043d00a6481112098603412060617014)) [(0x04ba2b987533186b9742860578635158047696255631472012430, (packedPaletteRows 12 0xac805540268415300a8a054482a220f108a88254408a1203014)), (0x043625b972587a3bb9427805a8b95158049767185631492012430, (packedPaletteRows 15 0x4e202b010d500aa0434c00e501124068a034481a210d10218225c0c2e0483014))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x076954b8a92582648a05b29a87a8134097b6756121495013420, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64746a57589048593562a21a3609213748a9898102315321460, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0456584377203527aa2306b486b1417094658b579b13912621530, (packedPaletteRows 10 0x2b0211808aa0825009a240d102a8483c141e0915014)) [(0x07b952748156032a8378194684637a694b85064b5813251069230, (packedPaletteRows 16 0x9c8056011e84074107a023d00a66009280b9204c422a2093102a84254110a0495014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x5892053b649ab8463a5b9349ba67419830b1478121382062150, exclude, exclude, exclude, color 0x6135488b295b3b598b47a5763490825a76a37490241910182b0, exclude, color 0x096579b56b4821264095a74b691754a0b353b48313272027190, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b97a54841a0687a38a475661957175628907685634213013240, (packedPaletteRows 12 0xac401508266017280b9204c5026221310238485421120903024)) [(0x01b7a8ba7425b997669504a1a8b463a98602b2655634131013240, (packedPaletteRows 12 0x8a40251022500f14098903c441e210f10428814430221207084)), (0x049a3b57a7b80436827a496b8195a185739a06895624352012340, (packedPaletteRows 13 0x178803a102502068097280792034408a121708478240c11060483014))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x9150675248749857045813498568723049469a6232131013750, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb73689ab439a565721486099a64b058236a75a6104231218540, exclude, exclude, color 0x0b3847b285479a35508147892b1289307a91b56241375012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x4736308227544a58a698914367189a752768a9a65601253013240,
    color 0xa4120237792a5968385906457a8a9879a30126785614316012340,
    color 0x3a272043853a695419a716986879349587a629875604151012430,
    reject 4,
    reject 4,
    color 0x0485a93736a560924249658a76a54351897606718a11232023140,
    color 0x571904269a8035942864a68179389a6a625783058714231031240,
    color 0x6195a869354027468792047851483294a7869765a732131013620,
    color 0x528a0643a9103976675971a84264541537a907a98913252021360,
    color 0x01437599324a75466a896701758324830a97589656221a1013420,
    color 0x039967aa458465074782439565a82271598605898a12163023140,
    color 0x6a457362394176425896275a157a93089546195478012320134a0,
    color 0x031947245a9683825a8437097986a275089a169a5613254014230,
    color 0x094275a38825477691836205a5739391056476a85642198013420,
    color 0x89402275a385741650a139675638aa27980457a66543121012430,
    color 0xa7739426389864054250438a7695a7120567981a5611253013240,
    color 0x378a54278a605984496941037a1967a0951786835621253013240,
    color 0x80931855791a50982764a206755460967a38163a7613282a21350,
    color 0x27a052368a94869793a472088954130685a797965611352012340,
    color 0x54820377326065944475198638967697a82509a8a612131053240,
    color 0x037678a856494aa494a139079475619a027653525622163013240,
    color 0xa99857167068454837056329684932730491832a5312145027160,
    color 0x169834538510493758752a362a897a047281979a690421521a430,
    color 0x9562a68342747a597841740589a81363781268a95601235013240,
    color 0x199042535a776a34a4887396515686a87295047a5623121012430,
    color 0x642953848a9157a638774295872647210389aa925601365012340,
    color 0x5069560a73917842a27149687481a86735490a380813252425310,
    color 0x92556a684467356141a48397243a878a290568793903121012540,
    color 0x34069975a8a2541877a43609a3187087a39216325624156013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2592 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2592] treecertify2114_2592 (by decide +kernel)

private def treecertify2114_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0831758a92469845ba39860b5761a477a6091b765624325021340, (packedPaletteRows 12 0x9c080d402284114088a010cc00620550c0a8483c210a0909030)) [(0x098376ab245b8775394187053a628592b8019ab95643127012430, (packedPaletteRows 10 0x269003410aa012490224407108288224302e120d048)), (0x09637287aa5398854a61870249421b6259016b6a5634157012340, (packedPaletteRows 11 0x4508268113402389024420e204f0c0a82854122a0891024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, color 0x02871ba948a059537487b92b1a931a6b807b856343212021430, exclude, color 0x2a552618374361489041a677869a432958894640731210723a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b4082a94a82849591a340b8459b0b29a53b756135281013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b53549788a769642872791605a8b1670a43893a4813242021350, (packedPaletteRows 10 0x2ea0174806a105d042e8097402592034880e2803084)) [(0x054b5312417a9b746923798601a458620945a98a6813257073210, (packedPaletteRows 14 0x2f20175005a405cc02e2417110b8845c412e20430c088424411220487014)), (0x8490952366ab85b5783709a21414921367098a875624365012340, (packedPaletteRows 9 0x178207c0825102e8417120782834122e0617024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4350386a9247a3157427940897548602b893aba58a62131016270, (packedPaletteRows 10 0x2701098041a101d022e804b24078883c241a1083030)) [(0x0432376a6ba805975147a96b68159159874a08b95624152012430, (packedPaletteRows 11 0x4e0812804724039105c500a20570c078285c122e0883014)), (0x0a34729b995684841a3168097285328406b5a67a5635121012430, (packedPaletteRows 11 0x55202a88154086a0124c0224409102b84814211e0913044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, color 0x7292755806a34a4589481976456930781a3948a103162162350, exclude, color 0xa3652a450b7493649063b2ba768016b59278b56142153032140, exclude, exclude, exclude, exclude, exclude, color 0x07643834a540927865917b4489a659673086756121352021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079b504a413b98378278364954b7a8651974049a6813252a25130, (packedPaletteRows 13 0x179007a4015041e8043240b8905c442e2097102186054242a1085030)) [(0x05725a469b65178b6173084594b3a364820a9489a8132610b3250, (packedPaletteRows 11 0x4e020aa00b4805a0414c01e440512018485c14260917044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, color 0x2797533a82a0767a058469264540365197568b81143120243a0, exclude, exclude, color 0x056762a48752b81530694849363629805797578413281013240, exclude, exclude, exclude, exclude, color 0x0825976a76a084b319465ba9a5848ab560a8b56314321012340, exclude, exclude, color 0x078169a350636565841792657858a3927017ab7424321021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x615279b026847584189a01b64a6593049a527b94a432131063280, (packedPaletteRows 7 0x3e0823020d8047a101440a21207084)) [(0x92387b5749b6637a405a693ba7b351b90a8574655614212021430, (packedPaletteRows 16 0x9c1006042701054202a0844c01a44111208888444222204f0c0184204142a090d024)), (0x38903b35a697791ba10786b3a6973275ba0694656425121012530, (packedPaletteRows 10 0x2b01114808a2045082281114044a013c88122045084))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, color 0x9789a163b54238a4382ab05519baa659b445605106212421630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x673a58643485371428a49105272a9747a96389528502161016340,
    color 0x90aa653236580458271861457947a238796407494711235983210,
    color 0x34858a7691573676341729a5a4928256034986a41902131052670,
    reject 4,
    reject 4,
    color 0xa364042a8085851299178564689742943a7605a17017231563280,
    color 0x093a8497a4760924875862745a596a837168a9056511232023140,
    color 0x3a85736469478a1624585129072a79595768a69a7402131013620,
    color 0x021a7647a938046895a46829a75468a5917303755913212081360,
    color 0x3165046836573979a45897019a87407295834478a422131012560,
    color 0x0477a262193a869a86280947a36473897506a8595614132032140,
    color 0x365547674a78269411025698978364938a157819a801232023460,
    color 0x7143298820874a85aa03679193a752a7046954655665121012430,
    color 0x01a3248267659451787309a6a8953752948a168a5643126012430,
    color 0x21a066203749974a5839a751a579679528a604875634121012430,
    color 0x35621697248706593a8084a19797a45809753265a614231031240,
    color 0x34698354a06725562411590748875a9043896287a972131063250,
    color 0x789802a654763934916a269807645093748a12a55a13142012360,
    color 0x89325899607a356347aa0389a2376702489564565614121012430,
    color 0x399047554768a967360827352a384a72180498a94812146062130,
    color 0x97634a54670a16942a08956783569053798a45487a22131013260,
    color 0x054587936a04a42532784659614a79a3158708a67913212021340,
    color 0x73653584751a2a674182a63534598914736808a6a600242120751,
    color 0x877a2389234a686513413506972895767a5984a95604121012430,
    color 0x659204a470819a742813617859387879324605a6a813245053210,
    color 0xa56783927347081968415963938254726a95889a5604121012430,
    color 0x35a7042528075689a07169456493a26a849734799813281613250,
    color 0x213a71504596a29834a81975567489536a2707656784321021340,
    color 0x65028a704596278a6496187575948865a23901a79834231031240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2688 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2688] treecertify2114_2688 (by decide +kernel)

private def treecertify2114_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03a457398679048516a18672399726b2b6570b895642151012430, (packedPaletteRows 10 0x2701075003a101d022e804f280a9202448122051024)) [(0x0b83962a547a097536b285746a17458a6359096a5614312012340, (packedPaletteRows 10 0x2e90174402a085d022e80512807910144406090f024)), (0x7163989230a84bb369aa03876192b6320698b485564b121012430, (packedPaletteRows 7 0x46201f04158107c0414412a1215014))] [reject 0, reject 0, reject 0, color 0x1ba78375278ba451732049b1a98a25589789a56024351012340, exclude, color 0x216324785b7939543885a97a975470251b89756034128012340, reject 4, reject 4, color 0x54a898635602a891062357493a6435a86963ab9114282023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a18b1377a904354b7471b56a95b287365908ba5624321021340, (packedPaletteRows 12 0xbc4035401a840d402a9401c88262103102b8423c120a0885024)) [(0x826147b6939a05b5386a0b937297607581ba64855613212021430, (packedPaletteRows 10 0x2310118107a4055041e5017220b89054442a1207048)), (0x0297865734a609a23751794a28b95385a179081b5641352021340, (packedPaletteRows 12 0xac1035200a8049240a9103c420e208f102486034241a1097048))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x3192748a34a9ba587373891ba8809b274a7b556024121012430, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, color 0x621a95647938935454971a24653a517460745a7013262021390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81a99ba8a67431b809b748a7b42a803b7167356324129012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0163287934695ba58b7b028172b83287950469465634151012430, (packedPaletteRows 11 0x56082a840d28069101c482e22090c07824540c2a0497014)) [(0xb960383274589a357b61793827b8658426790a857964121012430, (packedPaletteRows 12 0xbc4016022f00934089a011c8802281510248602c2106060b014)), (0x02941376a73b54a596b6a102b157a187056398a65643252021340, (packedPaletteRows 11 0x56082f01174088a014ca01e4809120488444409e0a15024))] [reject 0, reject 0, reject 0, color 0x13627a86597b4751a38076449b5a75638aba856024312012340, exclude, exclude, reject 4, reject 4, exclude, exclude, color 0x079a37b886374248696019b1893b516078a4856431272021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a133765781b498a8570192b8976435980766485614232023410, (packedPaletteRows 8 0xbc045d022a500f24099100c421a2049024)) [(0x02873378569714a95957a10218a9543509a76b465614232023410, (packedPaletteRows 10 0x27020d440ba01349022440f108788134301a0909024))] [reject 0, reject 0, reject 0, color 0x6a975243147168521804957357687235a658a49010234683210, exclude, color 0x028734381560aa7586a726571837a8546094656114232023410, reject 4, reject 4, exclude, exclude, color 0x0486152778609b9537598166497a83647097a56213245043210, exclude, color 0x0297439174ab8b798a752853a13780a94bab856114232023410, color 0xa68737825ba24674189654ba37253a6840b5408120131453270, color 0x0487a5269182b8175b3a674a1b38629470b3a56613245043210, exclude, exclude, exclude, exclude, color 0x0b1837959570428a85271a9a83b1398b707a556414232023410, exclude, color 0x0b497354873ab9a770218a823925b8a0491ab56312451012430, exclude, color 0x9a43456b40837670589245b8a90869ba512ab8a121532021640, color 0x729451648a2846160ba755817903847519465b5320136783420, exclude, exclude, exclude, exclude],
    shareMany (0x524746a08953a3726149a7658a594386257b09a1b910281381240, (packedPaletteRows 8 0xa2024a012440f10838823c40aa0487014)) [(0x5067229a385743658165984734b6997846b20871b810231431250, (packedPaletteRows 13 0xb8089c020510268085280692054501e21150c0a82854122a0893024)), (0x69a2476089534823714735695b364856927b03a1b710281581240, (packedPaletteRows 7 0x36080288134089a013ca02a4809220))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, color 0x726a8b079639584349586b96543842957053b43110271571260, color 0x0765814a30759aa7326949a4763916a57026856124152032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x546337092a646228754138a475768453a09b8a31207a1518620, exclude, color 0x0859693ba96b78386ab02a9238218075a94567a135216021530, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x625a433a74a7867963a9705138138922978145468400126125a30,
    color 0x8259536793086446a59034817298a30678519a717a14262123540,
    color 0x4657988796a9351348781426a92562036a85737a5602151012340,
    reject 4,
    reject 4,
    color 0x9750a3845086642752a8075956a94301497a68974711232623150,
    color 0x63a2491670859a75268891057358974a075864254713241021a30,
    color 0x912546479037853894587a0361a68740689744567a23121012530,
    color 0x0643aa529875039a316731986578912957a804575628126012430,
    color 0x2199764383a4958743aa8761a3628782490654565605121012430,
    color 0x082994371247a895aa73056468a757516a0283685614123023140,
    color 0x236a14975a837a8946458a7385276179582605469803124025130,
    color 0x7133298a506387597607935a2985aa24069184565684127012430,
    color 0x2340897655a88a9147019365a8263157240686a55643129012430,
    color 0x04317598a607a41957923a48975832869157068a5632154042130,
    color 0x986a334a9598472564841068a97a426835960a250610231213540,
    color 0x9a802285638a7465793709a351a73962870464655614125012430,
    color 0x5672a392483a4798437420589a46563985017a890710162512340,
    color 0xa739223570856a654830a8978297378a094154655614126012430,
    color 0x75826923560a383753178694a9847482975605970610421412530,
    color 0x7a8329375674289764065a81a948501892a5765a5614293013240,
    color 0x964a4370735625387572948a7481931a854906938a10212521370,
    color 0x035854338976169756918703a8735726094854569724121012430,
    color 0x91787174335908453a663895a228a36219487a655604215021430,
    color 0x65741a4785a68983957274530a293360a17299860810214321650,
    color 0x175a4653808652762495697139a84286379508979a42131013240,
    color 0x25931479a0a178485608a1928379578306495a685614232023410,
    color 0x78a9294809734653a034165935a642435a6876145a10281681290,
    color 0xa3298a5761048743909572a64a758603879a129a5614382012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_2816 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 2816] treecertify2114_2816 (by decide +kernel)

private def treecertify2114_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x3784904a27865164a56271935a8448a3723866985601275013240,
    color 0x6290a358358667048a74248367597497428505970411213a13260,
    color 0x8192702a34a7934665743946214768a25978aa895603151012340,
    reject 4,
    reject 4,
    color 0x378aa64993667028a1504287566587443a8799515711232023160,
    color 0x84a296895340735673864305712a27938607928a5611495021430,
    color 0x81659307623958645389704789313294a5746465a720121412530,
    color 0x0356468a9717295497a434890562a4889305a25a6511372021340,
    color 0x02a387542398940715a74915a8976237a85906895634121012430,
    color 0x457603937a5248a9864a394807897560817569876512123023140,
    color 0x08938542497a2845182197034aa743539507863a5672151013240,
    color 0x082782aa35449856514197023a9763a2690786a95634151012430,
    color 0x297703a38425891568404856a769a2186a032a295641315012340,
    color 0x267958035796a484196593460736278417238a730810125425160,
    color 0x0292a837669a747a1841869a03a78639028674585634121012430,
    color 0x07847a36235894079a41614529a8a968539867055621362012340,
    color 0x2a3615958a6728034765306987a254637198493a8910412421360,
    color 0x8924097347608465156389587467421a3297075a5621315012340,
    color 0x60542a657843487647389703a57329528a964a959810121312670,
    color 0x027735848954a769134146028785796963085a825632191012340,
    color 0x854439057028633256779a1458a74592867a367a9a10121324650,
    color 0x93847168575693257936348701a736251986a4658002124124530,
    color 0x487291674596350853847087469a9a4981762365a610213231540,
    color 0x63278398497a84061576442a58472692a57399a55601318012340,
    color 0x245345a7a6904671879a01659297a15804a576985613232023410,
    color 0x36725482a490658362976a04359471a5a9748a870810213531260,
    color 0x6859a1439276457984342a7806974183679a5a285601312021340,
    color 0x84093956717954643a808a7265a7428368a7975a5621315012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3076 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3076] treecertify2114_3076 (by decide +kernel)

private def treecertify2114_3080 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x5248104a7489a0539357806975423677091a3673a981212321850,
    color 0xa3270974738a68a948136809367a591a840726525612416012430,
    color 0x3174408327399a6498a6757a816988942a756a655602121012430,
    reject 4,
    reject 4,
    color 0x0a41381764589074269257496a6548796351096a5913232023140,
    color 0x028496a419734608957246a15278785578269305a613231031940,
    color 0x07686955467859a3931a815a0267a377380594873922131012860,
    color 0x025376838918a947493a5718045269613508aa596514262021340,
    color 0x08475a353681496a342588320964896507314a792971212017580,
    color 0x03a947543185420669797835a2297825679a072a651a163023140,
    color 0x0758541935a3676423727a3605a64368045a116a4981242021870,
    color 0x79a490253a407958543341a26768420819365a368612187572940,
    color 0x0286534536a90734a67974813289aa651849047a7911252025630,
    color 0x57890634a694732356aa62570448a0734659134189112920213a0,
    color 0x0387554a776a3983956264038a984158a6027679a941213021540,
    color 0x084296a68474930597a137a18965a4813752a8075632126012340,
    color 0x867103a5384975862593634597087436792a1465a902128124630,
    color 0x86a243897430957839a76306a8a53708a26494695612121012430,
    color 0x485065957342864997a3071a58987a36780246437812121023650,
    color 0x097458268538a4847a97946201a7913a097582635632156012340,
    color 0x068a973578250392845345169a54726984a307a64a13121026850,
    color 0x36a05856475843a41731738a069a602467a854a95628121012430,
    color 0xa976873294876a433a14914506974a892a5688355602121012340,
    color 0x29132474578a9683685391627a7511780654986a5603452012430,
    color 0x467208954987145a53a85a370994806372984a763812321012650,
    share 0x23467485781603b385a4a9367291b783b4a10a755b16212024860 (packedPaletteRows 0 0x0),
    color 0x92748482a356977413512873a9a6865a2948087a5603151012430,
    color 0x8204a35980579464a374815769768a76321809785612325012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3080 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3080] treecertify2114_3080 (by decide +kernel)

private def treecertify2114_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x13652094784a6975945838a94749a517183a5a765602312012340,
    color 0x067339a2a7843a059516485693a57417628a02985612419012430,
    color 0x837340a927588634649a78319516719456a87a625602152012430,
    reject 4,
    reject 4,
    color 0x4285761aa43570617499578a3768409a35684584a813262023170,
    color 0x06a74957a244390638a62879a4954a72376859055611231031240,
    color 0x017383434524980667895a9873957639675408475622151012430,
    color 0x92582403584a63878479347251654673910587950a10162162340,
    color 0x068494737924563aa5136508127a9982067417a55623195012430,
    color 0x03a94764318642055979367227598826579a07285618153023140,
    color 0x87652a4562a13741683158673a58927469850987a903421012430,
    color 0x833906427a86573459a059874287979123086a785614125012340,
    color 0x37904a727435696831593807a518710895a468925642152012430,
    color 0x014437a9436795a7538703816835a8592704a9865622151012430,
    color 0x06485472aa7908759648256a1289329a7641094a5633175012430,
    color 0x098296385a645a09347186a489a7841719536a075612352012340,
    color 0x0a384377852364a9471951048a297655230876895692151012340,
    color 0x0977284387289534a4136196079a6456097826455623181012430,
    color 0x26546705a940a8964733285681657a948315798a7810312312460,
    color 0x84a038997457611293a573a876a522564a870651a931421025430,
    color 0x5634a6047a9835267457964889a16974830a53870810212521360,
    color 0x0943a4852a3649871351930a39a652590a7466425672151012430,
    color 0x464285997a239a688917410476758a46735a8a735602151012340,
    color 0x24359676748780a33a96198a4254685309176a730610252125340,
    color 0x874301967530914a28728179956a8a87596404a65613252023410,
    color 0x58a3874467850345279267a167a510631548996aa310232126470,
    color 0x8383546279741a574a9a496829a757a9258301566501321082340,
    color 0x6734235a907354a716890683183698059264129a5642157012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3088 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3088] treecertify2114_3088 (by decide +kernel)

private def treecertify2114_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x63985a9043214617a57108295675638456a878a42901232783410,
    color 0x806043523625870478a573986496824719560946a511213973280,
    color 0x0a6497384351854727692085857193895604774a5611232023410,
    reject 4,
    reject 4,
    color 0x347a685292468056a0471658a7394208357498949511231073260,
    color 0x72590616873048594a2138956784971a538279059631246043210,
    color 0xa219638389568a748649451a02574913a69584657501232023610,
    color 0x5264738a38104a9797470a6412698397056a84658a11232023510,
    color 0x726549a43870617aa450a682397859a3054678565611232023410,
    color 0xa42438557380579468910a246874a30a698579677612131023540,
    color 0x32a949148a6841785106a5928537a074395689585661232023410,
    color 0x4a8356763720492542038975571967950486189a9612163013420,
    color 0x369945a48a690124870215691536a07439568a875681232023410,
    color 0x36984378a798064a520719a6958a107563498a495611232023410,
    color 0x3994a4867a84012896025a9775386074395a88565611232023410,
    color 0x0a9327884354a709649984a257758411796a83055a21312012340,
    color 0x87402836a2515964469204798a9764a5a7086a755631312012340,
    color 0x427a39659a898a041488015726526086437a96477632131013420,
    color 0x81534989754087614a5018a6a36757930648567a5621232023410,
    color 0x028932aa534957876415780a6974837802a567a85614231013240,
    color 0x0a38635797a40637469718355a6922487a56045a9512821021430,
    color 0x04397829aa3604753168479a986a557a638903586524121012340,
    color 0x9843276a723457a6754156048928459a853676895603121012340,
    color 0x797803664120452938446893755a825918670a655812313071240,
    color 0x456027819247a39629361758973a86894a270a168a35421051430,
    color 0x68750794671a293140536748945a846812079a982812323036150,
    color 0x48795342a783a5546165874928a49927386a0a676503121012340,
    color 0x310499567876a42867928105a8935035789466855641232023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3104 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3104] treecertify2114_3104 (by decide +kernel)

private def treecertify2114_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x82746589353a764653a57904821a645341786973a901212021350,
    color 0x958668a537834623641a520478a7904375a967434711212025380,
    color 0x5263497035a836946752467886319108a4539a587801712921560,
    reject 4,
    reject 4,
    color 0x0934236573905a1871684579794a587593a60a786542121012340,
    color 0x062852784a76837359a973054654a393649a028949112a1061270,
    color 0x04a7534598a604932862687a34346878765a065a7911212021530,
    color 0x0468782758370993245a571846456269435801695931231061270,
    color 0x09a753189183a4237848250634589564037196a94971242025180,
    color 0x028a73631984a526545a0928a8746639580a77585614132023140,
    color 0x059879a45316132642643a9534a6575618490a856981272027130,
    color 0x384785047065437a95a73698192679601584263aa021213921470,
    color 0x276106a3729654a98698354747958a85741208349a01523423160,
    color 0x5a840173496a936150632987849a51759308a2837962152082160,
    color 0x0787423365a9432a51650a48a439785a240739815961271081260,
    color 0x8a61087785946a4a7920564973945a827a9605856931213031240,
    color 0x0587583391564aa32412630485947a376508a6a98941272027130,
    color 0x56820377909346835a696481a74a83761a5904a9a912152052380,
    color 0x54790a8a503a28634958675a34579768394202748912131017250,
    color 0x405579a37a3805a36617349883a24285467909487012621612530,
    color 0x0399378a4608541761684579786292795638085a6542121012340,
    color 0x0286a354630763a411735a985483a95426870859a971261085230,
    color 0x71985473620864a2639689057456a1923758148a9401324521360,
    color 0x517708564046153479a8536791a9846928750964a821323032410,
    color 0x25845a33687a059247839726735161a674938a866701412021450,
    color 0x8673045740697853a457891694a2526395480a165812321012370,
    color 0x57804820895327439149367835a8443729650931a961251671280,
    color 0x853043749875982362569407a74161978635a63a7601212521340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3200 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3200] treecertify2114_3200 (by decide +kernel)

private def treecertify2114_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x589836734a9348a9247675a10312a864716894650620125125430,
    color 0x6283a79835503a597a871a5492546346978104910710262126350,
    color 0x0636841437950652a83a5689254a878295a60985a941321021340,
    reject 4,
    reject 4,
    color 0x0659424277807156838975649715426418590a898513213063270,
    color 0x03873768942601917486a17495a26982896a7305591432102a340,
    color 0x81368a48997a436a357709358123a5674259a4565902121012430,
    color 0x4259a35876347a93785a2591046450a6348177948710162162350,
    color 0x3187478296357a946a359387a28592078645a456560a121012430,
    color 0x9723a42518a5075890832a9437954a01693756295614178032140,
    color 0x043a578693648714a16845792498aa97328605a66592121012340,
    color 0x096372374735088544a8562985a6467185930569a912132016740,
    color 0x36893a43787982794769853119a522741805a4560550126126430,
    color 0x6189aa50a968573188073459a3974298067a14657532125012630,
    color 0x8a9358a5063496138139a6846439a2a6479504567002121412530,
    color 0x0572934286a409a14687984a1548675859a732059613231017240,
    color 0x08934653779604a743913769a59852347a568465562a121012430,
    color 0x5043878a392a742749a42695086456175983aa968910312521340,
    color 0x839749435097a6654a309a37a37652a5074964655612121012430,
    color 0x70126a64546859574695a2035a83134798a618a79810342312750,
    color 0x0987a46537086a95359a47688569a32869570178a721321021340,
    color 0xa684a67325642581903475869768a827130a97a35410124327160,
    color 0x19a3751830985a83a496851947457623a7650a687924721021340,
    color 0x46927941859a8783749083456265475812069356a610213231740,
    color 0x383077614a2683625946397a9a72545a6297058127194210a1430,
    color 0x27a0598a45198798640791a2a7814394a50786548413232023510,
    color 0x469949576a845387aa532704847192617a5983560710213231640,
    color 0x23a675903574a397498603a28a7691049a6577a55641212021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 3328] treecertify2114_3328 (by decide +kernel)

private def treecertify2114_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x19465308a28a95847872494a175967936a372658a65560231013240, (packedPaletteRows 4 0x1c104d008a5009090)) [(0x124a6309598a48967876244a17659593a43725a8758650231013240, (packedPaletteRows 3 0xe080a9011220)), (0x31a89403a58742659978527649a81a45872963a5267650131013240, (packedPaletteRows 2 0xf0109120))] [exclude, reject 4, reject 28, color 0x71630a9643210836598724357192a8557196a645a802124574630, exclude, exclude, exclude, color 0x826a0395a85493a47383714689738a229715a6454910126026530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4164 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4164]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4164] treecertify2114_4164 (by decide +kernel)

private def treecertify2114_4168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0326a75a9a3975804461521486279978984356a0564872131013520, (packedPaletteRows 6 0x1a500922078903c411e2055090)) [(0x79206a46365790854598711058374347483016293a98a2125123670, (packedPaletteRows 4 0xa98054482a2215104)), (0x642a008343976085485126146257939757a9864098a7a2131513820, (packedPaletteRows 4 0x4a0154a02a4407084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4168 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4168] treecertify2114_4168 (by decide +kernel)

private def treecertify2114_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x423a780463862539a197452174a659a77a8256399a3560151012340, (packedPaletteRows 8 0x4c0415020a80513008890444222204f084)) [(0x02198a4831a365a04537495617869a52724689a0497873621021430, (packedPaletteRows 4 0x2a104ca0164415102)), (0x798346017a53928378351a678492a4951205897a564490126a26130, (packedPaletteRows 3 0x3e02268043084))] [exclude, exclude, color 0x429172365863598776a51087a4837a6512a966459a03124042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4176 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4176] treecertify2114_4176 (by decide +kernel)

private def treecertify2114_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x58726342939458091a754037568a91640861274964a7a1213083250, (packedPaletteRows 6 0x17400b8088a0445008a4407102)) [(0x6877a53295a6580289410436875916a440182679347a91213043250, (packedPaletteRows 6 0x1b04114088a012cc00a440b108)), (0x36945a68283758021765041756857a94802367497419a1231043250, (packedPaletteRows 8 0x3c0435021a8055300a89054442a2095102))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4288 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4288]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4288] treecertify2114_4288 (by decide +kernel)

private def treecertify2114_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x472150199a87836453764a09482a568a79a39510875562132032140, (packedPaletteRows 5 0x98804c043d10224803220)) [(0xa2974039471a0754685a36618759498452326a98705561321021340, (packedPaletteRows 4 0xac0856020a8411220)), (0x42957839736401a69a1785904a58286a743a8015975651232023140, (packedPaletteRows 1 0x9820))] [exclude, exclude, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4354 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4354] treecertify2114_4354 (by decide +kernel)

private def treecertify2114_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x21497a24389583674a97837058a9163a95582a46465560121012430, (packedPaletteRows 3 0x16020e5015220)) [(0x08263a59367843a75a56437814a09149869a4816546972127012530, (packedPaletteRows 2 0x228411402)), (0x072943483867536941a957851a90367a58985746456a62121012430, (packedPaletteRows 3 0x3d041e8047280))] [exclude, color 0x2165439738198a58a61407a65389562a256986459730124024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4356 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4356] treecertify2114_4356 (by decide +kernel)

private def treecertify2114_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7635027995a848703a69352906158456084369173288a1142142350, (packedPaletteRows 4 0x7c403e081a8055220)) [(0x721a604843970397a35a499a82546456896a1570675581212061340, (packedPaletteRows 4 0x7c0815200a8407220)), (0x3129703578a406a95a6738845a3715836a972850546492121012630, (packedPaletteRows 2 0x265013220))] [exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4360 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4360] treecertify2114_4360 (by decide +kernel)

private def treecertify2114_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2749a723856463749a31859a386389a510892a45456560126012430, (packedPaletteRows 7 0x16021e900f4207a043d011e8053220)) [(0x274989233a84637a9a71655a683839751068549745656012a012430, (packedPaletteRows 5 0x58802c0416011e900f402)), (0x27489a27986463a57a51343958637a891089247a456560126012430, (packedPaletteRows 3 0x16021e8051220))] [exclude, exclude, color 0x214a57476786348935a89a569352a602859474a95630121012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4368 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4368] treecertify2114_4368 (by decide +kernel)

private def treecertify2114_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0348787643a125a09a29a6938475984692156780769651123023140, (packedPaletteRows 3 0x1d00925011240)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4384 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4384] treecertify2114_4384 (by decide +kernel)

private def treecertify2114_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x04257a79239a63474183168475998a5739528a60a36658121012340, (packedPaletteRows 3 0x250216500b220)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4416 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4416] treecertify2114_4416 (by decide +kernel)

private def treecertify2114_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x26a93487a32494a06579803a9567815307925841456561126012430 (packedPaletteRows 1 0x5808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4640 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4640]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4640] treecertify2114_4640 (by decide +kernel)

private def treecertify2114_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x012a486957348069456a79438a1a695483a79520372652151013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4672 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4672]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4672] treecertify2114_4672 (by decide +kernel)

private def treecertify2114_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0149257aa87a536973848369501a256868204957498563121012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4736 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4736] treecertify2114_4736 (by decide +kernel)

private def treecertify2114_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x02a92994676584378145138650aa538787402a6947a563121012430 (packedPaletteRows 1 0x5408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_4864 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 4864] treecertify2114_4864 (by decide +kernel)

private def treecertify2114_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x086583a4493197806a42712796a487a49531678a905561232023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5122 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5122] treecertify2114_5122 (by decide +kernel)

private def treecertify2114_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2863304a87395978675a861479a039a273615298465a90124124630 (packedPaletteRows 1 0x5820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5124 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5124] treecertify2114_5124 (by decide +kernel)

private def treecertify2114_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x05133976948a64803a697147351a88a7721869405648a2125025930 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5128 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5128] treecertify2114_5128 (by decide +kernel)

private def treecertify2114_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x723a293494780458a6389a50367a897380562749465561121012430 (packedPaletteRows 1 0xfa00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5136 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5136] treecertify2114_5136 (by decide +kernel)

private def treecertify2114_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5a89a02327840467337436719856239a7458a960465981121062430 (packedPaletteRows 3 0x2e8017100b808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5152 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5152] treecertify2114_5152 (by decide +kernel)

private def treecertify2114_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x08844a26754370697a1562798a4a91781358a960263563152012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5184 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5184] treecertify2114_5184 (by decide +kernel)

private def treecertify2114_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2496073837a8354752a468715095a697305a62844a6891121026370 (packedPaletteRows 1 0x5808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5248 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5248] treecertify2114_5248 (by decide +kernel)

private def treecertify2114_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x386a07897474863a4195153a6079263a07a42968498562121012430 (packedPaletteRows 2 0xf4007820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_5376 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 5376] treecertify2114_5376 (by decide +kernel)

private def treecertify2114_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa385497a6453267593216816807399723a92a874546780121014530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6148] treecertify2114_6148 (by decide +kernel)

private def treecertify2114_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4038253763945106774a6997508427830684291386aa91215218670 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6152 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6152] treecertify2114_6152 (by decide +kernel)

private def treecertify2114_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x368a03147946a2758629388639595723485926705a72714210a1430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6160 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6160] treecertify2114_6160 (by decide +kernel)

private def treecertify2114_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34836017976109a452952879316a5837795a86404a8561252023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6176] treecertify2114_6176 (by decide +kernel)

private def treecertify2114_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8538207a346918a53194062594874a95974180a3463a91272067150 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6272] treecertify2114_6272 (by decide +kernel)

private def treecertify2114_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1287a4243a3465793718758369a6a978a9628041456560125012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6400] treecertify2114_6400 (by decide +kernel)

private def treecertify2114_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa2408685370497a14683791548a679252859637097a563121012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 6656] treecertify2114_6656 (by decide +kernel)

private def treecertify2114_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x860427473aa84923569a98a61747a45662739580591291321081340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114_7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 2114, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 2114, 7168] treecertify2114_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2114 : Classical.choose (branch_form_goal 0 4 [524, 530, 2114]) := by
  apply from_cover_form_goal 0 3 [524, 530, 2114] [2308, 2312, 2320, 2336, 2592, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 4164, 4168, 4176, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400, 6656, 7168] [4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 2114] [2308, 2312, 2320, 2336, 2592, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 4164, 4168, 4176, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2308])).mp certify2114_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2312])).mp certify2114_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2320])).mp certify2114_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2336])).mp certify2114_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2592])).mp certify2114_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2688])).mp certify2114_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 2816])).mp certify2114_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3076])).mp certify2114_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3080])).mp certify2114_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3088])).mp certify2114_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3104])).mp certify2114_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3200])).mp certify2114_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 3328])).mp certify2114_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4164])).mp certify2114_4164 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4168])).mp certify2114_4168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4176])).mp certify2114_4176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4288])).mp certify2114_4288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4354])).mp certify2114_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4356])).mp certify2114_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4360])).mp certify2114_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4368])).mp certify2114_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4384])).mp certify2114_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4416])).mp certify2114_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4640])).mp certify2114_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4672])).mp certify2114_4672 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4736])).mp certify2114_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 4864])).mp certify2114_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5122])).mp certify2114_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5124])).mp certify2114_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5128])).mp certify2114_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5136])).mp certify2114_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5152])).mp certify2114_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5184])).mp certify2114_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5248])).mp certify2114_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 5376])).mp certify2114_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6148])).mp certify2114_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6152])).mp certify2114_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6160])).mp certify2114_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6176])).mp certify2114_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6272])).mp certify2114_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6400])).mp certify2114_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 6656])).mp certify2114_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 2114, 7168])).mp certify2114_7168 ht

private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [2114])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 2114])).mp certify2114 ht

end RangeProof2

namespace RangeProof3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree1044 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x2b5348b9932b4710561754a0249b7ab0837691975663162012340, (packedPaletteRows 20 0x2c014d2022600722088a04448222211102a848541412091503075205a412d205088474285212210890824)) [(0x1ab830852a34741b937694903768b934278056595628126012430, (packedPaletteRows 14 0x704038081c0155081e480d10278245b201d8414a8075105230291214884))] [exclude, color 0x4183a70923785904a9475ba9887ba2357865806123021512340, exclude, exclude, exclude, reject 27, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, color 0x83423b872ba4b315846673859ab70145879a756056216012430, exclude, exclude, reject 27, reject 27, exclude, reject 27, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 27, reject 27, exclude, exclude, reject 27, reject 27, exclude, exclude],
    shareMany (0x1845a3b0963720ba4794479a61a8549b3625a6250521031613240, (packedPaletteRows 15 0x45202a810b28029202c880e211308478124a881d2210908b4813a14210912824)) [(0x12bb305a4278a6073984894ab5748b53a298b5786031021512340, (packedPaletteRows 19 0xe080702094802a045ca02644090c0a8245b2011810ca4064a04a4415208c8c064282212190894824)), (0x14790368b385a47028545a7486785462ba6576250921031a13240, (packedPaletteRows 21 0x38201c085d2026601328099204c880e2107104a8605c242a0911024364032c02d209489034425a11290616824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7495186b7637089540a492686b7930954824aa2125132031560, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0899473422836173a4467565970ab2169a0963ab5615215012340, (packedPaletteRows 19 0x5e021ea0114208a044c881e210f104788154212e0909030b64042a02d481690284602a242d0a0e848)) [(0x085973426a29371486148b4807b96b7592980b975633621012340, (packedPaletteRows 21 0x15880aa400d08228115280a86024242a108f04418185340159014c08a580529029281491044845240850a14848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2930916748765530bb473b89234591654778a50412062126730, exclude, exclude, exclude, exclude, exclude, exclude, color 0x839103474a23048b96b4a6837b786aa8b77299b211052612430, color 0x0a54b69567312970446743b85982418a5b3a851126123023640, color 0x2133045a8726a85784368734aa6481564795249016012712530, exclude, color 0x042b36585983a0489a2a49b8613745ba2998b65216316013240, exclude, color 0x0a8374293a146073b4585ab366273b764a4a256b15215012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0829347baa9477140816b3286bb81693a9b686b25643712012340, (packedPaletteRows 23 0x6012a9013220488454300a120708478240c0915a004c8056042ac00d500aa4054a02a4215208a90254602a21150902844)) [(0x3a8492098954301647715ab7a8827656732981a55643521012340, (packedPaletteRows 23 0x15402a810f220b8884c241a1081050082234092da010c8026045ac02d5016a40b4a05a42012096902b4605a212d0916844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a34879b347129735759890ab81b5a5ba904a65124152021430, color 0x019a374228578490373859a474a785596a6295631a251012340, exclude, exclude, color 0x075489636a919458746b03686351a3480537b51122192023460, color 0x794405178375831a29356472a5463286941696901a021825370, exclude, color 0x08377852a46893734ba64b025b68ba035892b56411251012340, color 0x246a67903570984927a537289753341658a540b111062326470, color 0x0837967496483a5a5879ba765a893a5806b2356211251012340, exclude, color 0x05986347427b7948aaba0832b6958459b7b7256311251012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2689704a33924a16513b85b5784a4a7b982767195603125012340, (packedPaletteRows 21 0x178102c043520128115240991004442220950c0b8481c212e0a08d0096405b08218116a80751022482d2112890)) [(0x13ab42b434856615393ba7058746896a77928a765608125012340, (packedPaletteRows 19 0x16400704038081c011540268417280b9204c8802220510898185320098110a8045105a442d2116902)), (0x247a903247a5897531836b8564a7b487168ba31a5606125012340, (packedPaletteRows 16 0x2c40160212841740819104c500222130c068424414260914c8035804aa0254416920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0374894a5a9183042ba9893b8a571239a7b4465125125021430, exclude, exclude, exclude, color 0x03854a484371270a9a28b7945a79b89587723651152a3023140, exclude, exclude, exclude, exclude, color 0x01b894243b74a94a976617a0b92ab18071a7856336296012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x042a438a665391b4a815379ab7067b229045ab795638158012430, (packedPaletteRows 14 0x2f004d4804a103d0206480711068601421260a1103026400a88212216884)) [(0x025977934438683b5147866b2709365a8097bb285614152012430, (packedPaletteRows 21 0x158042a404c9006440f108a8823c4092108d050a822540925a014c80561052c0295014a20a4905244252046890)), (0x47268079a3a57a569b9834205b8a9a813b8078525613612012340, (packedPaletteRows 19 0x2700134009880bc1026042e840f408694034880a12150441812132025440e91034823a40ad1214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x492693a4b23871459b751687b971b98058673ab25603152012340, (packedPaletteRows 20 0x4c40260813010f4083980349002208509088185c0929a010c80761052c00d5010a20a490524221208a884)) [(0x764230a89985a367b41385146782765b53786a925601251012340, (packedPaletteRows 22 0x1f40178047c014d200a500922008821c30261213084b8125340119016c2046045ac00d5016a20a4905242292096902)), (0x342712794a4598a531ba366a89b983105864798b5606152012430, (packedPaletteRows 17 0x7c00ac4025082e810f28079201444022085102a8425c121da004c80a6105a881d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a44a10695877908428934823b57657a397b5b750612012521430, (packedPaletteRows 16 0x3e005e0086a015480aa100c422e204d048b6805b082d8116b00a52042882d2416908)) [(0x089433418a7927a0368a7575b8931239b9684ba75615215021430, (packedPaletteRows 16 0xc085e009a8411408494014901a441509068184c0911a012c20b51022502d2208902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x68a90082a469454367131756825968b4a9a495b123023132460, exclude, color 0x4187353aa54302b7276846a7853b27168a89656014215021430, exclude, color 0x79205348a87b43093a79193a84839156746b780215042152730, color 0x078a37644389670a42b293b87ba98489b632565111a62023140, color 0x0486341896b7242934585039612b68a708ba956315215021430, exclude, exclude, exclude, color 0x367a018395903b2843592658b159867b49b4906412012521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017a9943879332704b85464a896a4598576a32315616251021340, (packedPaletteRows 20 0xbc1006012e8415280a9105c4826209310288425c0c2e0496d0076103b022d6004a40b4a05a422d2096902)) [(0x049b33418789a720528579876b6a75b95b38a12a5613251021340, (packedPaletteRows 20 0xbd0006011290094204a045ca02a4807120688454301e109505098224b02116006a2044a02248112116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x234485817a36a7498795332931a5a0948619756012562021430, exclude, color 0x089b34174387459872570962a56865870312956316251021340, exclude, exclude, exclude, color 0x365a71876b029428935907b748b6093b5712656413251021340, exclude, exclude, exclude, color 0xa934398ab628452b4a84705b865a50a6b315696013821521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48316706a394075524912547866b784973b68b89a912032523140, (packedPaletteRows 10 0x22900124078903c40a6088b024a6101b02016016908)) [(0x8b9143b60a890755246125468796a8443a5696a970120325231b0, (packedPaletteRows 21 0x11a008c104601230047500ba405d082e81152803884542412109304876803b022d6016920b4883a421d208e902)), (0x7a3859041b54065428a62476855a63436ba7119a6812032723150, (packedPaletteRows 21 0xf8207c043e00a6a017480898044a002481314098904c44262113104b8481c21120496c20b60402c02d4416904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a944319b4a7808ba0b79a49a7543087b115686512532023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073b438a15989834ba24958903ab67a922ab40845615125021430, (packedPaletteRows 12 0xbd003d401e900f4206a040ca00e240710868244c11098406c08)) [(0x38964ab815a727304924a5083b96ba39870496845615125021430, (packedPaletteRows 16 0x3c401e082f011148069800ca0264415140a8883c410a0905044781213082d4816a20)), (0x329a864914737b408823b790b63ab78a20a8b9445616126021430, (packedPaletteRows 15 0x1e022e81032807920344826120f0507822440c15900ac2056042aa015480aa20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b84a37064189074583495a987321739859a775a0612012521430, (packedPaletteRows 15 0x5f002ea00d480ba105d020e600d280686034241a1095030881252a02d4806a20)) [(0x728b11a749736245a845630546879a4b73892ab65603125021340, (packedPaletteRows 14 0x1f0045408b9405c9022441112018840c40820a0d04868224b20218102a80))] [exclude, exclude, exclude, exclude, color 0x34952567a620ba715b4871953127846b9ab69a4103243032650, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x18ba9674298376959a54886a123a58570676a65041251012430, exclude, color 0x4973aa023b709858143198ab7b589a895ba1b06723021512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b83a8a013682096a57249a9475894775398a6250613012521340, (packedPaletteRows 16 0xbe0026201308175001a405d082681072207882444086108505076105aa02d480ea20)) [(0x298a73641539043a8794656087924568a0673b395612152021340, (packedPaletteRows 13 0x178027a104d0206501522078905c40a20496c8086105aa02d4816a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x21597437b383468a689baa4b24b5839107a9b56012612021340, exclude, color 0x58290a8ab63471389b62a958145613579469b76013042142380, exclude, color 0x427aa40931706568a9559867286a159a8372306319012521340, exclude, color 0x4a8a49318b09a58724529847a594159a8372b06313012521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a73a1806319704a5b947397b258973419b8584b0652012521430, (packedPaletteRows 17 0x178206a4055082a810d280b9100c4212208d0c068482421260a0f04436405b02295014a20)) [(0x2a73a160b347408955934878b2681b78149679470652012521430, (packedPaletteRows 15 0x5e202aa015480aa1055020e601728039205c21160492c20860452a0294812a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2573998416a0a657384721a86173a4658798265104352032410, color 0x4a160245867593197388a153285a2a948697a06734021512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084783a4a361179b84ba2b94a7697849a6708b575612362023140, (packedPaletteRows 11 0x6040e600710838814c211a090304428184c09258106a80)) [(0x0352398a847172b45ab447b395b9a78183a076a55611285023140, (packedPaletteRows 13 0x1810bc044d400e81133007920148826208d102a8182320258116a40)), (0x07485367a3911849b4ba2ba5096754a9a0658b985612362023140, (packedPaletteRows 12 0x2c083d201e840730089401c420e204d0481822140c119006a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49512a5734b78a2748a954ba834230b85ab9856011237023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa4982984243937a136ab017894b87646537897b25601261012340, (packedPaletteRows 15 0x57002b0215808ac023e00ae810724089104c4226204d084b82434111d8106a20)) [(0x429a7348b56374868a158294a71a8790367599125603152012340, (packedPaletteRows 17 0x178804c1026020a9015300a94034880e24170c0b8485c2106090d03056405b082d8116a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x345245a2567794963a7936586725016a849a868103213012450, exclude, color 0x394a9876397b14385b169875274678325965706201021512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ba8052aab4960573364163845925682385974895911024312760, (packedPaletteRows 13 0xfc007c402600aea0174209a0404c01a480d0c0a8481421119014c08)) [(0x9a5b284a7238436091850164878a9756035793795641251012340, (packedPaletteRows 14 0x27020f480aa1014c01e5017240288414409a108904868125b402d9016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09842438894a7a531a561a0769b7259a293076575631521012340, (packedPaletteRows 12 0xbc045d0212441710888604424221097048b6805b2021840ec08)) [(0x09a4825378bab76637b4a7b408248a539028a1565613126012340, (packedPaletteRows 15 0x4d4026900d4202a0444c01e5011102384254142e0917044681813402d9008c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9168053a37280947a2b1a746b854b76438516b266b15032423170, (packedPaletteRows 13 0x13c000c804e082702138089c024e009e4417102a8481414120494c20)) [(0x594860b93706b842a675721638b7539184573437a912052321460, (packedPaletteRows 9 0xb840bc044d2026840d300092034422da008c20))] [color 0x24710a337058b697524685b4aa82b391a889656143215021340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2876037592b038613485489b76a9b2431789b9ab5645215012340, (packedPaletteRows 14 0x2f08058021a1045021e501724008885442022089090384254121d840ec08)) [(0x18763923a445ba6793a49a753158627a2b796b460601021512430, (packedPaletteRows 11 0x5e00a2a0054808a103c880e211309048225b202d8416c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x876ab2a8248b4390aa9b450539873961046789b75615215012430, (packedPaletteRows 12 0x8c013d201a600528069105c502e2217108b8820c112a0603024)) [(0x27a48ab33ba203859495b66508a3926104678b895614215012430, (packedPaletteRows 8 0x2c013d400e900f420a9104442060883024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17a320b48b9669753356459781928740835b7b785641621012340 (packedPaletteRows 10 0x2b4005500a98044a02a4815220288224241a0901044) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, color 0x63072963758904b439a4536154a647861aa4b09217012a12730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b0b170336597847829a809526468b3a5670b9a56316312521780 (packedPaletteRows 10 0x1301058027a10250206210310488485421160915044) [reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7486b3612054ab52454179823b87603587ba785016231723640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x279a3013488049a4793664a95859a47a87625b580613021521340 (packedPaletteRows 11 0x16080b01178027a402c420e209710218483414220915024) [exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x975a80343489490762567162a784a846173915850612032123540,
    color 0x14a726a489723857a415835a04967289453179386506216012340,
    color 0x349380517a8547a6329763a2960564505798a56a6812182021340,
    color 0x7a893824948341506175697584629a7235798a565603621012340,
    color 0x29a00a7532847584a57386153464a2958971647893160231627a0,
    color 0x4386297478a29a531975176984945865a0678a236501251012340,
    color 0x45a680a3656401352384285791378957a64899370912042127650,
    color 0x695a4623877205415793917682873a946953aa423801031216470,
    color 0x532a9832670136518a94807a469745a760893a936547251012340,
    color 0x47089259a884a731a834a167097245990a6572636531251012340],
    reject 23,
    branch [
    reject 3,
    reject 3,
    reject 65,
    shareMany (0x03213b958657a8908ba32a78b6967a356477b9164711052625130, (packedPaletteRows 23 0x680228417300b8845c410a0a15044a821140c11a008c08260122c00d5008a4044a02244112108902a4482214110908842)) [(0x06ba413a995842602758375b86782b98765b93675611923023140, (packedPaletteRows 21 0x15a000c083502066015280a920548812280310238482414120917042a6804302116008a8074485214290914842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73660492aab1350ab47941573527b956b5a688b214023132640, exclude, exclude, exclude, exclude, color 0x0741b9a443862782ba67b049a674807ba531956311263023140, color 0x479686805a3807565b527a427a393786a349201121014243650, exclude, exclude, exclude, exclude, exclude, color 0x384a7940a4910756b38826b95b59389a6b7b606213012512430, exclude, exclude, color 0x387a50b631048a35782473664139564747ba60b215012612530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x2341b401a5340657a68b85267468a34b67a85986a712032583140, (packedPaletteRows 21 0x58207a104d0086500124019104c40ae109704496804b08258100b0095404a8825241291094844a41251206884)) [(0x27619904a356085b81764b396a67b248a1b72538a412023573190, (packedPaletteRows 18 0xf10135007a010ca002481722098a04c482621090908842240c218400b0095101a4415120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x5a9081643476506317272916bab534b87a958b02130412a4360, color 0x2164730786ab65a48969471b359498247b84a7b012321013860, exclude, exclude, exclude, color 0xa3480264431075561b72895646b7345b8a98ab7112032583140, exclude, color 0x673972105b8065485b6a48725b9414867ab9480312023473150, exclude, exclude, exclude, exclude, exclude, color 0x734b0893408582196184675a67944935675976a212031513280, exclude, color 0x6437085919640ab2743a57b613697b142656480213025125430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3287107b469a46514a98ba6427a54989a868261a5601532023140, (packedPaletteRows 19 0x1f000f2007880bc081e020a840f280792004442e1217050b8180c091da016a80b5103a421d2052890)) [(0x2853a04b1635476187b57b348ab76a5a7b69138a5601268023140, (packedPaletteRows 24 0x2d0016080b01058029a0124900222131027848542112091304218122340258412c08560122c0255012a2044904a44112112890)), (0x27b34079a6974b51548bb845a793a8281b9a15375601325023140, (packedPaletteRows 16 0x2e0016082b004f40839400c8802220d09068422412298116c02a58022a01d2110890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 24, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x1843a9027ab4905b7163728465589416b7a237680653012512340, (packedPaletteRows 15 0x5e0822841330049204c4826221310498813c242e0608c20b6045b00a96012a40)) [(0x3540819a4468570a23956725187a68396a4b68742012032136450, (packedPaletteRows 21 0x178025a045d00aa440312018840c40a20897042a8184b402d8416c08b5802a902d4412940b4904a44252112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3189a063769024a755279a6857166a79a728506413012521340, exclude, exclude, color 0x0982157b53042436a3625787a196a68967a8989412013531420, exclude, exclude, exclude, exclude, color 0x85a078465679947322945a813a587605326a46a012312431780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x4187a830593208b9724a3597a863a75a24875b790614021521430, (packedPaletteRows 14 0x26840d408ba014c881a2115084382814120e0613024b6104302255016a20)) [(0x21586a35b8704376a74b37018573829508a624659b12421041630, (packedPaletteRows 15 0x55402a6017280891054501a2415110a8841c2416108703096102b02195012a20))] [exclude, color 0x347b7a95468429b361538676825b92b754a9706013021521430, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x32b875a6a1106979836a5798b9273a67ba465580131250b2630, exclude, exclude, exclude, exclude, exclude, color 0x017b78a985a92459b830167a936b62470846856314921021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1387465a426098785a34b38547a742627319a7155601625032140, (packedPaletteRows 18 0x740178103a041d009a241711068815c24020a15048b81844092d8410c0886015aa0254816a20)) [(0x398791264250a89856bab786396ba572761a13b55601523032140, (packedPaletteRows 16 0x4c401e08268113402198024a01e440909008284409118408c0886014aa0114808a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 24, exclude, exclude, color 0x376a44782b184b13627b54859b8616979823b60053012512340, exclude, color 0x28490b8537651762430769b9876b7b05ab39265411253023140, exclude, exclude, exclude, exclude, color 0x042a37b835497084951a4b79ba4579a5a7b5165122391013240, color 0x183a06478049579839275b4491b7781bb378506253012512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x385a70355692b644a279a4069a685106b97b249a6411234023150, (packedPaletteRows 15 0x47000f10078083c024508268111402a9403c442e204b090782814121d500ea40)) [(0x085a32b552747903981a98b7b948378495b9b2786411342032510, (packedPaletteRows 11 0x604030095300a94054902a440511066042b0099500ca40))] [exclude, exclude, exclude, reject 23, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5b6128579a393a680a649a79269a645b2839a640112b3032510, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, color 0x0713b89a45893a598a40ba2b832b05a87a84b64511324032510, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x3847213565b4827b14b167a8985b20a9875ab7865601236023410, (packedPaletteRows 17 0x78803c041e0126811540279802490062115102b8284c1212088904296102300a55012a20)) [(0x28b7316469a493a415b198a6982b305248ba45865601326032410, (packedPaletteRows 16 0x7d001620228413408aa013cc01e500f24079100c422a2057090b8283b081d810ec02))] [exclude, exclude, exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, color 0x4a93451687327ab157864a7b522b87a6781ab06604021521340, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x2b553476a7408754896a0897794a19085631b9248313132012570, (packedPaletteRows 14 0xb80058802c085d402e8417408a9401c421a12130844818240919810ac02)) [(0x27a30b56437894a649b4850aa8947901628158365611325023140, (packedPaletteRows 12 0x2e0016021ea00d4207a0144902e1213084b828340c2da014c02))] [exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x8430a347729559b073684b96749165072ab9665161253023140, exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareMany (0x2487803b658a5b1627931708195a2074a653ab675641253023410, (packedPaletteRows 16 0xbc10160092840940269404450262211108888244409a121305098185c09218110c02)) [(0x7689293b436068b74aa04b7916485b40a82329745a12183013260, (packedPaletteRows 11 0x3e201f010f8046a1014c0265015050b8222b4015840ac02))] [exclude, reject 23, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 23, exclude, color 0x78a5394624326b7b19765532a8496b7a6a78506103021521430, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareSome 0x074262a745394953a8370684198568a9507a8617b612153031240 (packedPaletteRows 13 0x134207a0434c00a440d120688244212a0853030b6802b08118116c02) [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x8450256310736a749a97b8547a8595a74361a73216132042680, exclude, exclude, color 0x24902435747ab890b75941978a83a602a791868512135031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x83a26742707b51b569b3069aa59269045a7796a35611253032410 (packedPaletteRows 17 0x11c004c4046102304118108c04460123004742049405c441a209709098420c0c118408c02) [exclude, reject 23, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x97356319a8420744786a0476921a458810763b855623512021340 (packedPaletteRows 12 0x9c404e082701138046a803d022a500d108688154242a1097042) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, color 0x09735b624879b43574827068a791610584b8656123912012370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareSome 0x0413286a3a8754965787450ab4856920618ab7385612367013240 (packedPaletteRows 11 0x4e012e8115402298014482e210510298425c122a0853024) [exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7a8405a60239978853762368574178562976860134012521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2ab715958406739b48810497637b50897327a12b5642531031240 (packedPaletteRows 7 0x16800e840d40899403442220a09048) [reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2597501aa8684073285673816a4973a6a95276450613021421530,
    color 0x7319418a346a2709528628759a6a598375187a565601632023140,
    reject 23,
    reject 23,
    color 0x269008a57265a767434791853947183154664829a513032142670,
    color 0x419a3086a970458a477518636325884a6921769a0623021521430,
    color 0x9729605843804a43728a7619728a94315785649a0512036136420,
    color 0x93187624a3674a96485296a747a2871a5038a2596501839032140,
    color 0x7802a42493068436a5657a919a317a79648894655611235032410,
    color 0x38097685a7104134789a3265561a9a4568947a256023012512430],
    reject 3,
    reject 3,
    reject 3,
    branch [
    shareMany (0x4387a5039326190a6a47826735a5198b857276a50614012512430, (packedPaletteRows 26 0x1310098029a401d080e8113280b8821440a21213084b822440c219016c0876015ac02d5012a4024885a422d20568c0b4484a142d0912842)) [(0x8723a058195b2403697a4b3a82b3a975746a68499011052625130, (packedPaletteRows 23 0x3f002310118087a405d021e8043280391034482e21170482821240c0d8104c02954022902d220a90864813a242d0a08848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x286033579876083b3944927495a65647679847b112052415830, exclude, exclude, color 0x528938647ba45467a7a5681a173201473b47660120326123450, exclude, exclude, exclude, color 0x492058a3ba8107587957983a314957467a594b9213012412530, exclude, exclude, color 0x074728a43b29aa9b48a35071237bb07495ab756315215012430, exclude, color 0x314a92863807957966257a3a5971785697a2506413012512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x2891037654b3b7663289058734ab329964a274657a10125415630, (packedPaletteRows 17 0x11c002c402d20228111402b9200c882a2113084b82854122e0892c80851042441d2110884)) [(0x072198a33865ab96438b930b6a2b893b52a094565614126012430, (packedPaletteRows 22 0x1f800f4807a103d021e805524019104444222091102a82413202d810eb00754022881d240e91074842a411d120e884)), (0x72ba408b69373651a589953807b27688024964655614125012430, (packedPaletteRows 15 0x3e401f0085480a98054a00e480322068481c120d9014c2095401a88292406910))] [reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x32508745a9365971b90a852ab684416b7a6b387120372423150, exclude, exclude, exclude, exclude, color 0x245584736949a5b62038715a9b5271684983960170263123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12a35846927447573915087a64698a1a986b762a5603192012340, (packedPaletteRows 21 0x3802ba0144c00e501112008884440a61809048b8213c092d9014c20b6045ac02d5016a20b4905a44112104890)) [(0x8326390b25b470319673a4596b47165b7655b9280614012512340, (packedPaletteRows 27 0x47002340119008c4046082302118083a014cc02a221310898823c300a120f0507821540c299014c2076045300a96014a8095105248292114902))] [reject 3, reject 3, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, color 0x23a50465b7497282573985ab758aa2194187389101423034150, color 0x915204627435a1b957398146ba373892ba37656402651013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    shareMany (0x5987b634b4a4282b95307851a951617a6942439b0610263123450, (packedPaletteRows 17 0xba00ac044d202a810f28079203c881a2407090b8425412220494c2086044300ad6014904)) [(0x9b5743ab68a455249617496aab79220158783a570610326123540, (packedPaletteRows 19 0x4f002700918026a405d082e804730079401c4222204904818181308216010a2084903a44212114904))] [reject 3, reject 3, reject 3, reject 3, exclude, exclude, exclude, exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareMany (0x4a5b7b5238416a93746a3b755926b082546974a58010127612430, (packedPaletteRows 11 0x16202a9007420aa044d00a6204d09018240c108d9004c08)) [(0x5244723a93667a8354086237136958a579696a81b010152712430, (packedPaletteRows 11 0x2e200a804928049203c421e2055090881223202d8108c02))] [exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x69585a18b769365809b1712ba3036784798b5ab210235732610, exclude, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude],
    shareSome 0x0789376243815a16756987044a526b50683821a75634251012340 (packedPaletteRows 17 0x17804aa103d0226600528099105c410e205708418285c112a0615024b6404308218116c02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x327016876b512973aa893759ab7265b9a1456b6103028528130, exclude, exclude, color 0x5940133774863249b86252487b32958767253a8106016521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    shareSome 0x29a435889b701536789a7804614a678b096731695634521012340 (packedPaletteRows 13 0x59002c4016020b0093408398054a02a480d220b88244212e0897024) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x37209a84231b45795208ba19ab46562a03a7965413951012340, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareSome 0x4b622395b487639374105386a9865087645956818a10241512730 (packedPaletteRows 9 0xf8404c04550226804510828813c302a090f042) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x843370976093a6971ba542465795a6275b71806124021521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0xa439637b23826178596a0854379782a5096826457a10124514630 (packedPaletteRows 0 0x0),
    color 0x891731a74a52396425686a7809a5297695a9875a5604128021340,
    reject 23,
    reject 23,
    color 0x3a502486754831946302584749875a863757629a9510132712640,
    color 0xa1693074238051764a7396a52a857542768957610684021512430,
    reject 3,
    reject 3,
    color 0x740842a391758415a9803597a295369240895874563a127012430,
    color 0x4304982969704a68755963813a725287564754816013021512430],
    branch [
    shareMany (0x6487a059339682b9a59a61a7b185b328716708575012325123640, (packedPaletteRows 17 0x9c00bc0405401290094404a10250202600f22008885424260608b0045402244112108890)) [(0x92637740b134a68459478a08157b8a932b980a585012325123640, (packedPaletteRows 20 0x9d004e042a804d24068a03c421e208f10268600c211a088903066803320298116b007540224411210a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94724023a7a53a698389680547a564a86069756131217012340, color 0x41265305897b397b8b8969a5178a262965a3756013721012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06957ba9857a2584146980475ba2597860ab741162124023650, exclude, exclude, exclude, color 0x4a5783609329846179a0694787842a357098b60512136213540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x495780234278b169b5a43930a98b6a8b7a089b5a5631215012430, (packedPaletteRows 16 0x4c40260086881340829403c901e440d10838483b202d8044b00b540524409204e890)) [(0x08294a83727433a5496915490578756b28015798561312a012340, (packedPaletteRows 20 0xac80350822810d220a89054442e2095102b8425c110e0849030b6805b202d8050b00b5405a442d2054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41275803b379aa95ba749862b98ab48729b7856031512012430, exclude, exclude, color 0x3612045317840875798086b518b97056b69a49b124273523410, exclude, exclude, exclude, exclude, exclude, color 0x01956830832b7467496657498465a4753759894212013813260, exclude, exclude, exclude, color 0x01957384699a60578a5538a7645664783649ba8212013713250, color 0x088735b272431968593b44b9806216a06337b56641215012340, exclude, exclude, exclude, color 0x65245897360a8147894490573ab6ba768a7b997121215025840, color 0x9475845632086791586603854465b074a37928b212913013260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2184705627936a934584933a86b3a8697ab6a7985601215012430, (packedPaletteRows 19 0x26800b10058082c010d10068109280a92044882e210110478603c2415a016c80b6015ac02d500a902)) [(0x2a7930542385619b34834946b5b41786897798b55601215012340, (packedPaletteRows 20 0xae0016200b0105802aa8055202a8815420aa045500a244011043842341122060ec80a58042a0292114902))] [exclude, exclude, exclude, exclude, exclude, color 0x098a4723a35473609179a3b7665a296bb916456b14a21012430, exclude, exclude, exclude, color 0x32498013649518572593aa93686723756956467102124084530, exclude, color 0x73461082a927bb37a4a9ba967564864929836b6103142012370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024139854b89a938048ba34b69619a5763b37a215625152012340, (packedPaletteRows 15 0x56101a811728019103c412620550c0784254141e088903046043b00a1210e902)) [(0x098831764a4745a23937656078293867a60b21985614251021430, (packedPaletteRows 15 0x5e00a6841740289405c40920847030b6802b102d8116b00b5205a501d210e902))] [reject 27, reject 27, exclude, exclude, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude, exclude, color 0x087a89342269534684a377506298305a695a756141216012340, exclude, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, reject 27, color 0x02668715894589654a87906a4762905413a4749312321021560, exclude, color 0x027895168376a0939a77a28b384763a814683a9412491021670, reject 27, reject 27, exclude, reject 27, exclude, color 0x07689547b536507a6935ab4839644ba974b2339121312012750, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude],
    shareMany (0x0739438416ab2650a17949637b87254ba791597b5612523023140, (packedPaletteRows 17 0x18108a0434a02a4417104388124241a1091048481843402d8106c02858042442d2110902)) [(0x0a463185737a29b47b464906a5b78369ab0851975612325023140, (packedPaletteRows 19 0x57002f0105440aa1055022a804330018905c420620890909842141222084f030460442c0212216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48a30160774a2645b186ba8542563895a3957b8012324523160, exclude, color 0x82314307a9654954a7994366798a71a6a516756012523023140, exclude, exclude, exclude, exclude, exclude, color 0x023a481b4b796508a649ab76785ab697157a856312523023140, exclude, color 0x62710817936a8ab543a9b71498b256748493b7b012023423610, exclude, color 0x0734481a6952598173908762749aa67015a3956812523023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x688905914a63b9b6810758434a29ba605346747212325035610, color 0x03948139726501789793486672548769a516756412523023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x042b37946571385904a62b2963a717b8295b78a65614156021430, (packedPaletteRows 15 0x5e800302074404a013cc02e481522038a0544826108704886205b02295010a40)) [(0x9143b630a594702653b6945a91b3238a94b7a8740612021521430, (packedPaletteRows 16 0x7c2055202e841528079203c501a220d10868823c141e091104258184302215010a40)), (0x0437295a351828a304a793196a78679858796b895614251021430, (packedPaletteRows 13 0x18104a80350212804f280384814120a0856c80a6201b022d5016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a67558a183642975873460398a29463944569a012128021530, exclude, exclude, exclude, exclude, color 0x03279264695a46541a7870295945a75970a7865113a32032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03568b25871aa37209587479854b4651a4b2a9789b12013431250, (packedPaletteRows 14 0x34017500aa201d080e804d300694034901a4417102884254142a0914c02)) [(0xa69240393b28185049b1a69321a848b574676a828012053b53610, (packedPaletteRows 14 0x2b100f8026a4025021e8043240b8903c10a6060ec8056204b009d500ea40)), (0x0152798bb4a372384584a748a605a6b601939b5a5613215021340, (packedPaletteRows 19 0x5e2026a00f4409980148826241311068821c409e1817090b8423c141e090d04478215320258048a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x926783ab4150749a895530a8745609258594337121423082160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324ab95115a60a934b4396635b71b328b46b96a85602125021430, (packedPaletteRows 14 0x1f010f40849103c42222091084782404111d900ec40860423009d500ea40)) [(0x0899a743a572371409168a46896428a2685b13965623a71012340, (packedPaletteRows 16 0x8e005e00a2804f12078843c412e20470c048485c1086060ac80b6204b02155016a40)), (0x3186ba6224530a347847857ab382b319b76b74855601215012430, (packedPaletteRows 16 0xaa8054c01a500d2204890544226209510298420411159012c4096044b00a55012a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x261783a9432b98a46ab68838b76302ab9a4b756104921012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21836a86329534879a597a3a743157468a59740041012712530, exclude, color 0x41792869362a49575836489829410786a835756301215012340, exclude, exclude, exclude, exclude, color 0x2478359a9320794a6545716958736845417288a103231012490, color 0x87a428973429358467a3a6992a67049a6597456101215012430, color 0x5b7239b4568495325414716a76429a6086a7bb9103231027540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4286b74382a736a41b960a2b749178bba68a73b15603182012340, (packedPaletteRows 14 0x1340098089a04150086440f12098843c410e181304856402b0215804aa80)) [(0x8720335a1a892163a9746497ab4b379564797a14b901052425130, (packedPaletteRows 15 0x46801b02118088c010ca00e240711068482c210a0a0504268183320198104c02)), (0x4217864382353ba61ab707ab989a8b5b278ab7515603621012340, (packedPaletteRows 15 0x26801310098104c0415021a600f240689034421a204704218184b2025804aa80))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x428793548346619a72810a75467b94659517856021938013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa29b7048973638546549046a97427a68b20156375613125012340, (packedPaletteRows 11 0x57002b004550079804ca02e440f10488425b20258112c02)) [(0x092a283464a71b054859897246b765a7a36357685631512012340, (packedPaletteRows 16 0xc085e022690034404a104d0226804d280a9105c420a205109018243c11119004c02)), (0x72986047983b3854a59804b59742796b270156375613125012340, (packedPaletteRows 14 0xa9015420698054881a240d11068824c212e0895030a6805320298112c02))] [exclude, exclude, exclude, exclude, exclude, color 0x05337286a8977964a8589035727138942064a65141625012430, exclude, exclude, color 0x8324204b749518696759724178656937a573956031512012340, exclude, exclude, color 0x02673159345709a1647b685a89428795591a665142326023140, exclude, exclude, exclude, exclude, exclude, color 0x0936854342bb5749649076ba7634b76915a9756212135013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0137875b2a689a43943a390857b27314970a56275641215012430, (packedPaletteRows 18 0x2f01158028a805d0222600d24099103450222411108888244409a180d05068243411218816c02)) [(0x0175263885752904a97538b96464891946ab34784921013613250, (packedPaletteRows 19 0x5e00aa8417402a91014480a208510278601c2422108f05078243c112e0855030a6805b101d8114c02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0265798b315a7028b958597945166a98a382b79312163063250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x149269a368134b285604529a53b9807559a8b4a023134516820, color 0x02b9457589a147b484ba509397b22067a583b87131325023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04371567a1286a34983639850aa129bb087857a95642125021430, (packedPaletteRows 12 0xac04250812804d28079105c4106204709068421b200d8116c02)) [(0x0a784578391497056b493586a7b28639a4b294765631215012430, (packedPaletteRows 16 0xae0006042f01154801a2035082a8115402892034882e210510278420c120e060ec08))] [exclude, exclude, color 0x08634945b7863174548b60927984b079a537b56123215012340, exclude, exclude, color 0x896425543208746348b076839a2179709597865131256012430, color 0x413836784a984a69a786079b4a7941932a7b356021216012340, exclude, color 0x013a6a2793857049865985a72631496a8542656341215012430, exclude, exclude, color 0x08659a97a8374a596340897b798675602317565121263032140, exclude, exclude, exclude, color 0x0839a174a6827534537950a21789a0847561a56342125021430, color 0x4532a3a8965289746798145817ba9761a892b07102035153240, color 0x093aa2743817565977956031276a4096b562456341215012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x879135a20a764463509a657a197370986541956342125021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a998b23a86159834b5346405788216a7a902565631215012340, (packedPaletteRows 9 0x9408a9104c4826221310878824c408e108d030)) [(0x0a326a98786415493a85a447058994826b7302575631215012340, (packedPaletteRows 14 0x27010f4801a2055021a600f280391034481a220d10468815c21060917044)), (0x017882ba3792a589344567649508b9a4190a72565631215012340, (packedPaletteRows 14 0x2b08178084a101ca012440d1108884444122204d090384254142e0915042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0747b583a494580265aa9482b83a6b675a31756121362023140, exclude, exclude, exclude, exclude, exclude, color 0x0182497287656947a35490586978216890a6756331215012340, exclude, color 0x29780b94532457817bab9471878a2b059aa3956313251012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2648795421073468a957908a4478250a79a6856313251012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09893a24a247745693165b4106b9678259ab736156b3721012340, (packedPaletteRows 10 0x234001840aa400d08268047300894044882a1209030)) [(0x0178328447a2945378a46965a308261b06a8975b5631215012430, (packedPaletteRows 10 0x26881324079101c482e20930c048423414260913044)), (0x7a82348b48931037a6974669058ab2407a52365b5651216012340, (packedPaletteRows 11 0x3e201f020f8024a400d102a805122038901c41121203048))] [exclude, color 0x026957187195483969a13380a768a2a68056446132524025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a72483b34758a9b6b95b90847174252790958a35613518012340, (packedPaletteRows 12 0xbc0855201a84154089a0124c00e500f240691024480a108d030)) [(0x0b9238942473a5b87a6589057b475a91790658235613218012340, (packedPaletteRows 13 0x7500ba4025021a805524079103440aa1815050482454111a0851030))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x074a31458938704ba86675424ba6987a65193a7123021621340, exclude, exclude, color 0x092485742ba1b47845979085bb71a950a572856331218012340, color 0x32787ab41b3094a94a3a095b8482b0988975356152125021340, color 0x2840b37a36813057a68a273351696478b872606541012512430, exclude, color 0x94105b7635831274334a796b734656477691bab021052625130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067b46733693a804a29829a5738a31b1576b78925814012421630, (packedPaletteRows 12 0xd00160426880d4206a013c8812220910848814c30260913044)) [(0x0ab946733675680423a86295a7578191573835a29814012421360, (packedPaletteRows 12 0xd0015082a8117300b9403c902e4409110488424409e084d030)), (0x03b876b9a225a409847557ab6913748417b946276912816081250, (packedPaletteRows 10 0x2f40018103a8015100e8407402a9405c88161209084))] [exclude, exclude, exclude, exclude, color 0x7b2694373527854643aab7959a161063a35694b015214021370, exclude, exclude, exclude, exclude, color 0x65803654674ba832a4b384507174a276b2375a9015213721640, exclude, exclude, color 0x756863087054a73644a8165247a8a24131849b0123025152360, color 0x76248574697833a949365281a936a1748549a50012015321460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4239601784a078435368839657b5632975b789560612021521430, (packedPaletteRows 16 0xac205e02130055440ba0454902a281710868825430061213084a8285412260895042)) [(0x0947a2236818b39a8364398507b21366094748655651215012430, (packedPaletteRows 12 0xbc044d0826810f402a98024a02a2415110a88454411e204f042))] [color 0x09877325844139a67a446a0a845760783918556123521012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a79b82363185797a25074678156b65069b3a56443912012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x782634625b043a6570685abb18565178385b749103214721360, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0587a84a32934139806796678aa219545a7976246531216012430,
    color 0x029a741389854583a731978a930573a6260194655612425024130,
    color 0x317844032285954a97a9386a548792871a379a635601215012340,
    color 0x83473409227a9964a897a30a64782585730a68536511216012340,
    color 0xa7504328729a33150854a68963163496547872a69041012612730,
    color 0x356912078547078a49a965649238481a265793168a12053231740,
    color 0x06283284a79414390a475659789a5367568a98755631a12012430,
    color 0x026538457a4998409a8647a825a8936796a327156511362023140,
    color 0x09127384784346357a5a9639a1078a692a0982596514261021430,
    color 0x0289476a1973534706458986549aa19828a7a3186532126021340,
    color 0x051474737936324598a89628a40769a80179a2866513612021340,
    color 0x0a3949522748186a034736a6587218984a7658a45631215012430,
    color 0x528a0435436996570a4637681581a727a186a7840912023123450,
    color 0x0a394857278a9135398a8a39071279a7048654275641215012430,
    color 0x0874362892a37a394545590768486912a80a15786513125012340,
    color 0x06488752a53991a839a69a0475127467360238955641215012340,
    color 0x0a37586a4521980398573a96547524a6174461378912023426150,
    color 0x078375893a14a805367965a73892136a6492a4875641215012430,
    color 0x8379016a65832096379a84a481533729a57486544a12021521630,
    color 0x17a820a7429393548781950938a7a6169a0758465634215012430,
    color 0x093453686a5787251964910865268a4a7407849a4512321023760,
    color 0x068719453a863401673a923584a8379564745a867421012925630,
    color 0xa834056a35623914846920768a56a4743709728a7911512025360,
    color 0x438a90389610a354647aa275687513898a7578690621012512430,
    color 0x943568548731a02739469779058a2371509648a65612128021430,
    color 0x572509863627a431297485837a096459a4868a374a12143016250,
    color 0x85486723923734a10616548497294577a85a17985603126012340,
    color 0x179a2947628358a47643450768a4981369783a595601215012340,
    color 0x764550314803872935646895a7a72859a74849762912123061450,
    color 0x9128833964425678647574a50817a49867aa57135603295021340,
    color 0x7a02942985104837456a8476a9981566835a7369563121a012340,
    color 0x3a29a482670738644715740a969547aa891689355613526012340],
    reject 23,
    branch [
    reject 3,
    reject 3,
    shareMany (0x28a17745936b0b3a76b3a939ba65b5289a2574565601126012430, (packedPaletteRows 16 0x8e003d402290114408a104500a6500322038883c421e205308408285302115008a20)) [(0x025977466a83a3409149a383a75639786b4874655621125012430, (packedPaletteRows 18 0x30205480aa20150226600322078a03c409a1095048a822440c2e048ac8056105b022d5010a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x38904275749560a518b9a4372b8a9472845ba40112013283590, exclude, exclude, exclude, color 0x2758429471604365387a972b43b649987b69b56101352032140, exclude, exclude, color 0x8247038397a56b1a8b490a573736baa4866b556421125012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015677b9246aa7435439b58607b1b3958a3069a63921231012570, (packedPaletteRows 13 0x942029403490122411110884844142a09090304812232029500ea20)) [(0x095276435418485a373698387604839160975a79b912214021530, (packedPaletteRows 9 0x15402698014881a280d102a64053081d5014a20))] [exclude, reject 27, exclude, reject 27, reject 0, reject 0, color 0x085a63489314b157246575708414398953b7679612237028610, exclude, exclude, reject 4, reject 4, color 0x5a6042377455807b86183b264914614b7237a40182013263780, reject 27, reject 27, reject 27, reject 27, exclude, exclude, exclude, reject 27, reject 27, exclude, reject 27, exclude, color 0x0817693345648949785724806847a5076396756213152021340, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude],
    shareMany (0x783a42b992676934a184b338b7b92870b74894565601126012430, (packedPaletteRows 14 0x1f8015a008a0154c006440510438483414020886c80a6101b0215500aa20)) [(0x328a479667b8047b915ab48a57b27a89b24684655601125012430, (packedPaletteRows 16 0x3e001e800f10078203c044e010a901524019103c411e204d09008224c09158412a20)), (0x32aa778965430984719563893ab236a98a2674655601125012430, (packedPaletteRows 15 0x5e020aa017408a9400c881e210f10268485c1202089103046405b082d5008a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x834254106840755ba860a846ab9470856195aa1132213623540, exclude, exclude, exclude, color 0x08724694217638458967694394879308b7a5756151235032140, color 0x317803654ab9a3a829bb9846249b29a8639b806415021521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91385a7b4b9108467247740698b76353098b66a55612532023140, (packedPaletteRows 15 0x46802701034402a105d02068051300a8a054442a21151043842140c0d900aa80)) [(0x8a365784341894165b272b06784795b09378616b5612532023140, (packedPaletteRows 19 0x57002301018047a8055202a8815420aa045500a6481722098a03c40a6181305008225c090d8114a80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x9842536468375684a7903517679a467a087a95a112283023410, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb13534a894890b2740ab4687465aa083168a656612532023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x843b20943a870297616554698765a3479825497aa721031513260, (packedPaletteRows 14 0x1b01094801a102500ae60172800920144096120708418185b402d9016c08)) [(0x3b6598562a344270567410268a7ba3909a865a8b8721431013520, (packedPaletteRows 14 0xf0093500ba405d102e841330098904c441e211310248240c0c15a00cc08)), (0x0857943828743a95b14a47058969b24a2b908b975631125012340, (packedPaletteRows 11 0x56010a900d4088a013c901a21070c0a84234120e0896c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4a29309725845a671b5789ab84a9892a3773b56031125012340, reject 4, reject 4, exclude, exclude, color 0x816559623a40572694a6a0941a4389058678447321231013590, exclude, exclude, exclude, color 0x63754b69314a76298409b57a5479193746861780128320236b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x328a074389958b615379796508b278360274a4655641125012430, (packedPaletteRows 15 0x1e042f0105480ba0454c026480322088423c14260913044681253402d8414c08)) [(0x372b2a48966ba071b873809b36a73b8087a494565641126012430, (packedPaletteRows 10 0x2690154087a010c880a21051049860442429a004c08)), (0x683574a69105726259411094874a739380746a68b721231053690, (packedPaletteRows 8 0x8a40450812810f10238422340258416c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, color 0x72399483965378158b38597b276a80274946556041125012430, color 0x0476ab7318294a29b930764ab697296b0773856141a23023140, color 0x317593664b758564a40876126973745b93a529b021231012560, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b51846627082674309276b7369ba07348985873121320b1460, exclude, color 0x055364763758196477649083a429970a452a9a4821231012560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287b3493b7695041564b7056b3ab2730425794565691126012430, (packedPaletteRows 16 0x8e0016202b01075008a4045102284114088a010c882a2113090a8243c0c0d900ec20)) [(0x789b2392ba645031563830b5a9a329808a49b4565641126012430, (packedPaletteRows 17 0xfc007c403e081f020f8087c0245202a811140299405c90064405104686034142d9014c20))] [exclude, exclude, exclude, reject 0, reject 0, color 0x21a9386927b6a873486809b71a8729b74949b56041621012430, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a79a8465387635a18a9384b907b792307863765621125012340, (packedPaletteRows 12 0x9c804d401290094404a1034a0064405104988134240a1097048)) [(0x09a93b766843734591a58483950bba62407864685621125012430, (packedPaletteRows 12 0x9a104d00aa500f24019101c480e2105104684814211e0a0f048)), (0x089142bab9a335b68a84532b05a96917a840b1655634182012430, (packedPaletteRows 9 0xf80449804c901e208509078421c141e088f024))] [reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, color 0x57602684a65570b8a914152878b4973b62ab909132031273650, exclude, exclude, exclude, color 0x0836534649727598531988304473970542756a9121621026580, exclude, color 0x0576510b4684b713827683a253a5a7453b2b649821041326780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8324b960439a047825641527686b8a996385bab57021031513420, (packedPaletteRows 9 0x11a003a045500ae6017140b8882421060613024)) [(0x4a199068b7345804187525187a739a638b5a46470612032523410, (packedPaletteRows 14 0x2f10154807a045500ae501314098904c440e2093102b8605c24160905030)), (0x92ab0431b579840b1679578a621386736789b4657012032523410, (packedPaletteRows 11 0x5680270213808ba4054c022480d220b8481c21160a0b030))] [reject 0, reject 0, color 0x4732209665478a53847194876a75848a959a356031251012340, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, color 0x053a83491a572804a6b42a7587968653a727665143192021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a84275b9834851298304a735ba997320873b56241591013240, exclude, color 0x480b6b36207a89a9715276859ba27a985b69597321031513420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0297456a681758aa3b47380742743b98694b1b415912562026130, (packedPaletteRows 11 0x560803009542099400c9026440711038481c142a0611024)) [(0x04b82573865620713a46a6453b64b8a37ba4293a7921871018260, (packedPaletteRows 13 0x17a000c0806011688034204a015ca016480510238422c12160883030)), (0x0876253954a428713b8a98b304b4a7947096237469215a1015280, (packedPaletteRows 10 0x2f01034208a042ca01e4405102a8605c122a0883030))] [reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b409b28698430b341851573965982662a45ba940631021512430, (packedPaletteRows 13 0xfa007c403e081f010f8042a405d022a805114098903441220a11044)) [(0x02a37b89b43560a158969a368bb83296b924a4655641125012430, (packedPaletteRows 14 0x30201804798044a006440f14078903c441e210f10478811c30221097048))] [reject 0, reject 0, exclude, exclude, exclude, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x480a92938905731a4153678b2a5858274994806371021512430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x63518704323869724947a857a98389263a972465a201125015430,
    color 0x5348096747a8556042167848a6797a363598aa910912032123540,
    color 0x34295205467983675847138a2919a687a8495a895601172012430,
    reject 4,
    reject 4,
    color 0x3a14025388455608467a964382678145a92717960912013273580,
    color 0x8130906a9475a4856628744578915793236827957a21031213640,
    color 0x72563947348aa34051a98608a7639273802744655681125012430,
    color 0x03a59483a817728949264747056864a81630a27a6513912021340,
    color 0x82514948738a639743a9767958a27389026a44655601125012430,
    color 0x03249a8356182a67485a940357a74698397027956511625023140,
    color 0x62438537736995a1a849971583a978282a1454565001026126430,
    color 0x28353048976a694754a9a95306782a30a24854565611126012430,
    color 0x07593842923a698a49864a7501678a48106a32155613265012340,
    color 0x39a472399807a8418475a50739872a620459a4565661621012430,
    color 0x0248a797547359a156a4695307a39268206494a65631127012430,
    color 0x051a247863293976497a458207a3a9635789506a5641162012430,
    color 0x38a772a98a45694031468590865a9380542794565621126012430,
    color 0x27a89327853474306a946089a73986504a2984655611521012430,
    color 0x8a130785246749a45986a04967924a77928036535631126012340,
    color 0x0748618a373690475269245678864759a3584594a912012521370,
    color 0x37980a74636853a159748a9503a23870972484565621126012430,
    color 0x25177246486389a073419869a547a179639169a55603825012340,
    color 0x85a890352314763456479257680a4a90619833984912217071350,
    color 0x1398279a64234a5698a5434581a9457720a393785601621012340,
    color 0x9483407a37597145827628910aa5819098a656a35612352023410,
    color 0x752840214a936a583a76079684a465756790239869121530312a0,
    color 0x379895756464703198348039a6a32750482974565621126012430,
    color 0x6290572573738491386a38260987936096457a485641152012430,
    color 0x45973828a764a053476570a491a96480a29788965613521012340],
    branch [
    reject 3,
    reject 3,
    reject 27,
    shareMany (0x218693b443620739a719b6ab6387a2bb79a9b4a55604271012430, (packedPaletteRows 12 0x2c011d40068803402388444120d900ac205604430095500aa20)) [(0x2699703a3b148a64575429b976a3579456b147625610251021430, (packedPaletteRows 18 0xb01114406a041ca022481114038601c24220a1104888213c09219010c20860443009d5010a20))] [exclude, reject 27, exclude, reject 27, exclude, reject 27, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, reject 27, reject 27, reject 27, exclude, color 0xa436784326857a644538ab7281a9057667923b5101253012640, exclude, reject 27, reject 27, exclude, reject 27, color 0xa9472a6625b56a3435403769678bb9a77b35934110423072560, exclude, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude],
    shareSome 0x4396b07473a11b294259b7a654954ba839ba21575610237023140 (packedPaletteRows 14 0x2b0047408698034901a440111088825c2422109102486404302218050a80) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 24, color 0x4127b0b98a4358a96a484b93985b9618a398156210362023140, exclude, exclude, color 0x4326ba977544582b8085b278374673a59516756110632023140, reject 4, exclude, reject 28, exclude, color 0x438199895177542b6736819a624857648763960012023423510, exclude, exclude, color 0x4627074a5185a42b8a86b757345b981a8513656310326023140, exclude, color 0x4768069798b1b274294a34698924568b16b8556310273023140, exclude, color 0x76253966b879581a4098175837a2ab365ab76b8120231053690, color 0x4237a7b6a814972480984277b94a869a98a3b56110362023140, color 0x790248b35938a42b984065751a973178a843bba150214721350, color 0x077a984361840b2ab3b87a4682b79a17a3b7656412623023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398a294b82341a365465058647b42a967b87ab385610125012340, (packedPaletteRows 13 0x178087c014d2026840f402894004440a208304818213b201d8116c02)) [(0x26393724894b178534b6058647b48a9ab287859b5610125012340, (packedPaletteRows 15 0x16021a880d4086a011cc00e240111038821c40aa108304818215409259006c02)), (0x237973468923ab8574ab058647b482169b8185a35610125012340, (packedPaletteRows 15 0x5e020e840f300992004441e210f104788154302a0a1504868124b201d810ec02))] [exclude, exclude, exclude, color 0x79367294aa36574a30586478a641b936137a956210125012340, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, color 0x32554367614978a856073b91869481974978597012423023560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b5363264287a9a490981b3b692164ab98ab384110723076a10, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a490154b83ba75423786a97451b7628316256a85630215021340, (packedPaletteRows 15 0x3e00aa90154201a044c9026440111068485c211a0a0704216804b08118112c02)) [(0x5837147a35b16546298b083675a7692987a29b6a4610243023150, (packedPaletteRows 18 0x1701114808a20450222805724079100c4802220310418815c30261097050b824340911a006c02)), (0x97b545a63561274824b1048657a639b1376276b9ba10234023150, (packedPaletteRows 12 0x9e0046082702114207a042c88022209102a82444090d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14790634987359b82567ba4629a51846b7328b565630812021340, (packedPaletteRows 16 0x1c405e041284154082a013c9002221510878283c121e0857030964013081d810ec02)) [(0x2187b46a98435a7342a9071468a97689835815725630a91021340, (packedPaletteRows 19 0x16040b01175001a4034a012480f220b8a05c48022217108b8825c409a1089048b6405b082d810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, color 0x23450536a92848769a94875768358a519716a65110239023140, reject 4, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0272b396a8a7179b3619b04ab76980269a87b56443a21012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2738054764299816a81543b7954a49a87a2361b55630125012340, (packedPaletteRows 14 0x2f02058086a404d101e840d280392004442a208d090b8284c10a20611024)) [(0x123892b7a37474a564731804658ab964183266a35650125012340, (packedPaletteRows 15 0x56202f0113500aa4015022660131409890044426209310288423c141e090f042))] [reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, color 0x236703b1854a9645928a4598b7984289b19ab56110235023140, reject 4, exclude, reject 28, exclude, exclude, exclude, color 0x8a7427b294393a57369048567619a473ba36156150125012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83b4276a7ab39475845963039568ab314676978b5610215012430, (packedPaletteRows 12 0x8d0016400a6013240b91004440a210510298603c24260903024)) [(0x9a246a9b8b433795a45683038569b781467785245610215012430, (packedPaletteRows 15 0x168027100f8028a401d102a8415402698014a002220d108688144210e0903024)), (0xa74b286a82a7b4859359640495689b713676987a5610215012340, (packedPaletteRows 15 0x1e082b02174403a1014c0125007220088814420a20570c088425c142e0843024))] [reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24b4075338296b19517a8564a9a96479276719b35630125012340, (packedPaletteRows 14 0x2f40058084a2055021e805728069205c8802220d0c0384244141a0851030)) [(0x2a488523b4569716317409b8466a4987a953197a5630152012340, (packedPaletteRows 14 0xb10058102c0145402a900d408b9404c9022240111088824440ae180f084))] [reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2768538435197649b52709a6b8a769841768a3b2b610213023450, (packedPaletteRows 11 0x2e400b01154087a014c8816280111058841c24060909024)) [(0x28675934351a864b542703b67a9b685417674ba2a610213023450, (packedPaletteRows 9 0x58085a80450826810f402b9100444060917024))] [reject 0, reject 0, reject 0, reject 24, color 0x5a639648353174842a183672985a1076479a87a012524025130, reject 4, reject 4, color 0xb0a69a7b4a38319742705987816b416583b2469120312832470, reject 4, color 0x52903b43583714a47b949860367459781897b76012523825140, reject 28, exclude, color 0x076876941385a7953842906a395490872518656121372032140, exclude, exclude, color 0x644903137b6523a5489a436b5284a569189ba5a012023628140, color 0x30765797a51459b34840567ba5232861461abab120324632150, color 0x9a3a537596342865914657a6524847638631a70012021421350, exclude, exclude, exclude, color 0x950465b34a861ab328ba536b8a352075a469b65021416814230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a736437b54893ab84190489752597b9b27897a15620128012340, (packedPaletteRows 17 0x178201c041d202a841540869805c881a280d120088834421a208d10248601c21120917030)) [(0x194705348b6a2878543bb89547a27497a962b57356302a8021340, (packedPaletteRows 16 0x1d000e200702038081c0135102684134026920345002220d0c0384234141a090d042))] [reject 0, reject 0, reject 0, reject 24, exclude, reject 4, reject 4, exclude, reject 4, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    color 0x31694203848527569a7439a736829535478798a46501216012430,
    reject 4,
    reject 4,
    color 0x431570351a8942629a48a69485789459a51826796510236023140,
    reject 4,
    color 0x23a7986594134587a8726410a695564925aa18366503721021340,
    reject 28,
    color 0x278673944928341659453753861a387a278816595600125012430,
    color 0x0387439847a12495696a5679089a748a037821676511235023140,
    color 0x1973a03778146032486562859a594178a67a32680645012521340,
    share 0x1278036962a749a73a45a42987895467a89953815630162012340 (packedPaletteRows 11 0x5f002f2017880bc080e022f0057500ba405d10228105402),
    color 0x062827393a4796519538745806a18478027957a15643126012340,
    color 0x509871343521964428698406576748a3a719a658a610235723140,
    color 0x218a4649327489a6597a01786497a81a573837255630296012340,
    color 0x182602497398453a654a73a784198a76995a89786530251012340,
    color 0x1423087a72694183a65a74a9637875989419a8265630216012430,
    share 0x6a522597a1739483b3648b04a5798613157483a5b410214082360 (packedPaletteRows 3 0x36201b020f808),
    color 0x2845047973423568a673a7689491a2438a1695a75610216012340,
    color 0x2905375a367698464a898605379186a4175a83425a10213721460,
    color 0x2976a8581a0254947a361074a8948568072a16986533521021340,
    color 0x4386026a2589971346a9377493853928aa5685465810124012630,
    color 0x43780751958389634542a62a96786456873367a2a910152021340,
    color 0x378328567482647a919a439358921734067a56485601215012430,
    share 0x9b74a921375663871453b50946286595827437658610123042790 (packedPaletteRows 0 0x0),
    color 0x5782064a3536954258439386a76a1974176a49727910213021450,
    color 0x81394178344276564a8715a6092a9589812a76395603726021340,
    color 0x1309a86a5984a374187597645a78941a789357265620215012340,
    color 0x7103894538a635917964946785687218723395a75620125012340],
    reject 23,
    reject 23,
    reject 3,
    reject 3,
    branch [
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    shareSome 0x49705146768357083aa97421b31962a598756ba96021034234510 (packedPaletteRows 13 0x178084c014508066017108a84814212a0a170483822440c1d810ec02) [exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 3, reject 3, exclude, reject 3, color 0x84325b995b8a7a8142a9b3a28159a8b3ab94560012034134520, color 0x4735647b26a620b16b98a29a838794b65891790321041834720, color 0x453567a187a0a28875a1679486264583b812590312041634270, reject 3, exclude, color 0x749559387a1a8045209a5483a875a8217938960212374143250, reject 23, exclude, color 0x3894768671602ba05ab368654bab28574a3b850112473234160, reject 3, reject 3, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a413076938659441883960725617095786b89a25621253023410, (packedPaletteRows 13 0x15c007c0155202a8815420aa045d008e204d04248125b402d8108c02)) [(0x0671a43898a45908b77516a9b396238946a294585621235023410, (packedPaletteRows 17 0x159000c085e020300955006a103500924815108a8813c240e108f050b824440c1d810ec02))] [exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, color 0x72a9378a860b79480b326b462a480765369a869121143043720, color 0x638559b45a24a4117a8659ab377349582417889021031723460, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x0438297626a95b5871187509a2183390b86975645641235032410, (packedPaletteRows 18 0x2f04158084a40250822500d240b9105c482a2105102784234141a091703038121b082d810ec02)) [(0x04372ab7989b535ba1a90437975b41875096219a5641253032140, (packedPaletteRows 15 0x56042288094206a013c90222805108688154242e109105088243410ad8406c02))] [exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, color 0x027ba839a5a57314875092349b19027897ba856841325032140, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x09a735498564a872315856092774b65681709ba91921312026850, (packedPaletteRows 13 0x15a008a403d020e6015280492054880e280710838812414120889042)) [(0x391760a84767b458a134247806a96b3089a67b1a5621352032140, (packedPaletteRows 8 0x4a404d10228405110688114241e090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, color 0x0768593459247bab494a702b3649a70b5937656121352023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04745268973083916792b846849ba5896737556121362032140, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x09643789b73457b81679540b23648180927a5b195621325023140, (packedPaletteRows 11 0x5600928813408aa0134a01a481122038815c212a0851030)) [(0x3948b4a17360478857670a942965a109826a58365621523023140, (packedPaletteRows 17 0x179003c085600aea00f4809a015cc0125017140b89034442e2117104b8813c21220603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x09b3296248a75457a1790a4ba7583187509321ab5641352032140, (packedPaletteRows 14 0x2f40158086a404510268113402b98034a022480511068483421220a11042)) [(0x07b229a968345356a1187509931ab690ba4475b95641235032410, (packedPaletteRows 16 0xbd003d201e880f4207a0444902e4411140288434410a205509088243411220847024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, reject 4, reject 4, reject 4, color 0x02a389a667455877802a4475a38975063216856141352032140, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    reject 4,
    reject 4,
    reject 4,
    color 0x0749726a4258349a5838570459846a60873231756511962032140,
    color 0x432853749874667195106398789122a9684a96855601523023410,
    color 0x0243789a3a8a5645161a59086271849062a876395691325023410,
    color 0x02a5198737a568749a62490594638780691a31525641382023140,
    color 0x067948274a3807396a32569156a921465789a8168521043134720,
    color 0x0938286a276a4a47654705988a46335a801291785611237032140,
    color 0x2798a0418636547149a54935077a26903972658a5631a25023140,
    reject 23,
    color 0x2845307993aa674485871502635a80964577a4825611a32023410,
    color 0x287307a1638961564984370aa97453085a29a1585641926023140,
    color 0x36804856593406497aa5167379a281274585749a0a21023132460,
    color 0x072821659a9483417a8397069a85775086919a735641253032140,
    color 0x451650926753a479317a074a65a46897819043688921293032150,
    color 0x8394472a6a73450a51892854977a5681573127865601632032140,
    reject 23,
    reject 23,
    color 0x2445306a7368794a28697804a7195082916938565612513013240,
    color 0x18894779243563561997240824758621897a32875601563032140,
    color 0x6370413562a85827a908a46597864193806a51875641235023140,
    color 0x73305a8a5968712769096758a5812284605679845641329023410],
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    shareMany (0x837142a2547b536963027845a4b6769538773ab156b0162012340, (packedPaletteRows 12 0x8e004602230053420498024482e1817050a8245c11260614c02)) [(0x1724683946a8a13b3427a549a84960358963a92b5650162012340, (packedPaletteRows 20 0x9c400e0207004f5007a403d101e840f4087a014ca022481712028484414220857030b81213202d8112c02))] [exclude, reject 23, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 3,
    shareSome 0x3849a47147a5683672397518a492a6428359ab570610021521340 (packedPaletteRows 10 0x22a0114208a0434882a204b04828225c109a060d024) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87a48724596ba948607284561a9735a68795a56120162012340, reject 3, reject 3, exclude, exclude, color 0x439637134685a7849751a465874682579398706210021521340, reject 3, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x2808a576b2474633541437964592ab3698759b819710021312840, (packedPaletteRows 14 0x1b1005804aa8035201e8815300a89054442a209510278245c11160857024)) [(0x7508296ab74847335413a8969a28b42396769871b6100213127a0, (packedPaletteRows 9 0x98045a802d2016880b4085a0154a02a1811044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x87735869b542674936285529b1157496a439506210013413720, color 0x566285b928753744873967396882a7359753b0b110024312560, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2795436a654567838a07824581a733459a66a4219810132012670,
    color 0x21783a67642538193509487654679a395679a3286540251012340,
    reject 3,
    reject 3,
    color 0x2a6347a98417683862933587a1a735159162a4650110024524630,
    reject 23,
    color 0x8206a9879a338763544568172a7545432969167a6710021412380,
    color 0x13a4048786304527633675989716a89a1644a8976025012521430,
    reject 3,
    reject 3,
    color 0x4938829a35773595486397186a627a12576a96540610024142530,
    color 0x437931854938267278496248959567456a3a87630610012521340,
    reject 23,
    reject 23,
    color 0xa72852732596834453859a167a94543a1979631a0410046162350,
    reject 3,
    color 0x1a26565823497719a8a794869874a097a15825a65640216012340,
    color 0x18365758429a367394a3967589a150a7942917a65640126021430],
    branch [
    shareMany (0x29a65b937421034858a4b408694982a083a957ab5613251012340, (packedPaletteRows 12 0xbc08354026900d300689034421a208d102b8480c141e0857030)) [(0x26b85a73742103495a949408a7495680839757265613251012340, (packedPaletteRows 11 0x160222a00d4806a1044c02e501724088904440860a15024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1a42388b653a5b049a670a36885705ba8467156243126012430, exclude, color 0x082a6335b771061596974ba9174a72593bab556434126012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x98320a84a577956a970769a5b829162b804157485641125012430, (packedPaletteRows 11 0x5e022700938028a105d020e600728039203c121e088d024)) [(0x74b20a4895668543b998ba0615637046b9aab9815631152012430, (packedPaletteRows 15 0x16401f100f8107c023e008aa0114804a102500ae4805110288144211a0847030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x7890a5b37b570944972935aba3b181486355ba426018012321470, (packedPaletteRows 8 0x2c083e0212841140299405c302e0885030)) [(0xab8507b370765346a84865ab1b8a22416877624b9312013421750, (packedPaletteRows 10 0x172015804ac012d4022500124058902c420e1209030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x629b4778a5635731275b687519958642ab3523001408b621470, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x5162a9a82743016374075486a89b58391a5b24894901234532170, (packedPaletteRows 14 0x17100b802aa040d009a601328079203c500a210f0c098483c122e0851024)) [(0x69b7812458750ab37454b81623156086735a98244501234632710, (packedPaletteRows 10 0x1b100d8029a404d100e8413408aa013cc01e2051048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x19302a6485258797136793052a7818047a9a96545634215012430,
    color 0x29305699a7481a53744728061a586803795a12735668152012340,
    color 0x67a98a235806314354243857439579571a6172a95801062462130,
    color 0xa99256734728134097a9084571425a66038a57855613261012340,
    reject 23,
    color 0x3a90956753a248516460a875584794781068173aa612243023150,
    color 0x1780a25369786955a42964089418a703819a28736543512012340,
    color 0x95450a937623014a74376589264877a36988497a0811025625a10,
    color 0x4997862a35a3497374786405a6421203986135a68501127612340,
    color 0x4a7037536942416a8651598a049834780653a895a712231029640,
    color 0x91832a924374756081456845a97a8618a37a56795603215012340,
    reject 23,
    reject 23,
    color 0xa796a32254a167945889475a1269a310687789535603215012340,
    color 0x4a625816750287a354049267837a9780536a79649612134031520,
    color 0x4925862378714351a9a164989a8463578067862a5603251012340,
    color 0x609732785146a894a58a2406a8947706a53925a35631172012340],
    branch [
    shareSome 0x09b32ba6827457374a952704988974aa589031985631152012340 (packedPaletteRows 11 0x56011a90094408a041cc01a5017220686034241a108f024) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0b32549867498346a87046969475756b0329756131258012340, exclude, exclude, color 0x0b463249ab9585943780a46496b7675b3a17656231152012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    shareMany (0x02b72b639579a8b485a80236156376a94078b7a65631152012430, (packedPaletteRows 13 0xf9009a2015008e500922048903c442a120d08498284c12260855030)) [(0x9a830b76324459b735076538ba9272ba706157465641125012430, (packedPaletteRows 12 0x9c404e040b00938023a8035202a8815402898034a00e2109044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, exclude, exclude, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x954058337276486354627589174a5a8169774293ba10012621350, (packedPaletteRows 5 0x1380889101c212a0895024)) [(0x54904a83778548b653287634a7b161265ba635bab610014321580, (packedPaletteRows 11 0x56021e880940299804ca026440708428283c111e0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, exclude, exclude, reject 23, color 0x5073a937a9047344165ba2b6578426356a3b190126021412370, exclude, color 0x08763b2908627491a87b3a9b377ba94894a1656413621021430, exclude, exclude, reject 23, reject 23, exclude, exclude],
    shareMany (0x0713a4157968a27b45827603a8365b5087a692145643152021430, (packedPaletteRows 13 0x15808bc024d101e810f40298a05c4126180908498284c12260891030)) [(0x09a3564b34369724988307a6295b7174805b56925618216021430, (packedPaletteRows 9 0x178027a1054c02a500f22038901c42061089042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 4, exclude, exclude, reject 23, exclude, exclude, color 0x940147276378234a2b64151498b7a5196ba798a150052625740, exclude, exclude, reject 23, reject 23, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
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
    color 0x0742338a619648967a2709a49a178a19703652875643812012340,
    color 0x23a014887694a759524359a1363a86968942a4567610021521430,
    reject 23,
    color 0x586029446787a59473316a45a748629a586936718a10021512940,
    color 0x028a53723690538a499428a617546698a357a9685641152012340,
    color 0x243018a379354a6254486527695788a967357a367510012621340,
    color 0x2184767540a68452397081469a752130a57a86175639926021340,
    color 0x480376565987201a9361948357827a92697855465013024124630,
    color 0x927846a45391406a9517285794617283276378955603165012340,
    reject 23,
    reject 23,
    color 0x76302948325651447349a18554a879857362a379a710062162340,
    color 0x658069347721339a474786a5527a82345919a354a410026126370,
    color 0x349522a987a4517649457608a9861618793827365603215012340,
    color 0xa3074483914967168a0a52838796a698a04948275623162012430],
    reject 3,
    reject 3,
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
    color 0x1894371a49527830658a469083a26a50a58977946532162021430,
    color 0x069756823a4469a07473a72936517983846158a59a12012312470,
    color 0x0752a383894367a176a569450894561810693a955642a12012340,
    reject 3,
    reject 3,
    color 0x98532a97462184a03497366a4975a71597a582865603216012340,
    color 0xa9675802398803147347a66824596394795a15a60912072412a80,
    color 0xa9871533a81476509293a645271598a6397858a35602162021340,
    color 0x676053953a24093277a8387416a456827a86494a8912051415230,
    color 0x385495772836935149a82804a59146763a987a215607162012340,
    reject 3,
    reject 3,
    color 0x275486a7440563934876970815a91280893a18a75613625012340],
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
    reject 0,
    reject 0,
    color 0x720638a8695a37437415079694a25489a65a23515901241612370,
    color 0x96aa56038805397354743526473165189a728a740612012421830,
    color 0x540722a3664a89737416840582953793856a87619301231512740,
    color 0x684057a57392087643644618577948aa83695a939a12021521340,
    share 0xa255269b89464380a4639a86b5168a54517834b93b01213012460 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    color 0x7588690973283a64732348153a654a2749614a276501061412730,
    color 0x06a53917949506a354860527976a8a0847628a737412142821350,
    color 0x764652358584037374a274964a981179a659582a8901012312540,
    color 0x825987a294836013741974569461aa36875675a95601032432810],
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
    reject 4,
    color 0x03726952815a484a972807656a759718306a95375643912012340,
    color 0x56326a0387178964a273957a388491aa784266450210125451630,
    color 0x7a785a2346914056a514426a97294789273912365603156012340,
    reject 23,
    reject 23,
    color 0x3852476a96279545739307a647196068514528a36a10213412570,
    color 0x58a653774a98372459061548938a2480673271463410231621750,
    color 0x970466783380415398485297a4697837956597360621012512340,
    color 0xa287495234a0834865029a617a469803617691a55613582012340],
    reject 3,
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x480aa756549363280a8935196381a32789259176645701024124530 (packedPaletteRows 0 0x0),
    branch [
    ],
    reject 23,
    reject 23,
    share 0x3598072a29735a804647376849564a97421836a3961801025152370 (packedPaletteRows 0 0x0),
    share 0x85793a644235a386189a764087591425275a93a3791560126012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x24796343879038563594aa205476874a0a897687512561162021340 (packedPaletteRows 0 0x0),
    share 0x8a78a3364941970593846502837a765804976a1954a652162012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1044 : Classical.choose (branch_form_goal 0 4 [524, 530, 1044]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 1044] tree1044 (by decide +kernel)

private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1044])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 1044])).mp certify1044 ht

end RangeProof3

namespace RangeProof4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    shareMany (0x37563795641462485b694871872b904593b72285a812031013560, (packedPaletteRows 13 0x13880bc081e021e9017410994034481a2105102b84844122e0601014)) [(0x9851463794ab714280457a917ba562573b498693b6130210253a0, (packedPaletteRows 9 0x138082c021d20228811408594054900a0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x602b29773181688a4736b23ba9a98b14704659b314026a42130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13864778b641b228a0ba8471936bab3a856a75265624031013240, (packedPaletteRows 10 0x2701038023a404d021a2413108784224122e0481014)) [(0x42a6577289145a36909a258b981b6b869518b9a35631062012340, (packedPaletteRows 12 0x4c40260413010f4802a011c481e180f09078425c11060841014)), (0x245367173478696a80a7482b89b14b9a346962abab13012021370, (packedPaletteRows 10 0x23010940259802ca016481710438815c211e0901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 23,
    reject 23,
    shareMany (0x96519437283584b0437692b7564a3b84675482577516012021890, (packedPaletteRows 11 0x4e022b00954046a010c42062095084b82454112a0481014)) [(0x687245b436b5437140a275a75b40573a2695321a9812061a61340, (packedPaletteRows 14 0x1b01115008a2045082282114088a0245009e500724028841c302e1217084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5642492764370493785b85648b7295617a85ba911206a081240, exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, exclude, reject 23, reject 23],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1237548947726a9a8935674586107126a54946a55632019014230,
    color 0xa8541647395a92827a398668357094761a5516927613042024130,
    color 0x1458371a6752927a4395867a95308a19457826a95623016041230,
    color 0x344956619772a3a73083149627a865267849a6458915021021530,
    color 0x1280a424754196a487895a069a628068a52658935633717012340,
    reject 23,
    reject 23,
    color 0x657374843aa451523086944196809a152675a2969812013623540,
    color 0x76542635847a8490a379869278629a06451645a9a811323012470,
    color 0x8253786729456a50a39462915a3a74138957984a4513012021860,
    color 0x7457196427689548296a576581901a95384a62844833012021370,
    color 0x42536768a42163792a685791975840a392784748891302101a360,
    color 0x137394657a846248207a8456945676a3159a82595621038013240,
    reject 23,
    reject 23,
    color 0x0a85248a7592346291a3676798343796a5096314a512051671420,
    color 0x74956839356217a048379585a71a9125786974685623014014230],
    reject 3,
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
    color 0x35689791644a579452574a68a7368048a31796197812032023150,
    color 0x2951696a748559463043a1977354a862794a5456a731021021630,
    reject 3,
    reject 3,
    color 0x574129283a3a878961a9683547a378927954a4566701026542130,
    color 0x075874a9584397948a528a04636985a9210673656712113032540,
    color 0xa7497341290856679a46879589a64356a872051a2813221051340,
    color 0x5a693823944837894740265a81469076a51383566a12012512340,
    share 0x83a2a8638495963541456978ab296596328a075ab541021012340 (packedPaletteRows 1 0x11808),
    reject 3,
    reject 3,
    color 0x49a6a375921543893640729481a465772895a28a5631051012340,
    color 0x32749a647975325348685a736263806128479a899812015051430,
    color 0x397a2546130862736847653968a358297a45051a2514921081430,
    color 0x893257574841a9953796423a647a80539a678365a812012012540,
    reject 3,
    color 0x4a5876250869186938974a156497a273985a05639a31221017340],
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
    color 0x7265a793743451263493657aa58960462586891a8a11023029170,
    color 0x244923a85936139a707a824565841753a89396a55681012012340,
    reject 3,
    reject 3,
    color 0x3872a64879641354639059317a71389976814645a912025052630,
    color 0x2866a1586737a4418370928a164569418a57a532a713042025360,
    color 0x24165a8793389aa5784395767928601629a986755614025021430,
    color 0x32598a5793857446361472a5a8756068379463217912081012350,
    share 0x2649b7372935516b8795268485749158670b6937a843012012340 (packedPaletteRows 1 0x5802),
    reject 3,
    reject 3,
    color 0x8392365348a172975a148957366a78407164a6457412025098130,
    color 0x8963247953415a25689079682a456a76814647835213012017390,
    color 0x1642974a35748689a368a915a75830589469164a5632021012430,
    color 0x83527463a843694757906413a4697037865961855a12021912840,
    reject 3,
    color 0x4a69198605a2932747438a9668a14527680369588a21713031240],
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
    color 0x87a584a3651594609a38246427842917a56354979721013023580,
    shareMany (0x9066234b65b3374273896553497845b196072815a511042972130, (packedPaletteRows 4 0xbc40460127004f402)) [(0xa4982a5263ba3752837946649359751b8407b896b511052042130, (packedPaletteRows 5 0x158106c0456012b0049402))] [exclude, exclude, reject 23, reject 23, exclude, exclude, exclude, exclude, reject 23, reject 23, exclude],
    color 0x5649a835785a376a6978451a25908739142893264721016012350,
    color 0x588a2934643737606728147a945430768599728aa411052652310,
    color 0x09443a5148896a3757861934a386225a974609856a12721021530,
    color 0x574a863178023465182a4569465717365802865a9a13912027340,
    reject 23,
    reject 23,
    color 0x0a564923a83446737826598973114659780725a65691812012430,
    color 0x65a768764a35375019a874857422409a86598316a312021421670,
    color 0x8693467a198537624698a59a54675a89043a28545001712412760,
    color 0x0a67354a6398453745728936695a114a9865046a8521012912430,
    color 0x598723693aa9483740679415478a605736813a678a21021612340,
    reject 23,
    reject 23,
    color 0x7855369a9546374a38147627a930a6782596918a4812021021530,
    color 0x07a8539a67543744582796875611629835094358a821014612370],
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x2415896562435799840431786986a16a72845973a56a71023032510 (packedPaletteRows 3 0x1602128109402),
    shareMany (0x41a732563894a72964a167285985a6053847a989761562031013420, (packedPaletteRows 2 0x130043420)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 3,
    reject 3,
    share 0x899746a6a582359a376901834753527a56087429456721021418630 (packedPaletteRows 1 0x11808),
    share 0x01489a5149aa267675342647859796845169a0527688a3312021340 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x45862a55723394837602376a4687917184a6599a685a91012012530 (packedPaletteRows 3 0x2620130109802),
    share 0x0296a73139456593a42465a977156a87a153603a892654812021340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0xa976375283a8246536920714538958a762587a494654a1021091630 (packedPaletteRows 0 0x0),
    branch [
    ],
    reject 23,
    reject 23,
    share 0x29a46433a56475937503187a652a7876028349876919510218124a0 (packedPaletteRows 0 0x0),
    reject 3,
    share 0x13293685a375471a68a9673859a251028a96418746a564027012430 (packedPaletteRows 0 0x0),
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2368 : Classical.choose (branch_form_goal 0 4 [524, 530, 2368]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 2368] tree2368 (by decide +kernel)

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
    share 0x08a1897968442396a5346a7450189a7645937086357652121021340 (packedPaletteRows 0 0x0),
    share 0x87a649816a942850795367076153a3a950738a29356a92121021840 (packedPaletteRows 1 0x11820),
    share 0x2893085945601a367176a4a285956974781a3950a98654312012340 (packedPaletteRows 1 0x5880),
    share 0x78560a92a34049a3637459427864178538679150957a61212012340 (packedPaletteRows 0 0x0),
    share 0x2381085693a57a89326746a9138a4732875649a05467a0121421530 (packedPaletteRows 1 0x5804),
    reject 3,
    reject 3,
    branch [
    ],
    share 0xa682580846a4035975319637942684a89657314073a091212712580 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x97880742365054a28a634635718345695789a6206a3a91291017240 (packedPaletteRows 0 0x0),
    branch [
    ],
    reject 3,
    reject 3,
    share 0x27094143582a9674856a9541607697840785a392a35563181021340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 4 [524, 530, 3074]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 3074] tree3074 (by decide +kernel)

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
    reject 4,
    share 0x06a388754a7034193a78a6915958463265a87019375562421012340 (packedPaletteRows 0 0x0),
    share 0xa38635a457629838295794301a6798165629a718645071024124530 (packedPaletteRows 0 0x0),
    share 0x34a0418a98687935379698a7564675a46375802695a751212021340 (packedPaletteRows 0 0x0),
    reject 23,
    reject 23,
    share 0x5a402694586985a47379a1365862a728749160379846a1023172450 (packedPaletteRows 0 0x0),
    share 0x4865a89572a433824672a04919473507316895a5971691032127840 (packedPaletteRows 0 0x0),
    share 0x9394842a786937564313769582785a642a8790a8574560121012430 (packedPaletteRows 0 0x0),
    share 0x7405a8295086314a7398376a527689a982756065497563121012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 0 4 [524, 530, 3136]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 3136] tree3136 (by decide +kernel)

private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 4 [524, 530, 6146]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 6146] tree6146 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 4 [524, 530, 6148]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 6148] tree6148 (by decide +kernel)

private def tree6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6176 : Classical.choose (branch_form_goal 0 4 [524, 530, 6176]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 6176] tree6176 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 0 4 [524, 530, 6208]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 6208] tree6208 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 4 [524, 530, 6656]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 6656] tree6656 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 4 [524, 530, 7168]) :=
  from_hybrid_multiple_tree 0 4 [524, 530, 7168] tree7168 (by decide +kernel)

private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [2368, 3074, 3136, 6146, 6148, 6176, 6208, 6656, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 2368])).mp certify2368 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 3136])).mp certify3136 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 6176])).mp certify6176 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 6656])).mp certify6656 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 7168])).mp certify7168 ht

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H3_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4
