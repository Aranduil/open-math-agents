import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_704_1344_2060

private def tables : List (Nat × List (Nat × Nat)) := [
  (39187560017027, [(31,0x3c0010068000038800105200041420008504080140820050104013002004880081208001481020120280044800211108004422001104a004408801090002412000504408041080210120803200010c028012880010a1080028080089200102141000812)]),
  (50579996946693, [(31,0x201c00200680000984002052008014200805040211408080500800530001048800112080104809001110200441080108400841400210486004048002c200043040100c022002c00100a200042840004a02020248020091008024080108900012108200812)]),
  (192791355782, [(29,0x401c0001064004018801006101001810100600802148001850800214100025008003220000c8400032020014420005104400424020108440041408010480024108008c100082c01020a20008284080092001024080088900062140080842)]),
  (58897870100616, [(31,0x201c000016100101820020520008142020050200814024004881001210400482180120440048081011202004440009108008440804105020441208010420084048020c800093040008c02000ac00400a20000a48010091004024080108900042140100812)]),
  (37934530603273, [(29,0x101c0001068008019000205200201408010488004121001048210012041004480003102a00424080108420041408010482004110021042200404a000c800a03080200b001002840004a020202480c0091020024082408901002141200842)]),
  (9625983984781, [(28,0x4007000101820480600808148002050802014100085020401300200484030112010044400211081004410801090010421080105000441200110428004048020c80000b040800a20000a840040a020802482100910000a240008842)]),
  (26449032217999, [(26,0xe80000382000160080414804005040005404100484010120402044800051100204410081102110424004108408041200210440024108200c108003009000b001202881000a1002028080409100102408020890)]),
  (80417282200977, [(27,0x801a00400640000981020860084014204005040101408048500820130001048202012048004482001108002424000508402041410110440204108020c200203040080c024002c00100a020802480004910000a240010842)]),
  (83333943409427, [(30,0x1064000418400406080061802800508002141008050200214044004c0012122000148210011204004420081104004440800909020042102210480204110009012000b200002c200083008100a10002280a00092000424400108900202140020812)]),
  (12995124769045, [(29,0x218800026100021802000d080081410000d020003402900484001120810048080811208004441001108010440a001090040421001104801041080410124003201000c200203040010c020402880008a1000428084009101002408012842)]),
  (76706700202519, [(32,0x126400049880002610004182001060084014800025080101408800501000330000148800192100014820005202000c440009108000c410011090100421002105080041100110120013200008c200203040010b00000a880008a1000124400109020202141000812),(1,0x5a00)]),
  (44172894576664, [(26,0x16201001820200604000548008050800214100085020201300000c8100812020044480011102001421080105018041200090440804048100c800013080100c100202c00004a2000428084049020082242800842)]),
  (77077579241753, [(17,0x801c00002640000984004060400414800045020801220001481001110880042100030120083200010c208002840040a020042482000812)]),
  (73775823068318, [(21,0x119004006103001820004604100122010048401012081004810021102200424008108440041100410424004048100c800083080002c020012880002a022002109000812)]),
  (40495729351714, [(25,0x401a0002061020018200105010003402010488040120810048080111200084440201104008424010108400841400810440084048004c800603008010b000042840040a0202024800089100012240002842)]),
  (58673967964589, [(13,0x1184000250400054040024880005204000c4200050840803080002c100403008008a200402108100812)]),
  (10628175741744, [(16,0x10068008018800205010021402080488020121010044101010420084048100c200103008080b001002808008920000a408002850)]),
  (28096266801972, [(21,0x9c000026400009880000e04008141002050110013001004840101208080481010112040044200210422003200802c020202c00020a2000828080809102002408400842)]),
  (3000105242807, [(9,0x8818802006008005404080481000511010044080030500403080080c02)]),
  (50809685782974, [(5,0x8190000160400414800024820800c02)]),
  (56454095410112, [(7,0x119004006008401204000c8088010480803008040850)]),
  (44534813696194, [(11,0x581002050104012201004820003104000c4080110442003200002c20000b008400842)]),
  (18224410316232, [(15,0x588000160800058020105010101402800481000911002041200410440043200100a2020028400029020042140040842)]),
  (38667625288905, [(3,0x1018100044c02000920)]),
  (19570078466509, [(7,0x200388004050080093008004110080902000a140002812)]),
  (6829939364826, [(12,0x40640010181020050100214024004c000111040104120010c800043040800c020012808080920)]),
  (85395932450400, [(3,0x21810000c808040c02)]),
  (763743277284, [(3,0x4018100105020201104)]),
  (71029265807590, [(5,0x581000850102012020044408100920)]),
  (15101151809644, [(8,0x860804014020024c0100121040042100810440023080010812)]),
  (13621710177022, [(4,0x868008014020084410008812)]),
  (44154624303128, [(3,0x10019000085008400812)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(27,0x181800000000181800001818000018001818000000)] []), .inr (ends [(27,0x181800000018180000001818000018001818000000)] []), .inr (ends [(28,0x18180000001818000000181800001800181800000000)] []), .inr (ends [(26,0x181800000000181800000018180000180018180000)] []), .inr (ends [(26,0x181800000000181800000018180000180018180000)] []), .inr (ends [(21,0x0)] []), .inr (ends [(20,0x0)] []), .inl 23, .inl 23, .inr (ends [(18,0x0)] []), .inl 23, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inl 23, .inl 23, .inr (ends [(13,0x1818000018180000)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inl 23, .inl 23, .inr (ends [(9,0x18180000)] []), .inr (ends [(10,0x18180000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900)] []), .inr (ends [(21,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(27,0x0)] []), .inr (ends [(27,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x191919)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x0)] []), .inr (ends [(28,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(17,0x1919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x191919191919)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(17,0x1919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(17,0x191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x19191919191919191919)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x190019191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x191919191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x19191919191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 2060]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 2060] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_2060


namespace E19OutsideThreePart52_704_1344_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (108044475705859, [(12,0xe20100182001052000414200105040401300100488002121002048200052044003200100c10)]),
  (15395783185029, [(15,0x801900002620000984000260800098082006010081480080508020141008050080413008004880801204000b080040c04)]),
  (35366409381894, [(12,0x106400401880100610048182010060100414200025008003210000c810008c100043020080c04)]),
  (23820862757640, [(11,0x20180420052008014202005020081404200500900122040048410012081004810400c80)]),
  (11546251536649, [(11,0x8019000406020081480080502004122001048410012048003200080c200083042200c04)]),
  (56496767041804, [(12,0x264000218800086100021808800508000930008048201012040013200004c100013020200c04)]),
  (44810356171533, [(11,0x5880080601008141000850204013002004840420c801003080002c100023020400c04)]),
  (66123631724945, [(13,0x100190010060800118044025040101408008500900122001048202012041003200080c100083020008c04)]),
  (21211670855699, [(17,0x4190001061000218100086012001420008504220140800850100214024004c0002122000148200812040803080002c101003020020c04)]),
  (65539831273749, [(15,0x218800026100031808000d080081410000d020003402100488200121002048202012044003200010c200043041000c08)]),
  (41350491937431, [(11,0x4190040060200098040405202001404040500800330000148800092108003200080c10)]),
  (26615065739928, [(14,0x16200401840400608100180800152000214040085008201300000c880801210000c820100c800413040040c04)]),
  (50801370226969, [(11,0x8182004060400414800105080041408000d00802130020048800052040083200080c04)]),
  (3422111275806, [(9,0x11900005604000942040048800052100404820004c800083080100c04)]),
  (45846670952864, [(7,0x80182002050400414084004c000052100013200400c08)]),
  (14504659798947, [(4,0x1060404414800024821000c20)]),
  (41232384705970, [(9,0x819000206100081820020604020148010048810012100044810002c08)]),
  (36892359823796, [(11,0x9900002620000982002052001014044004c004012100404820800c801003080800c08)]),
  (38184474710071, [(4,0x1060200054040024880100c20)]),
  (3445638248892, [(4,0x80060400034040024880100c20)]),
  (77094885636926, [(6,0x1604040180401052000034021003080840c08)]),
  (56164255734724, [(3,0x34040084880020c08)]),
  (59502759675084, [(3,0x218101005010004c08)]),
  (21623499539664, [(4,0x2060400214040014c00200c80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(11,0x190000)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x19)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x191919)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x19191919)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [] []), .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_2562


namespace E19OutsideThreePart52_704_1344_2816

private def tables : List (Nat × List (Nat × Nat)) := [
  (54510260196352, [(4,0x20060808018084005008100c80)]),
  (21733081360899, [(4,0xe2000414200105040010c02)]),
  (94560620384901, [(11,0x98800026100009820002602008148008050802014100805008002c200103010180c02)]),
  (35376760791046, [(12,0x1006200401840010601044180200852000214200085042001408002500a000c800103080200c04)]),
  (6159957236488, [(5,0x20180420052008014202005020008c02)]),
  (90710820301065, [(5,0x10180800860088014048003200080c20)]),
  (57495554376467, [(8,0x10610000981080050820014080285010002c80000b080020c02)]),
  (66870999562517, [(4,0x206010101480000d009000c20)]),
  (15084013817238, [(12,0x2060810018100026010201480040508002141004050200814028003200008c200043010800c02)]),
  (41900247489047, [(3,0x418800405021000c02)]),
  (52967897194520, [(6,0x1620100182040060200214040403200400c02)]),
  (80475382635683, [(3,0x1018801005011000c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 23, .inl 23, .inr (ends [(5,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 23, .inl 23, .inr (ends [(5,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 2816]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 2816] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_2816


namespace E19OutsideThreePart52_704_1344_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_6146


namespace E19OutsideThreePart52_704_1344_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_6176


namespace E19OutsideThreePart52_704_1344_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 1344, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 1344, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_1344_6400


namespace E19OutsideThreePart52_704_2060_2128

private def tables : List (Nat × List (Nat × Nat)) := [
  (46471824551043, [(27,0x3c0010068000038800105400041480200510004142000850404013002004880021210020482000520480045020011208004422001104a00440802109000241200050440084048100d00004300a004a208402808008920)]),
  (31143932532740, [(23,0x81a0002060081115008005200003440800504200140880050120014020404c0001122040048410012084004810101120040441040109001041100050120023080008c021002808800920)]),
  (26570311936390, [(22,0x11640040188010060804098020105080029402000c8400032020014500005108001441100109008042108010480024108008c800803080004c024012880020a022022481000902)]),
  (29760806197384, [(23,0x201c00040608000950002052008014400205080081402400488100121040048218012044004808101120010444000910801042400210420084048020c200023008002b00000a480100902)]),
  (46180909754633, [(22,0x407000801900100608020140801048800412084004810003102a00424080108420041218010442004108801012c003200200c201003008200b004002880004a020202480800902)]),
  (107247567091087, [(24,0x4007000101a00000e0800038024005400201440400504002540410048400212040804500081120001444040109008041200090420803400020c800c03081000b001202880200a020802480040902)]),
  (57777554239506, [(27,0x841a00004640080188001060804014800205080003410010501040140201048800412100104820201202000c440011108001441002104840041110410428004048004d000013080004c02000ac01040a200022808200902)]),
  (56958683458323, [(24,0x168000419000106080011802800508002141080050200214044004c0002122000148200812044004501001108004440800909020042100210480064048002c80000b080420c02002280a004920)]),
  (2957300310040, [(23,0x1001900401620100182010051002014200085040021408000cc00801210000c81001112000444080090840804120009044080404a000d000403200400c020042880010a020202480004902)]),
  (4578489309465, [(22,0x20070020018800085400041420200488001120800148100052020084500031108400441200109060042108010442004048400d000483200410b000042880080a020042480100902)]),
  (11133767456927, [(24,0x2007002001900800620200182080060080415002005200801420200504000340820050108014020014c000032084004809001120010440810109000242110010480043080080b000022880080920)]),
  (9041177033505, [(25,0x41c0040068000099000086200041440010508008141000850080812100014820021110040442020110400244082010848004120201044800410a000c202003008600b000802880200a020402480400902)]),
  (2547547674658, [(18,0x100680200182041060082015000105010401220010484040120208045002011200084440241108080440810108400241200810441003200080c02)]),
  (38144159800483, [(27,0x401c00000e8001018800406080041500200520040144010050404014040014c000412200104840201204000c808005120001444000510800442408010848104108800d004003200800c20000b008400b000022808002920)]),
  (3698389197229, [(14,0x8608004980202052000814200025040005404002488080120801048080111400024110200c200022881000902)]),
  (1861064796719, [(20,0x2620008182004050100114021004c0100121008048200212041004480401110100440900109004042102010480404110008d004403200100c200402808200902)]),
  (76609677567025, [(18,0x10068000058800016080005802200510001140880050082013001004880401210100482040120200845020010428003400100c800203080040c02)]),
  (89668867629876, [(11,0x9c0080062000098020205100081404040450100110808042101010120803008002b00)]),
  (58829077236533, [(18,0x80620040182080860090014100015020003404000d0080112202004840801208200480800914002044120010448004108800c8000c2c00100a20)]),
  (53980627578040, [(23,0x801c0000868000118022005200801420200502200120800848080111200404440201108080441010109001041204010440403400100c800403080020c020102c00004a020102480010902)]),
  (107912491172793, [(11,0x9c004006008003300100480800912008044102010840024108400d00004a880010902)]),
  (71538049759676, [(12,0x16402001820000d100003408004481100114000144401010900204210040d000202880040902)]),
  (47658086273984, [(10,0x464000054800025100401204000c80820112008044100030420022880010902)]),
  (75905255508034, [(7,0x1019000406080081404000c840003140000c410004d00)]),
  (31418533354436, [(5,0x34800044c00801140000ac00004902)]),
  (32518061508808, [(10,0x16401001440010501010140280048820012040024410400d001003200100a20)]),
  (99140781593801, [(3,0x414200044c00021042)]),
  (53023066600139, [(5,0x100182001051000812201004410005102)]),
  (3077400805709, [(3,0x8014080044210101042)]),
  (27133869327695, [(5,0x540200248800092041004500101084)]),
  (15059402636369, [(6,0x2502000322000444800111100084108040902)]),
  (97449478376418, [(3,0x4018804005020101110)]),
  (88768430809196, [(3,0x39001005021001042)]),
  (81649754203267, [(3,0x414028004500100d00)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(27,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x1900)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x1900)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x1900)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x1900)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x191919191919191919)] []), .inl 24, .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 2128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 2128] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_2128


namespace E19OutsideThreePart52_704_2060_2306

private def tables : List (Nat × List (Nat × Nat)) := [
  (80550242572803, [(25,0x3c00000e201001820008604004150001052008014400085040041402100488002121002048200052040024502001120a00442280110420042400050440804049000c800803080200c108012880010a10)]),
  (55562292301829, [(22,0x807000009a000026200009820020520020142008050402014080805008041220000c8100412024004440003104020421100105020041200030442004048002c40000b040100a20)]),
  (44162498087302, [(22,0x100620048182010060400414200025008003210000c80880114040044400051080014411001090080421100105020041200090424004048200c400803080008c104002880080a10)]),
  (64945184053384, [(22,0x807000003880001610000950002052008014400205080081402400488100121040048218012044004808801110002442040110401041400110480084048020c800093040002a20)]),
  (90161374865673, [(17,0x101c00010680000584008050200412200104840041208400481280109020042108010502004120801044001410a000c800813080400a10)]),
  (73281760189326, [(21,0x118804406100011810001540000544000150800054040015008003300000c8800812088004500021110040441004109000241100210128003200008c404003041080a20)]),
  (45675456988559, [(23,0x3c00000e800003820400540020144040050400054040404c00401210040481010120208045000811200014440081104100424020104800841100090422003100200c101202881000a10)]),
  (101857717004689, [(20,0x200680000981004052004014204005040101408048500900122001048202012048004480041108001421008105000441100810420024048008c400083080080c10)]),
  (27288580894997, [(26,0x87000401a00008620008984004052000034200205040003408000d008401300100488040121012048200412020024501081120400442010108400441200410124003200400c404003080080c100402880008a10)]),
  (12303160461976, [(25,0x401840400608080181010051002014200085010021402000cc00801210000c820003204000c8084011400044480009084300414020104800241102010120403200040c401003080002c101042880400a10)]),
  (12403970545951, [(22,0x804610200182010060400415002005200401410200502080140400148800052084004809001120000c420009104040424100108440041410010484003100010c204003040008a10)]),
  (52994159233440, [(22,0x20070008098802006080009500020508008141002050200114044004c0000322000148400052040014809001120400442001110404042400110440824108004c800802880010a10)]),
  (14538735205153, [(19,0x1001a0000862000414800105100041420008500808121000148200211100404420201104200424020108408041120010420203102000c200802880200a10)]),
  (30102001910697, [(9,0x98800205100021300004488020120210042400090840404140200c20)]),
  (100455409820077, [(10,0x46100081500002504000520401048080050840044140800c800403100008a20)]),
  (37045437082799, [(16,0x26200401500040501040130000848810012100084820021204100444100109004042102010488004109200c804003080200a10)]),
  (773778453168, [(10,0x10068000815000205020041140010444000909000442101010500404108100c20)]),
  (54473758123060, [(18,0x1006800009820000e04008148002051000814080c050110013000404820201204100480810114040044400411080404048200c100082880200a10)]),
  (44232462373047, [(17,0x5a00020620000584020060820018104005401001480400502002540408048200111200044440003050000c10a0010120403080080a10)]),
  (81524186973113, [(3,0x101810000cc00009042)]),
  (45845572171836, [(6,0xf00080181008044808010500804108020c80)]),
  (72147083305790, [(3,0x10018400084440041084)]),
  (90714302062786, [(9,0x3c0010068000414800205010201300000c4100050500044112000c80)]),
  (12189964553156, [(3,0x401a00000d400800c80)]),
  (1181980085704, [(5,0x2001a0000160810014400024440010c80)]),
  (81548595549641, [(7,0x381010052004014080044c000030500084108010c80)]),
  (54205054403021, [(3,0x8014080084440200c80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x191919191919)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 2306]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 2306] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_2306


namespace E19OutsideThreePart52_704_2060_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (80898824474752, [(23,0x801c000406400801880000e00808148010050410014020804c000112100804820005204080480800910802042400810840104120041044000c1080110120a03400200c800013040200c02)]),
  (73693891658882, [(15,0x1001880800610040150020051002014040084810005202020450001112004042108010502004120100d004003100040c02)]),
  (15679056520323, [(22,0xf0000038800086040041500010520080144000850400414021004c0002121002048208012048004502001120a00440882109000241200050440804048020c800803040010c02)]),
  (13560338520068, [(21,0x384010060400818020445402001480000d10200140880050120014020404c000112104044821001204040448010110400442400050420014049000c801003100008c02)]),
  (64358382186757, [(21,0x201c0020064008018800086100281480080508020141008050202014022004c000032040104809001110200441080308440041408010486004048080d00000b200002c10)]),
  (96939056343430, [(21,0x21c000106400401880200610040180201050800094020014c00003210000c80880114000144800051080014411001090080421100105020041200090420803100008c10)]),
  (82537362233480, [(22,0x807000005840010604000950002052008014400205080081402400484100120860048110012020404480041110002442004109000441200210420084048020c400093040008c02)]),
  (19792630689033, [(17,0x101c002006400081880002520000940800250080412100104821001204008480800310280042408010502004110040d008003200080c40)]),
  (1727165633803, [(22,0x80064001018800406100809810020600801148000450400094080014c000052080014810081202800450200912080044220011024004211001044000c108200c800023040200c02)]),
  (54486041341327, [(19,0x401810000e0090015000805101001410009501040121000848102011400014440081104020440804109008041200090420083200800c400803042000c02)]),
  (100109291411474, [(24,0x1007000801880000e040401480020508040140801050104014020804840041208080481020120200444800031100044420005104000c140021048810410a0010120013402000c800023100004c02)]),
  (62473011704085, [(22,0x862020018100086008101480000d080081410000d020003402100484001120801048080091404204482001110400442200109004042100110484003201000c400203040010c02)]),
  (11771659198488, [(15,0x11900200604002142000850200033002004840003204100450001110200142108010500804120100c80000b040008c02)]),
  (31001170090265, [(14,0x406040021500010520004142001050200052020084500081120004442080108408041408010441003400120c80)]),
  (35947408671386, [(18,0xf000041900000e2000118400805200201440080504020140810050101014021004820009110010441010110240042108010440024048100c40)]),
  (62983737876902, [(25,0x219000016201001802000d200021440000d08200141010050100034020104c00021210008482004120204045001011100404420021090800414020104808041110010120043403000c801003040800c02)]),
  (67485414032169, [(21,0x9880400604000580202051000114200205010021300080484020120808048080111200084420021104008440840109000242101010504004110004c800023100200c10)]),
  (109236504011053, [(11,0x40990000461000814200015010801210200482020109000441090010120803100008c10)]),
  (1861064993327, [(14,0x26202001840100540010140440048402012081004480201108100440900109004042102010480023400100c40)]),
  (50050941658161, [(4,0x160080114080024810041050)]),
  (36892309496628, [(9,0x38100026008081440020504100130010048401012080404480800d00)]),
  (67830657921077, [(12,0x206400021802000d400003440400484200120820048090010904004140800c800203040800c02)]),
  (55918549381566, [(6,0x40064000034400204440401084040410a000c10)]),
  (38861993251776, [(13,0x588004061010018020025080011410004482040120408044100031020084240801048000c108100d00)]),
  (105642508098500, [(5,0x344020044108011020014240020d00)]),
  (89144923736264, [(9,0x59000016040101802020510100140880048100810441003400400c40)]),
  (90344688047305, [(3,0x1018100024410010d00)]),
  (49724531716171, [(6,0x20050400414081004c000110440803100100c10)]),
  (4177312366925, [(5,0x100180220054000110848004110008c10)]),
  (98580650296655, [(3,0x5408800410a000c10)]),
  (44585327468887, [(3,0x112100104410008d00)]),
  (11183192090718, [(5,0x801880000d4000050448004108800c40)]),
  (79354136792672, [(3,0x215001004210201042)]),
  (58051855485544, [(3,0x38101004408100d00)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(19,0x191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_2592


namespace E19OutsideThreePart52_704_2060_2816

private def tables : List (Nat × List (Nat × Nat)) := [
  (20083813919875, [(21,0x3c00000e200041500010520000944001050800414106004880081208001481200114040044820011088004410801102008424000904800141100210128003040010c02)]),
  (92793893099524, [(23,0x384002060804018100016008111500000d1020014088005012001402004488100121040048210012040014808101120040441041109020041200410440014048400c400023080008c02)]),
  (90746661253381, [(21,0x201c0002062002814800805080201410080502020140201048800032040104809001110100440880308440041408010482004048002c800203100080c20000b040100c02)]),
  (38125967516038, [(21,0x10018101006008021480008508002141000250080032204004840003204000c80880114001044400051080014410041102400424020108440041408010480024108008c10)]),
  (3406221547656, [(22,0x807000005840040608008148020051000814200205008101220400484100120810048110012020024500101120200444000910800844080410500084048020c800493040100c02)]),
  (90161106430217, [(16,0x270008014102005020801404010488004121001048210012040804420003102a0042408010842004120801044200410a000c80)]),
  (98844462001551, [(23,0x41880000e080003802080510100141000950104012100014820021204080450008112000144420011080204410081102010424020104800841100090420083200840c400203042000c02)]),
  (101857775719825, [(23,0x101c000026040821802040520040142040050401014080485008401220010482020120480044800091108004420009090001421008105000441100810420023100020c200203040080c02)]),
  (57775948345362, [(23,0x801880000e0404014800205080401410010501040140201048800412080804808011120000c44001110800144100030500084121001044410410a0010128003200008c400013080004c02)]),
  (12995390910741, [(24,0x870000218800026100021802000d080081410000d020003402100488040121000448200412020024501081120800444100110804042402010840044121000c801003101000c200203040010c02)]),
  (21703959315862, [(20,0x461000058204006040201480040508000340802050080032080204810081140000c4204011040024210003048010410a002c800803102000c200103042000c02)]),
  (31077906911895, [(10,0x262001014080024840005202000c4120010440084108004c800023080080c10)]),
  (31001144924441, [(19,0x801c0002060801018100085400041480010502080122000148100052020084501001104600421020105020041100030122403200800c401003080400c02)]),
  (36595458876070, [(12,0x162000818204006008003480000d080401404020488004121004045020010500804112000c80)]),
  (100339474087079, [(13,0x80188004061000098200085400021440200488004120800142108010500104120004c400403040800c02)]),
  (14708855898921, [(23,0x81c000026200101840400604008150002051000814040044880201210080482020120200444800211080084410021102100424000908404041410010440023100200c200803040010c02)]),
  (28799100394671, [(13,0x2001840000e00840150000451001014044004840201208008480840111004042102010484003201000c20)]),
  (1707937407796, [(11,0x2184000260800098020205400081410020501040121008048102010840404048200c10)]),
  (32440731061045, [(17,0x20018401006080021802000d401001410001502000340400848080091400204440081104800440900109080042110010502003200020c20)]),
  (64481756578745, [(13,0x100188000860800035001004880401210100482000920400242400190421003200202c201003040400c02)]),
  (66186520508860, [(8,0x2006040003408000d01000922040045004011020804108020c80)]),
  (72147083311934, [(3,0x5810000d100008c80)]),
  (29141684461762, [(9,0x1018200016040041480001484000310200442100110442003100002c20)]),
  (5030220518340, [(4,0x4061000034080044408201044)]),
  (90344688571593, [(7,0x401c00040604040150000244120010840084108080c40)]),
  (88185214440410, [(4,0x851008014040024880081110)]),
  (15647171426533, [(3,0x2018400015041001102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(19,0x19191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x19191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x19191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x19191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(17,0x19191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 2816]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 2816] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_2816


namespace E19OutsideThreePart52_704_2060_3136

private def tables : List (Nat × List (Nat × Nat)) := [
  (72613176566915, [(19,0x401a00000e20002141020050208014040105008401300200488002121002048202012028004502001120800442000510420044080210900024120009044)]),
  (83929080600580, [(22,0x20680000988002060800118100206008111500002520200140880050120014020404c0001122040048410012084004810101120040441041109000441400110480104110005012)]),
  (2785601401093, [(16,0x20068004018020205200201420080504001140808050080412200044820003204010480900111020044100030840084140021048)]),
  (70550777276806, [(17,0x5900100620040182040060404018020105080009402000c8400032020014500005108001441100109008042110010502004120009042)]),
  (38556900268168, [(17,0x10182000254000814800205080801408020500900121040048218012044004808101120010444000910801042400410500044120801042)]),
  (12924787303565, [(17,0x4019004806008081480080504002140804048808012101004500201120100444040110420042400050842004140011048004410a001012)]),
  (89670413430159, [(17,0x101a00000e0800038024005400041480400504002540410048400212040804500081120001444008110402044080410900804120009042)]),
  (22692879816081, [(17,0x801a0040064000218020405200401420400504010140800850080412080804812001120800442000508402041400410480044110081042)]),
  (20943914715154, [(19,0x801a000046400801880210604040148002050800034101005020005404010488004120808048080031100044420005104000c1400210484004111041042)]),
  (83230998414483, [(15,0x5a000106400061802800508002141008050200214044004c00021220001482100110800444080090902004210221048)]),
  (97657322385685, [(9,0x218800086008101480020482004120200245000811200404210041042)]),
  (11737301557272, [(16,0x40060808018100805080021410008502000330020048400032040204808401140004448001110200142108010500804120009044)]),
  (92470742030617, [(13,0x101810000e00802150001052008012200014810005202008450008112000444228010840804140003042)]),
  (99094697679007, [(18,0x1680200190080062020018200105400801480200508000340800250108014020014c00003208400480804110204042400090841004140009044)]),
  (59618711911201, [(8,0x26401001810010520008121000148200091020804210201044)]),
  (63791623576610, [(15,0x401a008006080041802000d08000340201048804012082004810201140008444004110840044081010840084140081044)]),
  (73860972323245, [(9,0x218200205400009410001501000922040048408012080044500005084)]),
  (63433716148783, [(11,0x988040060404015004005040011402008481040111008044204011020404210201048)]),
  (71101988881200, [(5,0x80188001054002012200404120021042)]),
  (46593058878899, [(3,0x58208005020009042)]),
  (10665091703860, [(7,0x200188000260800038100c050102012040404501001108)]),
  (58828674583349, [(7,0x4018204005040005408000d0100813004004242001042)]),
  (63932000928697, [(4,0x40062000033000024810019042)]),
  (27566174583228, [(6,0x806202001820000d0808014100044810005108)]),
  (91638551385024, [(4,0x464000214101004810021090)]),
  (90714302062786, [(9,0x10190004062000058100105200083404000d0084012200014840003102)]),
  (3077803360589, [(8,0x2005200201420008504000930008048804011020044210101042)]),
  (89269504034899, [(5,0x118100024c004012080104500005042)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_3136


namespace E19OutsideThreePart52_704_2060_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (18272402352897, [(17,0x101a0080064008018400406080101810020510000340802050100052102004500021120008442040110240042420010482004110801042)]),
  (72613176566915, [(19,0x401a00200510100142000850400414021004c008012200084840081208080480a0011408004482001108001441080110200842400090480024110201042)]),
  (2785731031301, [(16,0x26801001810008510020142008050402014080805008041220000c810041202400444080110440042408010844004140801048)]),
  (105734612494726, [(18,0x10640040182040060404018020105080101404002500800321080048200032022004500005108001441100109004042110010502004120009042)]),
  (38556904986760, [(21,0x1001a000016100101820002540080144002050804014040205009001220400484100120860048110012020404480801110002442002110210042100410500044120021012)]),
  (107753560910089, [(13,0x41a00200640020140840050100412200104841001204000c40880109060042108010502004110801042)]),
  (36014531486861, [(17,0x40190004060812018020205080201410800500810122020048404011400804480401110100441080109001042108010500044120011042)]),
  (106148997487502, [(17,0x110184020060800054200015040009404000cc0000322000848400812088004502001120008444010110480044080210900084140009044)]),
  (36893855296911, [(18,0xe08000380240054002014402005081001410001501000940210048400212040804500081120001444008110402044080410900804120009042)]),
  (14174911344658, [(18,0x200680008182021060420018020205080003410010501040140201048800412080014810201202004448000311000444200030504004111041042)]),
  (4169240429331, [(19,0x419000106100061802800508002141080050200214044004c0002122000148200812044004481001108400441001110200242408010840084120081044)]),
  (97657325072661, [(10,0x261000218020205040003408100488040121001048080091400204480101084)]),
  (64667388108824, [(17,0x10019004006080801810100510020142020050400214040085008003300000c810081202004448001110200242104010500804120009044)]),
  (4605517830303, [(20,0x1680001184080060810018108006008041500400510080140820050108014020014c00021220000c821001202400448000310801044081010900024210401050)]),
  (9013685728672, [(14,0x400640080982040254000814080045011001300000c880005210001481000520240044100210900044110009042)]),
  (24434876693281, [(7,0x1001810010510000930000148200211100084212001042)]),
  (83376682834466, [(14,0x20610200182000860400418020805400009408000d008041220100482040120208045000211100804410081044)]),
  (10254909754148, [(7,0x11a0000460400215000804210003048000c110003042)]),
  (56909829876903, [(3,0x99000085100801220)]),
  (89821726779951, [(3,0x10018101005400021204)]),
  (733244703536, [(3,0x401a000404500011084)]),
  (10665091703860, [(8,0xe041001500020502010120808048101011404004440005042)]),
  (94013449325365, [(3,0x819000015021001050)]),
  (20470036806462, [(3,0x81900000d100009208)]),
  (108306488107202, [(3,0x38020014840011044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_3200


namespace E19OutsideThreePart52_704_2060_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (73751730459648, [(16,0x2006200801820000e008081480100508040141040050080112104004810041140002442008109000142100410480104110003042)]),
  (20083813919875, [(20,0x10068000038800806008041480200510004142001050402014021004c00801220020482000520480045020011208004422001104a0044080210900024120005044)]),
  (55562289164549, [(16,0x26800201480080508020141008050200034040805008041220000c810041202800448100111020044100030844004140801048)]),
  (3147720302982, [(18,0x8062010018101006008021480008508002141000250080032200104840003204000c808801140001442000510408042100410502004120009042)]),
  (38556904986760, [(18,0xe20000584004060800814802005100081420020500900130040048810012104004821801204400480810112020044400091080104140011048)]),
  (46180909754633, [(21,0x8018802006100801820a00604080180280050402014080104880041210010482100120420045008011202004410003102a00424080108420041408010482004110801042)]),
  (62402810553485, [(16,0x48060080814800205080021408040488080121010045002011201004440401104800440880109001042108010500044120011042)]),
  (56945798562579, [(18,0xe100061802000d1020014200085042001408008501100130000848800052084004481001108400441001110200242408010840084120081044)]),
  (109664889537942, [(14,0x4610000582040060402014800405080003408060500880130002045000091040204240009084000c120041042)]),
  (3608414328991, [(21,0x5a00004610200182040060420018022005201001440200508040141020050208014042005008005300000c821001202008448004110204042400090844004141001048)]),
  (74082467021865, [(19,0x9880040610100181000160080814408005010021300004488020121040048080111200084420021104008440840109000242101010500404121001044)]),
  (31551437734572, [(13,0x218800206040005480000d0200054020104c00003208080480880114010044810090900404210009044)]),
  (19453251037743, [(9,0x21a000106200003802040501020120800848104011100804420101084)]),
  (62303077319472, [(17,0xc01a0020062000114800205100081410100502008140408048802012100104480009110800442004110400242400110840404140101042)]),
  (111793982416049, [(3,0x58202004820021140)]),
  (20203573056947, [(17,0x5a0000162000058200016008021480800508040140880050104012080204808801140200444000310830044102010840024140201044)]),
  (89668867629876, [(8,0x26080003810020510008140410048401012080804810101140)]),
  (81524186973113, [(11,0x100188040061001018100085080009408000cc020012080024810021120000c440019042)]),
  (48594334464444, [(11,0x11a008006080801810000d080801410000d01000922040045000811040404240201042)]),
  (45758804245310, [(14,0x40061008018200016040003440000d0820014020204c00021210002482008111008044200051040104210401044)]),
  (91638392001472, [(11,0x1182000152000314100804c00011208000c808201104000c4080050840444110003042)]),
  (2753229234370, [(6,0x1604008140410048800092020014440011044)]),
  (86078397884613, [(5,0x8181020060080054400804808041110)]),
  (80346817285576, [(3,0x10014408004810003110)]),
  (71796880785869, [(3,0x114040024c00101042)]),
  (48008295264590, [(5,0x1184000860802014040404441001042)]),
  (45175834134611, [(3,0x218201004822001042)]),
  (52989857698020, [(3,0x1014041004820003042)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_3328


namespace E19OutsideThreePart52_704_2060_4114

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4114]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4114] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4114


namespace E19OutsideThreePart52_704_2060_4164

private def tables : List (Nat × List (Nat × Nat)) := [
  (11281010013315, [(16,0xf000401a000026400003880010540004148000850400414021004c0080122000848400812088004482001108a004408021090)]),
  (48727528937476, [(13,0x81a0002060804018100206008101500800520200140880050081013000044880101120000c440411090)]),
  (2785736667397, [(10,0x807000009a000086080081480080508020141008050200412200184809001110)]),
  (44368656517510, [(11,0x40188010060804018100405200801410002500800321004048200032020404440005108)]),
  (90161374865673, [(13,0x101c0001068000058024005200005420080502004122001048400412084004809001108000c40a001090)]),
  (98005735302030, [(11,0x200190000462000054100015020003300000c880081208002480a0091200084440009090)]),
  (36893857394063, [(12,0x4007000003820000e0092015004005040201408100484020120202044802011080204408041090)]),
  (31488972838289, [(10,0x40064000098100086008101480100508100141002048800412088004482081108)]),
  (56945798550291, [(8,0x10640006180280050800214104004c000032024004420009090)]),
  (53676859957525, [(11,0x21c0000264000218800405200003420000d02040921010048200412024004480011108)]),
  (20549486123032, [(8,0x1620100182020060404018020805080401410000cc00801210)]),
  (55373487676450, [(10,0x20060800418020805400003480000d08000340210048200211104004408021090)]),
  (19469426000445, [(8,0xe20008181000854000114200405020041208001480a001120)]),
  (82042687961918, [(3,0x1001880000d080081110)]),
  (55652133149887, [(6,0x4604200148001050810014080804880021102)]),
  (29141650383042, [(5,0x10188000160400214081004820003102)]),
  (75398958916548, [(3,0x2001880000d080801102)]),
  (1701279206735, [(3,0x5c000104820101110)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4164]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4164] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4164


namespace E19OutsideThreePart52_704_2060_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (108044475706499, [(8,0xe200801440010508002141020048800212100014810081202)]),
  (8978126121350, [(8,0x100620040182040060404018020105080009402000c840003202)]),
  (20964718942344, [(11,0x584004060800118100205200801440024508008140240048810012106004811001202)]),
  (110653810038161, [(6,0x10610002180204052004014204005040241204)]),
  (100926246896403, [(6,0x80608006180208051000214100084880081204)]),
  (27288572506389, [(10,0x862000098400086008101480020504000340210048804012104004810041202)]),
  (96976763439776, [(7,0x9880200608004181000450100032200014840005202)]),
  (46543043304482, [(3,0x818400805010009202)]),
  (21290606109101, [(3,0x118400015010101220)]),
  (72229809007151, [(4,0xe0081014041004880401210)]),
  (13409962375612, [(3,0x20018202005040021202)]),
  (73156476110914, [(3,0x10018400205010003210)]),
  (72147675546828, [(3,0x1018801005100003220)]),
  (35876877703906, [(3,0x4018024005100005210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4360


namespace E19OutsideThreePart52_704_2060_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4610


namespace E19OutsideThreePart52_704_2060_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4612


namespace E19OutsideThreePart52_704_2060_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_4864


namespace E19OutsideThreePart52_704_2060_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_5124


namespace E19OutsideThreePart52_704_2060_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_5136


namespace E19OutsideThreePart52_704_2060_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_5248


namespace E19OutsideThreePart52_704_2060_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_6146


namespace E19OutsideThreePart52_704_2060_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_6208


namespace E19OutsideThreePart52_704_2060_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2060, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2060, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2060_6656


namespace E19OutsideThreePart52_704_2114_2192

private def tables : List (Nat × List (Nat × Nat)) := [
  (26940672053893, [(22,0x26800009820002602028148008050802014100805008005300800488100111000841400110480203400002c200103010400b000402881000a0820028110009200402420040904)]),
  (8978130021510, [(21,0x419000206082001808100601004142000a500800322040048400032040014502001108080421100105020041201010440063020280c040042821008a042022480040908)]),
  (32528918387464, [(22,0x207000009900080601000950020051000814044004820801204042448000911000244080410500044120020d000023082000c080083010002b001002880004a08000a480100904)]),
  (8960325823374, [(24,0x80064000118040025010003300000c88000321002048220011400084440101104800440800908404041400090440803400008c082003010040b001202880400a0840028102009200802420100904)]),
  (36069221574671, [(29,0x101a008006020003804400540100148008051010014204005040025404400500800522000148200212040804500081120001444008110402044082010508804120200d000c03080a00c088002c00080a204002820080a040102481200908)]),
  (5122304032145, [(23,0x801a00400640004180800460101014801405080101410040502001140408048202112048004502001120800442200110200442100810504004110040c200013021000b000402880010a08)]),
  (107929845547154, [(24,0x200680001190001060808018041005200081420000d0404414041005008201220080484000520401044800111080014410041102000c1410010480014110004d000303010002a200102480008908)]),
  (45980194670613, [(24,0x8f0000218080206010101480000d10000341010048804012100204820041202400450108112080044400111080c042100090484003080800c080023010100a2004028124009201002420002904)]),
  (88202945957270, [(23,0x40190002060810018040805200101420000d02018140220148808812042004808481140100448040111008042100090448003402000c208803020210c040012c00010a200022820010908)]),
  (79371135240856, [(26,0x87001001900400608100180800852004014400805080021404008500820130020048400032081004500011120004444001110200242101010480024112000d000042882800a0801028100809200202420080904)]),
  (88098381845663, [(26,0x4007002001900008608200180401054008014201005040801408001488040121000148090011200104440003108010440800908410041410010480083400040c204003020080b0000228800809200202420080904)]),
  (3565160840353, [(20,0x107001001a000105200041440010508008141000850080812100084820009110040442082108480041202010442003010400b000082820040a040402480040908)]),
  (9159647959586, [(25,0x41a0081060820018080805400003480000d080041404010488044120208045002011200084440241108080441020110200841400810444003080400c080103010040a2042028200809200102420008904)]),
  (44191473753251, [(21,0x401c0000164001018200406020101804010540080148010050100053000104880201204010480800510800144082010844003080800c041002c00004a080042420800904)]),
  (40177946429732, [(23,0x9c000046800021500000d100009410100502000940400848801012100014480081108080441008110208042108010500884110004d00800b080004c080202882080a084022811200908)]),
  (70697630047525, [(13,0x5900004602008144001050400814040084840201204008480a0010440083400040c200402c00080a08)]),
  (82122146751526, [(15,0x348000851000034208005040401404000d008041300008484040120404045008010480804110800c208003020080904)]),
  (46460157667367, [(20,0x2700002150000852000214200085040021404204500808130000448080811082004410005084000c1400410480404110010c208003020100a080202810100920)]),
  (98840823824937, [(9,0x21900020500820120808048080211040803080004c042002c00400a04)]),
  (14440557185834, [(21,0x201a00010601000544020050404014080404c010012020404440081104008440801108402041420010480104110010d000043080010c048002c00040a200402810080904)]),
  (852050876715, [(12,0x207000101a0020064008018200015400081408000c8100212021004500008c040202810040920)]),
  (3479343255981, [(17,0x801a000406080009808020540000941002050200054042004840801208001481041114000142100110500024110040c044002c00010904)]),
  (66184641979567, [(10,0x20608080180400451000114021004c000212080804421000c08000b010080904)]),
  (39669002343088, [(8,0x100680040140801045000411040403401000a080202480080904)]),
  (32436349354546, [(11,0x201c000086400081820080510000941040048810012084004810011104000b400004a04)]),
  (85820576932916, [(14,0x27000009820002601008144002050800814104004c0020120410048081011404004420800d000013010080b00)]),
  (59379504133045, [(7,0x40182000150200813000404110040a04000a480010908)]),
  (68179083758779, [(7,0x4182001060220014080404c000031040012820400a04)]),
  (59431158587474, [(5,0x218202006020201210000c410008b00)]),
  (82476980880084, [(3,0x101c001004411000b00)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(27,0x10100)] []), .inr (ends [(27,0x10100)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x10100)] []), .inr (ends [(27,0x10100)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x10100)] []), .inr (ends [(27,0x10100)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x1919191919191919191919)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 2192]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 2192] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_2192


namespace E19OutsideThreePart52_704_2114_2312

private def tables : List (Nat × List (Nat × Nat)) := [
  (55058020045824, [(24,0x30070008018802006080005804040540040142010050410014020804c0021121040048110011404004480101110040441010110240042400050844004120204c108003010014a201402840100a04)]),
  (20386374244867, [(24,0xf000401a00000e20100182020051000214101004c004012200084840081208080480a001140800448000510408044088010900024110200c800803080200c100883012000a200042842020a04)]),
  (62125044142725, [(19,0x201c0000268000098800026080081480080508020141008050202014020014c0200122040044400210500044120002c201003040040c040202840a00a04)]),
  (44162502109574, [(20,0x100620008182010060404018040105080029402000c881001210000c810005140400424020108440041408010480404110008c100203010004a200202841000a04)]),
  (102256002771209, [(21,0x101c0001068002014080104880041210010482100120420044808011102004410003102a00424080108408041210010448003200004c200083042200c040082880400a10)]),
  (77130046221198, [(20,0x4620010181000260100054400015080005410002501000330002048200032024004500021110040441004109004041410010480024110800c041202881000a04)]),
  (98559182130705, [(20,0x200680040182004052004014204005040101408048500900122009048202012044004808081140001421008105001041210010441003200020c201203040040a04)]),
  (19981865900178, [(24,0x1007000201a00200620084181020060104014800205080003410110501040140200148102012020044500011120000c440005104010440800309040041200050440013040080c041002880010a10)]),
  (79515383204117, [(23,0x21c0000862000058200206010101480000d080081410000d02040122010048400812080104808009140420448020110404042100110484013201000c200023010100a200022840100a04)]),
  (58500827471896, [(21,0x588040060800054800805080021404008500800330020048400032041004500011120004440800509008042101010480024110100c80000b040010a200012840040a04)]),
  (52915209326751, [(24,0x4007000005a0080062000218201006042001804010540080148020050800034080014c000032084004809001120010440810109000242104010504004120040c204003040004c040022880800a10)]),
  (44344020048418, [(17,0x401a008006080201500000d200003420010501004122010048204412020804480021110080441020110200841400810440023200010a10)]),
  (26564927970467, [(17,0x101880010604010180401054004014040014c002012044004500005120001444000510200442410010484013201000c200012880004a10)]),
  (77005143509796, [(19,0x9c0000468000218800086040021500000d10000940800250080212200404840005120010440802109008042108010500804110002c200013040020a20)]),
  (38244726251558, [(17,0x5880000d400021440100501004130001848800212100404500101110008424200105008041202010444003200200c100042880080a04)]),
  (30121060959273, [(17,0x9880500604004140800150080213000104821001140008441002110210042404010504004110040c200803040104c040502880400a04)]),
  (88657592064810, [(17,0x201a00020604000548010050200054040404c010012204004821001202040448002110202041400410445003200010c201003040100a04)]),
  (21084447678893, [(15,0x10018100205080081408001501000922040048408012080014810801202040448040111000142100110502003200200c20)]),
  (37058321294511, [(14,0x40601040150000450200114040084880201208100444010108480041401010440803200100c20000b012000a10)]),
  (57252596912816, [(12,0x20062000038040205040401408020500820122008048202012040104440041104000b200100c20)]),
  (48572156093617, [(12,0x1608000581020051000114020804c0080120808044810010840403200100c200403010002a10)]),
  (94008941782066, [(16,0x206200081820020604020180400254002014404004881001208400481002112008044100031020044110020a200802840004a04)]),
  (82522042049588, [(3,0x815001004808800a04)]),
  (32990553768757, [(6,0x400604000350020048080811040013201000c20)]),
  (76026637059001, [(9,0x401a000406040003500100480800311008042100090481003082000c04)]),
  (48456979388476, [(4,0xf0000035000204810801050)]),
  (111262823101131, [(3,0x218042005040008c80)]),
  (106782292772044, [(11,0x38200406010401440000c882001202000c4800210900024210002c800013080002a10)]),
  (18247718638927, [(10,0x806080003440010482010120410044401010840103080010c040102840040a04)]),
  (91881444814931, [(3,0x218040015008400c80)]),
  (35445511924564, [(6,0x200680000580402051000412100404440401102)]),
  (59595850617434, [(6,0x20060100035000085100010c201003040200a04)]),
  (107400441080155, [(6,0x800510000320404044090010900804140100c80)]),
  (39080898603103, [(6,0x207000009810000d1020012020014410801050)]),
  (61818027160290, [(3,0x10014400014810004c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x1900001919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inr (ends [(13,0x190019191919191919)] []), .inr (ends [(12,0x0)] []), .inl 24, .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 2312]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 2312] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_2312


namespace E19OutsideThreePart52_704_2114_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (19807209657344, [(19,0x401c0004064008018802006080801808020520040142010050410014020804c010012040404500009108040440808109000142100090480a03402000c04)]),
  (29422951881219, [(25,0x3c0080064000038804006080041500010520080144000850404013001004880081208001481040120280045020011208004422001104a00440880109000241200050440403401000c800803080220c04)]),
  (26941034338565, [(21,0x801900200620000980408052002014200805040011408080500800530001048800412082004810041202400444080110402042408010840084140011048000b080040c04)]),
  (35357819219078, [(18,0x164000818201006010021420008501002940202048800032080014502001108400424020108440041408010480404110008c800043020280c04)]),
  (54519150953224, [(18,0x807000009900100601000950020051000814044004820401204400480810912000244400091020104140020d000083200008c208003020020c04)]),
  (85213170411785, [(23,0x9c002006400101820040602080148020051008014202005040a01408200501080140201048818012042004808003102a00424080108420041408010442003402000c800013082200c04)]),
  (1344884391053, [(20,0x207000005880090601008148002051000814200805040401300080482004120408048084011400804480401110100441080109001042108010500103080400c04)]),
  (66935473356177, [(22,0x4006400005880010602001180404052001014204005040101408004501004120800448120011208004442001108800440801108402041400410484004110010c800103080014c08)]),
  (26578869995666, [(15,0x80188000860208018041005200081420000d0400414040804808041120004442000510400841200050440013400040c04)]),
  (17942732048661, [(17,0x218800046020081804040520000342002050400034081004880041202002450008112000444201010844003200100c202003020100c04)]),
  (79233694190232, [(21,0x119000016201001820400602040144008050800214040085008011300000c8200812021004500011120004440800509008042108010500404122000d000403200010c08)]),
  (109246815625497, [(20,0x10700002150001052000414200105020041402020488001120800148100052020204480021110200442100110420042101010502004110400d000483200800c04)]),
  (55815977713818, [(15,0x401900000e200021808000e01020141010050101014020014c0010120201044800091100044110020d004003080100c08)]),
  (110095516710172, [(17,0x401820000e020009804020520000944002050808014100104c002092200804820005202010444010109020041410010441003401000c80)]),
  (88098381845663, [(17,0x200188000860800098040105400801480100504080140800148800092044004480041102040424000908410041410010480083401000c08)]),
  (26680958655010, [(13,0x204182080060202015000105010441220100481004120200844400210500204111000c201003020040c04)]),
  (8972741926051, [(7,0x101820002602010180401054000110904003201000c20)]),
  (22594350319908, [(19,0x819008086200021808008540000344010050200094040204c0002122002044202011040084240201084000c1400210440013400002c200013020080c04)]),
  (5644464556842, [(6,0x152000054100404c010012020204410010c08)]),
  (65056289366445, [(11,0x21820000e020081500020502000540400148100111400804240005084000b400200c20)]),
  (110175844506159, [(9,0x818200406010401500004510040111008044201010842004121000c08)]),
  (83580760892850, [(9,0x21900020620001180400250090012042004500021108000b400002c20)]),
  (33276509107635, [(9,0x5820800508000320820044404011044004140008d000403200020c08)]),
  (75355889116212, [(8,0x406200801820020500840120404045010011104004410020c08)]),
  (74222240334645, [(8,0x1006080005808000d02001122002044400811044004240800c80)]),
  (75355499339842, [(6,0x400602001180402051000814021004880003104)]),
  (76457618825285, [(4,0x1060800054080084c00080c80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(18,0x19191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x19191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x19191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x19191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x19191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(9,0x1919191919)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_2576


namespace E19OutsideThreePart52_704_2114_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (81448622231936, [(22,0x2007000101900200620001181020060200814801005041001402004484020120800148102012020404500011110002442010110202042400050840203400200c100803022000c04)]),
  (72044624216706, [(19,0x2001808040601040150010052008014401005080401408080501040140200848100052020204500011120020441010108420041408010482403400004c10)]),
  (11830765836803, [(22,0xf002001900000e200041500010520080144000850404013000084840081208100480a0011408004482001108800441280110220042400090480014111000c800803040220c04)]),
  (62125044142725, [(16,0x26200009808200601028148008050802014100805008005300200481100111000841400110480203400020c801003040040c04)]),
  (8978130021510, [(18,0x870000419001006040401804010508002940240048400032040014502001108400424020108440041408010480404110008c100043020080c04)]),
  (41233107429641, [(14,0x27000801900020620010180808050200412104004810003102a00424080108420041408010448003202200c04)]),
  (59537860176782, [(17,0x11880040604001180400151000054200015040009404000cc00003202008444010110401042401010500024110200d000023020400c04)]),
  (57784576223631, [(21,0x3808000e01100150040052002014404005081001410009501100140210048400212040804500005110020441008110201042402010480083200200c102003020004c04)]),
  (96810175089298, [(20,0x464008018802106040021808200601040148012050800034100105010041300000c840201202010450001110800144100210484004110004d000083040080c04)]),
  (61923255879957, [(21,0x2188080060400118080206010101480000d080081410000d02040121000448200412020024501081120800444100110880042401010840044121000c804003020008c04)]),
  (33211045511832, [(19,0x100190000162010018080026010401440008508002140400850080033002004840003208004440800509000242108010500404120100c80000b040400c08)]),
  (50251144847641, [(19,0x801c0004060400215000105200041408010500801120800148100052020204480021110200442100110460042101010502004110400d002483200080c04)]),
  (38146482258074, [(18,0xf000401900000e2000038040805200201440080504040140404050080053001004820041120002444100108410041408010440043020100c04)]),
  (17729637667999, [(21,0x41900800620040181080060100415002005200801420100504080140810048400052020104480003108010440810109000242104010504004120020d004003041000c08)]),
  (44328990284322, [(16,0x8006020201500000d080041404100484040120410048082011200084440201108080441020110200841400810440043400400c08)]),
  (8972741926051, [(14,0x406200041810040601004150010050100092080804812001202001444000510800144080110904003200080c08)]),
  (59412957465124, [(14,0x8604000344000250200094020084840005120020442020110402044082010840884110004d000013040004c08)]),
  (27799364215846, [(9,0x21440000d08040140400848201011100804110800d004003200200c10)]),
  (109045344412077, [(12,0x100640008142000250400814080015010801208001481001114010044802010900024110800c80)]),
  (4622728436271, [(7,0x41880040601001144000848104011200804420009090)]),
  (83649465815728, [(11,0x80188000260400814080205010081402010450004111001044104010900404140010c10)]),
  (45652897244209, [(14,0x80640000588000160408014400045020201300100482000920401042410010840104140008c801003040100c04)]),
  (39892328687026, [(4,0x8050820012080044410002c08)]),
  (111622220394803, [(3,0x20014401004820020d00)]),
  (40190844380212, [(3,0x98040404820800d00)]),
  (68380413734965, [(3,0x58080404110080c10)]),
  (81959295717431, [(3,0x218040105020201300)]),
  (3376918772156, [(5,0x2001810000d0100034020804480101090)]),
  (110069494950718, [(3,0x58108005008081300)]),
  (6136705784772, [(5,0x34080044c000810840804110020d00)]),
  (68058364528993, [(3,0x818088005008101044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(18,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(20,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x191919191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x191919191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_2592


namespace E19OutsideThreePart52_704_2114_3080

private def tables : List (Nat × List (Nat × Nat)) := [
  (11674736997249, [(18,0x8640010181000260100814800205100081420002501000521080048200052048004808801140008448000310800844090010900024212001048)]),
  (19607650424836, [(17,0x81a0002060804018100206010111500800520000344080050081013000044881001210400482010112004044100090900044210041044)]),
  (552124682885, [(14,0x26800009880002608008148008050802014100805008041300800488001120840044400051084004140011048)]),
  (26570181848198, [(18,0x16400201880020608040181010060102014800105080009402000c882001208000c810005140800442100109008042110010502004120101044)]),
  (21720880325773, [(17,0x40190000162002018040205200081440020508020141004048808012100024808401140080448040111010044108010900104210801050)]),
  (24353488087950, [(15,0x11880200608010181000460100054400015080005410000cc00003208000c80802111004044100410900404140009044)]),
  (88845779709327, [(17,0x101a00000e0800038044005400201440100504002540400148800052080084810201140020448000511002044100811020104240201048)]),
  (80966996086161, [(14,0x2006800005480020510100141000850080412080804812001140800448200110880044080050840204141001044)]),
  (11048268389010, [(17,0x801a0000464008018802106040801804020508000341011050104014020104c0020120808048080411400044420005104000c141001048)]),
  (97107569248533, [(11,0x2188000160801014800205040401210100482004120200245010811200044420101084)]),
  (83238828793880, [(18,0x4006400005880400608080181000454002014200085010021402000cc00801210000c810011120004442001110200142400090840804120009044)]),
  (96894474867871, [(18,0x1680200188000860804018108006010041500200520080142010050400052200014820005202400448000310801044081010900024210401050)]),
  (83033077062178, [(18,0x10680004188081060802015000405200003420210501000340201048808012041104808201120008444024110808044102011020084140081044)]),
  (2375672192163, [(4,0x4062010014400804810005102)]),
  (32032743230250, [(11,0x201a0000151000054100404c01001220040448010110800844080110840204140041044)]),
  (101379751680559, [(7,0x41880004510010140408048204011100804420101084)]),
  (66057279771312, [(3,0x38040205008041110)]),
  (4398744118066, [(11,0x2190002060400094100805010009402400488020121040048110012022004500011044)]),
  (62879799919032, [(4,0x468000814020444440401084)]),
  (48966951643202, [(6,0x40620010182000851000814041004880201108)]),
  (91505973480011, [(3,0x10018201004440201084)]),
  (20588685669966, [(3,0x118808005040021204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(6,0x1900)] []), .inr (ends [(5,0x0)] []), .inl 24, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 3080]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 3080] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_3080


namespace E19OutsideThreePart52_704_2114_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (72650206090240, [(16,0x20062008018200026020101500100508000540440050082013000044841001204040444000910804044101011024004240005084)]),
  (73162932378115, [(18,0xe20100182080054008014401004c004012200084840081208080480a00114080044820011108004420005104a0044088010900024120009044)]),
  (27043306805509, [(15,0x9a00000e01008148008050802014020014c0004122001048200412024004440801104000c2110010502004120003044)]),
  (17774223043718, [(18,0x16400201880020608040180408052008014400105080021402000c881001210000c810005140800442100109008042108010502004120101044)]),
  (19333973558024, [(11,0x10142002050100214020404881001208200481100120200244808011100024408005050)]),
  (41233107429641, [(12,0x2006400401820040602020140801048800412104004810003102a0042408010842004140801044)]),
  (107428969489290, [(16,0x16200009808000e010009480010508004140801050080213000044880011210004482000320400845000211100024410003084)]),
  (15264678347020, [(16,0xa068000099000086200021808220540004148020051020014202005008201208040481001120200245000091100024410081084)]),
  (1345421255821, [(17,0x4019000016200201804100540008148002051000214081004c008012101004500201120100444040110428042400410842804140011048)]),
  (61737420827534, [(16,0x800640001188020060800118042005080009404000cc00003220000c840081208800450010110480044080410904004140009044)]),
  (57865441951121, [(19,0x801a00400640000588001060200118040405200101420040502001140400850080412080044812001140800448200110880044080110840104121001044)]),
  (11185707206802, [(16,0x2006800011900200620004182020060104014800205080021408010501020120201044800111080014410041102000c140005044)]),
  (58393366501911, [(19,0x41a00010608004180801260101014400025080101408800501000330000148800092100014808009140000c441001108000c4104010840084142001044)]),
  (4073986400920, [(17,0x1001900400608100180810051002014200085020081402000cc00801210000c820003204000c80801112000444080050900024210801050)]),
  (110090952258844, [(22,0xe800401820000e020029804020520000944002050800114080085010041300082488020121008048200411400104480041110002442000910204242408010504004121001044)]),
  (96894474867871, [(8,0x86082001804010540000522000148081010900024210401050)]),
  (2959787744419, [(9,0x1018040105401001440100501000320808048100032020014408011090)]),
  (13798257297700, [(8,0x46800021500000d10020110402044080210902004140201044)]),
  (84973971579558, [(3,0x41a00000d008021090)]),
  (18581139003691, [(5,0x8018080215400005220000c810041050)]),
  (73839499596205, [(5,0x380802054008012080044140009044)]),
  (30872907682480, [(3,0x814020104410401090)]),
  (109956367713077, [(3,0x801a00000d400201090)]),
  (96937463370953, [(3,0x11a000025400101048)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_3088


namespace E19OutsideThreePart52_704_2114_4164

private def tables : List (Nat × List (Nat × Nat)) := [
  (20386374224387, [(15,0x3c00000e20100582000850400054081004c004012200084840081208080480a0011200014442001108a004408801090)]),
  (964709847685, [(11,0x9a00002620000982000260200a1480080508020141008050080053000084809001110)]),
  (61754688154758, [(11,0x59000206080401810010508080141000250080032204004840801202a004421001090)]),
  (88512107424009, [(11,0x1001a004006040101808400520000542008050200412200104841001202000c40a001090)]),
  (24353488087950, [(8,0x46200101810001508000330002048200211104004420041090)]),
  (101823491644817, [(13,0x801a00004608005180804052000114200445020101402020488004120880044800111108204422001102)]),
  (99009198344850, [(12,0x200680001190020062008418101005200081420000d04004130008048080051200044420005102)]),
  (22765689247768, [(11,0x100190000162010018080805080401408008500800330020048404012080044480005090)]),
  (28814997340314, [(4,0xe2000038200105400401208)]),
  (38740876410017, [(11,0x201a00200620100181001052002014088004c0008121000244800091100404420081090)]),
  (53174464420386, [(9,0x418802106082001808080540080140801048804412020804480021110)]),
  (96933672127651, [(4,0x4060801018080105400011090)]),
  (72607096998692, [(9,0x11a0080062000038200085400009480000d008021220040c840021090)]),
  (73326010715174, [(12,0x8640000588010060400034808005040401408000d00806122001048400412080204480801108)]),
  (44677126953770, [(5,0x8181010050220014020404c01001202)]),
  (21084414189997, [(5,0x8150004048808012082004808201090)]),
  (66195379591727, [(3,0x2001a001005400009090)]),
  (30787023185330, [(4,0x20060200094100084480003102)]),
  (41840111832116, [(3,0x2018100404821001102)]),
  (68174926381877, [(8,0x206400005808000d400003410000d0200112204004840009202)]),
  (55156292486717, [(3,0x38800085400801220)]),
  (27729438427712, [(4,0x40060401015001004880003202)]),
  (83428323250902, [(3,0x418100205400101208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4164]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4164] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4164


namespace E19OutsideThreePart52_704_2114_4240

private def tables : List (Nat × List (Nat × Nat)) := [
  (99038485156864, [(14,0x1007000081900200608080180804054000114401005080201300004482001120400448080091080404410101102)]),
  (90755118422531, [(14,0xf001001820004602002180400450084013001004880081208080480a02114080044820011080014412001102)]),
  (81180301580548, [(11,0x81a0002060800818040445400003440800500800930000448810012080404480101104)]),
  (96939060243590, [(10,0x80700000590002060804018040105080009402000c8800032040014500201108)]),
  (94009640397065, [(10,0x4070000818200406020081440080502004122042048120012021004480003102)]),
  (50741767154574, [(10,0x460100054400015080009404000cc00081208000c8080211080084410021102)]),
  (44865314596879, [(17,0x101a001006082001808000e011001500080510100142010050200254044005008005220001482002120408045000811200204410081102)]),
  (107552845826069, [(10,0x406800021808000d100101420040501040122001048090011400204480011108)]),
  (15619949462168, [(6,0x40060808018080085010021402000cc00801202)]),
  (9051749288987, [(7,0x200182000451001014080024c000092040024808101108)]),
  (61710102779039, [(12,0x10068020019000086082001804010540040144020050808014080014880005202000c420401104)]),
  (91526023822497, [(3,0x1001a000085008101108)]),
  (26564927970467, [(7,0x5900040608080144010050108012080804810005108)]),
  (41827213871396, [(3,0x11a000025010081108)]),
  (50597183102245, [(5,0x390002051000814040044820021202)]),
  (1383294606760, [(6,0x200608080180401050200053000084809001140)]),
  (93605352442666, [(3,0x2019001005020011204)]),
  (73848087433645, [(3,0x10019000015010009220)]),
  (6670948419784, [(3,0x59000405008021208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4240] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4240


namespace E19OutsideThreePart52_704_2114_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (63854113065984, [(8,0x2006200801820201602040142010050410014020014880011210)]),
  (54471761935362, [(11,0x10182080060420018081005200801440100508040140810050080032100404820021202)]),
  (11590281222659, [(8,0xe201001820200510002141010048800212100204820201202)]),
  (88513247711877, [(5,0x988000260200814800015022001220)]),
  (68333953198990, [(6,0x4620000980800150800054100204820003202)]),
  (70732299115042, [(3,0x418802005020401202)]),
  (77005143509796, [(3,0x218800025020101210)]),
  (30787081905586, [(7,0x81880020608008181008052000094020084880021208)]),
  (74649410097878, [(3,0x418100015020101220)]),
  (33209702257626, [(4,0x4060408018080085100009220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4356


namespace E19OutsideThreePart52_704_2114_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (19873647956992, [(9,0x8018802006080101480100508010141004050101014020044841001204)]),
  (108347304466947, [(8,0xe201001820200510008142000850404012200084840281202)]),
  (105735153265798, [(7,0x401810100601004142000150080032204004840003204)]),
  (28640454167186, [(9,0x80188021060408018041005200081420000d0400414040084810201202)]),
  (28388081502485, [(6,0x8620008180404052000034021004880401210)]),
  (137451623583, [(7,0x21820100604200180420052004014100014880005202)]),
  (70732248783394, [(3,0x20018200105010009202)]),
  (8972741926051, [(5,0x10188004060800418100025100201204)]),
  (59412957465764, [(3,0x401810000d100021220)]),
  (91021284384806, [(3,0x58801005010021220)]),
  (37268196787241, [(3,0x4018100205101001202)]),
  (67217115319082, [(3,0x818101005011001220)]),
  (74991472450095, [(5,0x10180400451004012201004840401202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4360


namespace E19OutsideThreePart52_704_2114_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4610


namespace E19OutsideThreePart52_704_2114_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_4624


namespace E19OutsideThreePart52_704_2114_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_5128


namespace E19OutsideThreePart52_704_2114_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_5184


namespace E19OutsideThreePart52_704_2114_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_5248


namespace E19OutsideThreePart52_704_2114_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_6152


namespace E19OutsideThreePart52_704_2114_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_6272


namespace E19OutsideThreePart52_704_2114_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2114, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2114, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2114_7168


namespace E19OutsideThreePart52_704_2308_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (106944964078083, [(17,0x3c00000e2010018200086040041500010520080144001050800214101004c00401220008484008120800148120011408004481000c80)]),
  (14296246395141, [(12,0x2062000814800805080201410080500804122001048200412040014501001110000b080040c08)]),
  (38115188328454, [(11,0x401880020608040181010060200414200025008003210000c8108011400023040010c08)]),
  (21621814336264, [(12,0x20700000388000254008014400205011001220400484100120810048100091100083200020c40)]),
  (14295072549129, [(9,0x101808080502004122001048410012040014502000c800803080020c10)]),
  (62818687371665, [(15,0x1401820400602010148004050810014100405010021402400488004120808048120011201003200400c400203040420c08)]),
  (63581054599445, [(20,0x862000098400086020003500040520000342002050400034081004c00401220800484008120808048100091404204481000c801003101000c200203041000c08)]),
  (29912509600408, [(18,0x16200401840400608100180810051002014200085010021402000cc00801210000c82000320400444808011100403200040c40000b040400c08)]),
  (29350224748825, [(15,0x8182004060400414800105080041408010d008801220001481002114000844800211102403200002c401003080400c08)]),
  (45443531676194, [(15,0x8184000460800218108006020003500000d200003404000d008011220002482020114008044800211100403100400c08)]),
  (14504659798947, [(7,0x11810002602004150000248200051200014441000c20)]),
  (55815923360036, [(16,0x862000118400046040011808000d1000094101005020009404001488080121000144808011100013200002c201003040100c08)]),
  (38691394446374, [(16,0x16200201840000d2000214408005040401404000d008041220010484004120810048101011400404441000c800023080200c10)]),
  (32266665428009, [(4,0x40060400054020084c00008c40)]),
  (3445440908074, [(5,0x80181010050201013000043080010c08)]),
  (63617475322285, [(7,0x21820020540000941002050208012102003200200c40)]),
  (72779162341935, [(4,0x450100114021004c01000c20)]),
  (82678536422064, [(6,0x1608004150010050200413000104440140c10)]),
  (3492078691505, [(5,0x581020051002013000804480100c20)]),
  (47530835251255, [(3,0x20018100015010011300)]),
  (2328687203532, [(7,0x9808100510200130080048210012040013080004c08)]),
  (71777561823693, [(3,0x58082005008080c20)]),
  (53648575154671, [(3,0x98202005100400c08)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 24, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 24, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 24, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 24, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 24, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x1919191919)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_2562


namespace E19OutsideThreePart52_704_2308_3080

private def tables : List (Nat × List (Nat × Nat)) := [
  (14412778646273, [(18,0x8006800101880800610200182080060420018028005200081440002501200130080048800052108004820005204800480a0011400084482001110)]),
  (19287642743939, [(16,0x100680000388000860402018020105400041480200510002141000150100414021004c0080122000848400812088004502001120)]),
  (75751227987972, [(14,0x2620000384002060800818020445400009480000d1020014020404c0001122040048408012084004810101120)]),
  (2751147938437, [(10,0x268000098800026080081480080508020141008050080112080014501001110)]),
  (98587786914182, [(11,0x201880100608004181010060080414200025008003210000c820003204000c808801140)]),
  (90771133007247, [(10,0xe8000038200016008201440400504002540400848102011400204480405110)]),
  (81516751900049, [(7,0x81840002604000548040050400412080804812001120)]),
  (79485786931987, [(9,0x418400406080021802800508002141000850110013000014820081204)]),
  (100364808428831, [(10,0x80062000118408006080041500100504080140400148800052024004480401110)]),
  (80627903765026, [(13,0x8184080060800218100106008003500000d200003420000d01000340210048082011400804480021110)]),
  (38572205867173, [(7,0x9820080604008144000250800213000044820021202)]),
  (23854797620396, [(3,0x218808005080041300)]),
  (56729406639288, [(3,0x1014100084808041140)]),
  (44019140929602, [(3,0x58100085100401220)]),
  (29865081453769, [(4,0x4060404015000105082001204)]),
  (79493888950605, [(5,0x2001880000d2008014100024810081140)]),
  (20588685669966, [(3,0x118400205080003210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 3080]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 3080] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_3080


namespace E19OutsideThreePart52_704_2308_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (71769181923843, [(12,0xe2000415000105200801440010508040130010048800212100204820005204100480a001140)]),
  (29173652525701, [(11,0x9a0000262000098200026020081480080508020140280048800112080084501001110)]),
  (20523002284038, [(10,0x806200401820100602020148020051000414200085008003210000c810801140)]),
  (63842719636232, [(14,0xe200011808002540080144002050100214020404881001210400482180120440048080051400024480009110)]),
  (40683351615753, [(6,0x100608020140801048800412104004810005140)]),
  (111827016000394, [(17,0x11a0010062001018400026020401802002540000948001050800414080025010029300004488001121000448200032040084500021110)]),
  (53439493870481, [(12,0x200680040182040060208018021005080011404008500804120808048100212024004480009110)]),
  (106366388209046, [(4,0x461000414020014880081204)]),
  (54545075802647, [(12,0x10680000988001060800098080106008101408800501000330000248400052020024500801120)]),
  (9016437264408, [(4,0x40060801018080085008201300)]),
  (36423632532508, [(8,0xe800003808000e00808148000251000413000804840041110)]),
  (100364808428831, [(7,0x11840800608004150020050102014020014809001120)]),
  (72396390580653, [(3,0x38080205200041202)]),
  (38694706944559, [(5,0x380200451002012080084810401120)]),
  (29870302839600, [(3,0x58200105400009210)]),
  (82657016546481, [(10,0x162000058200406020005802400520080144080050082013002004820003120)]),
  (20203707274675, [(6,0x1608040150000852000032080204810081202)]),
  (72076681585716, [(7,0x9820020520008144010048401012080804810101120)]),
  (73919273668663, [(5,0x384040052010014080014808011120)]),
  (27067106573118, [(8,0x4006100801820000d1020014020204c000212100024820081110)]),
  (61819159622347, [(3,0x58020805100081220)]),
  (50199984215376, [(3,0x4018402004810201120)]),
  (90380246793297, [(3,0x3a000025200011120)]),
  (82470573329236, [(5,0x101a0008060800814400404808401120)]),
  (79389196915674, [(3,0x34080084810009120)]),
  (19461883334884, [(4,0x10061020012100104820801120)]),
  (30353643804902, [(3,0x5840000d081001202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(6,0x1900)] []), .inl 24, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_3088


namespace E19OutsideThreePart52_704_2308_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (61655086142464, [(8,0x206200021840200602002148010050410014020044841001204)]),
  (106944964078083, [(10,0xe2000218104006008041480200510002141000848400812080014810401202)]),
  (11571131585157, [(7,0x9880002602008148008050402014028004822001202)]),
  (21533802105608, [(4,0xe2000814044004821001202)]),
  (84663841892617, [(4,0x860080034080104841001204)]),
  (23867431101322, [(8,0x1006200101840008520008141001050200112100044820003204)]),
  (68318921350158, [(5,0x1188040061000094042004840081208)]),
  (30848099339026, [(4,0x20060400c14040104820201202)]),
  (100401809162517, [(6,0x862000098400015200081410000d020041202)]),
  (79978104438166, [(4,0x40060400034080204810005202)]),
  (29913567088664, [(7,0x5880800610100180800850100214022004840003204)]),
  (100364808428831, [(6,0x4610000380880060088014040084840005202)]),
  (100340589505447, [(6,0x40610080180800851000114020204820011202)]),
  (55187379461295, [(3,0x38020405010021208)]),
  (3492179346609, [(3,0x58108005008801208)]),
  (63280588563508, [(4,0x20060200814401004840201204)]),
  (21073320060105, [(3,0x1018100105008011204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_4384


namespace E19OutsideThreePart52_704_2308_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_4610


namespace E19OutsideThreePart52_704_2308_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_4640


namespace E19OutsideThreePart52_704_2308_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_5128


namespace E19OutsideThreePart52_704_2308_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_5184


namespace E19OutsideThreePart52_704_2308_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_6160


namespace E19OutsideThreePart52_704_2308_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2308, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2308, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2308_6272


namespace E19OutsideThreePart52_704_2564_3074

private def tables : List (Nat × List (Nat × Nat)) := [
  (28873196067331, [(9,0x2001900000e201001820010540004148020051000214101004c00401220)]),
  (49495650863365, [(3,0x5900000d010041220)]),
  (94172476976014, [(6,0x462001018400015040009404000cc00003220)]),
  (109206621618319, [(7,0x5840000e08000380808051008014200015010401210)]),
  (56762707986833, [(3,0x98100405201001220)]),
  (39354149389075, [(8,0x106400003840002604000344004050820014080084880009210)]),
  (30588114022677, [(10,0x40064000218800026100021808040520000342002050400034081004880401210)]),
  (82140117753880, [(9,0x11900001620100182004060200054800805080009404000cc00801210)]),
  (90954793820961, [(3,0x218808005100081210)]),
  (63568293671458, [(10,0x1062000818400106080021810800602020150002051000414041104880401210)]),
  (91571040199718, [(4,0x806100003480000d080041300)]),
  (30383475788586, [(3,0x38201005020801210)]),
  (22736380384174, [(5,0x80188000161008018208005021001300)]),
  (46373100716985, [(3,0x1018102005200003300)]),
  (88176753064380, [(4,0x8006040003420000d020005300)]),
  (74389425853376, [(5,0x2181020060200114108005010201300)]),
  (94182603789775, [(3,0x201810000d102001300)]),
  (33097895938905, [(3,0x9808000d100401300)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 3074]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 3074] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_3074


namespace E19OutsideThreePart52_704_2564_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (108044475705859, [(9,0x38800806008041500010520080144001050802014021004c00401220)]),
  (22069190633478, [(8,0x106400401880100608040180208052008014400105080003210)]),
  (39125182847752, [(4,0x460200095000205010801220)]),
  (111277260186506, [(10,0x10062001018400026020401802002520004142001050200213000044880011210)]),
  (5296791168141, [(5,0x20184008060204015000205200101220)]),
  (56976393089301, [(9,0x100190000261000218080405200003420000d0200034021004880401210)]),
  (2975280603160, [(8,0x400608010180800152004014400085020081402000cc00801210)]),
  (102563831684383, [(3,0x118400805008041300)]),
  (82774948237862, [(4,0x864008018080885100041220)]),
  (21329918073131, [(5,0x584020060808018080215400011210)]),
  (75907792413748, [(6,0x8610000982000160081014044004c00401210)]),
  (70620579401783, [(6,0x20620080180820060080054040804c00009220)]),
  (96839206538180, [(3,0x118400805010401220)]),
  (40206606579018, [(6,0xe400005802000d4010014040104880201210)]),
  (48007622666574, [(3,0x118800205010003210)]),
  (68344130842203, [(3,0x4018800025400003210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inl 24, .inr (ends [(6,0x1900)] []), .inl 24, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_3088


namespace E19OutsideThreePart52_704_2564_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (14424111655681, [(8,0x406080101810000e02040180202051000034080025010021300)]),
  (72997542570499, [(8,0x8006400081808010540080144001050800214101004c00401220)]),
  (5534555056389, [(7,0x1001810008510020142008050102014020104c00041220)]),
  (76006186699658, [(8,0x406100401820002602002150002050400414080044880011210)]),
  (71890466701580, [(3,0x118022005400081220)]),
  (40434517877901, [(9,0x10018404006081201802100540008142008050400093000404880009210)]),
  (111749630649230, [(5,0x1018401006008009404000cc00003220)]),
  (6368263684883, [(5,0x4190000260400418028005020021220)]),
  (49787666490388, [(9,0x201900000e102001808001600800344000850201014040804c01001220)]),
  (100955859955989, [(5,0x984000860200034024004c00401220)]),
  (64684567978008, [(3,0x10018200085008003300)]),
  (10113197344160, [(3,0x10019000205008003220)]),
  (10254909753636, [(3,0x118100085400005220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_3200


namespace E19OutsideThreePart52_704_2564_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_4640


namespace E19OutsideThreePart52_704_2564_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_5124


namespace E19OutsideThreePart52_704_2564_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_5128


namespace E19OutsideThreePart52_704_2564_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_5184


namespace E19OutsideThreePart52_704_2564_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_6146


namespace E19OutsideThreePart52_704_2564_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_6176


namespace E19OutsideThreePart52_704_2564_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 2564, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 2564, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_2564_6400


namespace E19OutsideThreePart52_704_3074_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3074, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3074, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3074_5136


namespace E19OutsideThreePart52_704_3074_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3074, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3074, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3074_5248


namespace E19OutsideThreePart52_704_3074_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3074, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3074, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3074_6152


namespace E19OutsideThreePart52_704_3074_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3074, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3074, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3074_6208


namespace E19OutsideThreePart52_704_3074_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3074, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3074, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3074_6656


namespace E19OutsideThreePart52_704_3104_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3104, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3104, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3104_5248


namespace E19OutsideThreePart52_704_3104_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3104, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3104, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3104_6208


namespace E19OutsideThreePart52_704_3104_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3104, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3104, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3104_6656


namespace E19OutsideThreePart52_704_3328_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3328, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3328, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3328_6176


namespace E19OutsideThreePart52_704_3328_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 704, 3328, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 704, 3328, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_704_3328_6656

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 704, 1344, 2060], [52, 704, 1344, 2562], [52, 704, 1344, 2816], [52, 704, 1344, 6146], [52, 704, 1344, 6176], [52, 704, 1344, 6400], [52, 704, 2060, 2128], [52, 704, 2060, 2306], [52, 704, 2060, 2592], [52, 704, 2060, 2816], [52, 704, 2060, 3136], [52, 704, 2060, 3200], [52, 704, 2060, 3328], [52, 704, 2060, 4114], [52, 704, 2060, 4164], [52, 704, 2060, 4360], [52, 704, 2060, 4610], [52, 704, 2060, 4612], [52, 704, 2060, 4864], [52, 704, 2060, 5124], [52, 704, 2060, 5136], [52, 704, 2060, 5248], [52, 704, 2060, 6146], [52, 704, 2060, 6208], [52, 704, 2060, 6656], [52, 704, 2114, 2192], [52, 704, 2114, 2312], [52, 704, 2114, 2576], [52, 704, 2114, 2592], [52, 704, 2114, 3080], [52, 704, 2114, 3088], [52, 704, 2114, 4164], [52, 704, 2114, 4240], [52, 704, 2114, 4356], [52, 704, 2114, 4360], [52, 704, 2114, 4610], [52, 704, 2114, 4624], [52, 704, 2114, 5128], [52, 704, 2114, 5184], [52, 704, 2114, 5248], [52, 704, 2114, 6152], [52, 704, 2114, 6272], [52, 704, 2114, 7168], [52, 704, 2308, 2562], [52, 704, 2308, 3080], [52, 704, 2308, 3088], [52, 704, 2308, 4384], [52, 704, 2308, 4610], [52, 704, 2308, 4640], [52, 704, 2308, 5128], [52, 704, 2308, 5184], [52, 704, 2308, 6160], [52, 704, 2308, 6272], [52, 704, 2564, 3074], [52, 704, 2564, 3088], [52, 704, 2564, 3200], [52, 704, 2564, 4640], [52, 704, 2564, 5124], [52, 704, 2564, 5128], [52, 704, 2564, 5184], [52, 704, 2564, 6146], [52, 704, 2564, 6176], [52, 704, 2564, 6400], [52, 704, 3074, 5136], [52, 704, 3074, 5248], [52, 704, 3074, 6152], [52, 704, 3074, 6208], [52, 704, 3074, 6656], [52, 704, 3104, 5248], [52, 704, 3104, 6208], [52, 704, 3104, 6656], [52, 704, 3328, 6176], [52, 704, 3328, 6656]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_704_1344_2060.close
  · exact E19OutsideThreePart52_704_1344_2562.close
  · exact E19OutsideThreePart52_704_1344_2816.close
  · exact E19OutsideThreePart52_704_1344_6146.close
  · exact E19OutsideThreePart52_704_1344_6176.close
  · exact E19OutsideThreePart52_704_1344_6400.close
  · exact E19OutsideThreePart52_704_2060_2128.close
  · exact E19OutsideThreePart52_704_2060_2306.close
  · exact E19OutsideThreePart52_704_2060_2592.close
  · exact E19OutsideThreePart52_704_2060_2816.close
  · exact E19OutsideThreePart52_704_2060_3136.close
  · exact E19OutsideThreePart52_704_2060_3200.close
  · exact E19OutsideThreePart52_704_2060_3328.close
  · exact E19OutsideThreePart52_704_2060_4114.close
  · exact E19OutsideThreePart52_704_2060_4164.close
  · exact E19OutsideThreePart52_704_2060_4360.close
  · exact E19OutsideThreePart52_704_2060_4610.close
  · exact E19OutsideThreePart52_704_2060_4612.close
  · exact E19OutsideThreePart52_704_2060_4864.close
  · exact E19OutsideThreePart52_704_2060_5124.close
  · exact E19OutsideThreePart52_704_2060_5136.close
  · exact E19OutsideThreePart52_704_2060_5248.close
  · exact E19OutsideThreePart52_704_2060_6146.close
  · exact E19OutsideThreePart52_704_2060_6208.close
  · exact E19OutsideThreePart52_704_2060_6656.close
  · exact E19OutsideThreePart52_704_2114_2192.close
  · exact E19OutsideThreePart52_704_2114_2312.close
  · exact E19OutsideThreePart52_704_2114_2576.close
  · exact E19OutsideThreePart52_704_2114_2592.close
  · exact E19OutsideThreePart52_704_2114_3080.close
  · exact E19OutsideThreePart52_704_2114_3088.close
  · exact E19OutsideThreePart52_704_2114_4164.close
  · exact E19OutsideThreePart52_704_2114_4240.close
  · exact E19OutsideThreePart52_704_2114_4356.close
  · exact E19OutsideThreePart52_704_2114_4360.close
  · exact E19OutsideThreePart52_704_2114_4610.close
  · exact E19OutsideThreePart52_704_2114_4624.close
  · exact E19OutsideThreePart52_704_2114_5128.close
  · exact E19OutsideThreePart52_704_2114_5184.close
  · exact E19OutsideThreePart52_704_2114_5248.close
  · exact E19OutsideThreePart52_704_2114_6152.close
  · exact E19OutsideThreePart52_704_2114_6272.close
  · exact E19OutsideThreePart52_704_2114_7168.close
  · exact E19OutsideThreePart52_704_2308_2562.close
  · exact E19OutsideThreePart52_704_2308_3080.close
  · exact E19OutsideThreePart52_704_2308_3088.close
  · exact E19OutsideThreePart52_704_2308_4384.close
  · exact E19OutsideThreePart52_704_2308_4610.close
  · exact E19OutsideThreePart52_704_2308_4640.close
  · exact E19OutsideThreePart52_704_2308_5128.close
  · exact E19OutsideThreePart52_704_2308_5184.close
  · exact E19OutsideThreePart52_704_2308_6160.close
  · exact E19OutsideThreePart52_704_2308_6272.close
  · exact E19OutsideThreePart52_704_2564_3074.close
  · exact E19OutsideThreePart52_704_2564_3088.close
  · exact E19OutsideThreePart52_704_2564_3200.close
  · exact E19OutsideThreePart52_704_2564_4640.close
  · exact E19OutsideThreePart52_704_2564_5124.close
  · exact E19OutsideThreePart52_704_2564_5128.close
  · exact E19OutsideThreePart52_704_2564_5184.close
  · exact E19OutsideThreePart52_704_2564_6146.close
  · exact E19OutsideThreePart52_704_2564_6176.close
  · exact E19OutsideThreePart52_704_2564_6400.close
  · exact E19OutsideThreePart52_704_3074_5136.close
  · exact E19OutsideThreePart52_704_3074_5248.close
  · exact E19OutsideThreePart52_704_3074_6152.close
  · exact E19OutsideThreePart52_704_3074_6208.close
  · exact E19OutsideThreePart52_704_3074_6656.close
  · exact E19OutsideThreePart52_704_3104_5248.close
  · exact E19OutsideThreePart52_704_3104_6208.close
  · exact E19OutsideThreePart52_704_3104_6656.close
  · exact E19OutsideThreePart52_704_3328_6176.close
  · exact E19OutsideThreePart52_704_3328_6656.close

/-! Erdős 19 degree-five star branch. -/
