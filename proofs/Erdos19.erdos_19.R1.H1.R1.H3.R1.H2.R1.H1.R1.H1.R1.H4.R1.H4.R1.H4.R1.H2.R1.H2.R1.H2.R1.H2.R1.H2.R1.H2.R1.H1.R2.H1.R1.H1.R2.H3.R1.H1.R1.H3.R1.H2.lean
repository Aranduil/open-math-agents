import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2060_2192_2336

private def tables : List (Nat × List (Nat × Nat)) := [
  (18297174633987, [(19,0x3c001006800041500010520000944001050800414101004880481208080480a0011400014410801102200421000904800241100210128002900080a02)]),
  (30445365367429, [(16,0x807000009a000086100081480080508020141008050202014020104c00003204001450100111000841400210482004048020a02)]),
  (94731430306950, [(22,0xe8000098020085400021480008508002141000250082012800104901001210000c82000320201044420011080014410041102080421100105020041200090420024049000a40)]),
  (2032506772232, [(18,0x20700000584000254008014400205010003280400484080120440048088011100024420021102010414000504800141080210128002900040a02)]),
  (29275918477577, [(16,0x407000801802080502000330001049000412200104821001204000c5028011102004420801104000c4088010c02004048400a40)]),
  (1145632840590, [(11,0x1018400015200005410000c840081208800450002111000244120011020024110021012)]),
  (46308423608335, [(23,0x1001c0008061000058024005400201440400508100141040050200254044005008101280001490040121000848102011400014440081104002440820105008041200090422003100080a02)]),
  (11363076377232, [(18,0x261000118026005202001420001502002130004048400212080084810801202010450004111001044100090c004041400090420404049000a40)]),
  (97034606793617, [(17,0x801a00008600840142004050400114040804a0004120880044200050c0004421008105040041100210420024048008c400102900004a02)]),
  (49140400816274, [(23,0x201a00400610200180202050800034101005020041404100500804128008049002012200804840201204080480800311000444200051044004121001044010410a0010120023101008a02)]),
  (55566564831253, [(20,0x87000401a00002610002180204052000034101004c004012201004840081208100480a00111000444200810c004042100090480024108400c40000a900100a02)]),
  (55167979397144, [(15,0x3a000015200021408000cc00003240000c840003204100450001111000444084010c000142102010120012900810a02)]),
  (31499342846233, [(20,0x200700020184000854000414800105020005280200488000520400148080211102004421001104000c4082010c0400421010105008041100030120202900040a02)]),
  (55801427335327, [(17,0x801c000046102001802010540080141020050108014020014c00021220000c821001202400450100110800443000090841004140020a40)]),
  (62696055978785, [(11,0x41c000016800021402020484000520800244120010c008042122010440a02900200a02)]),
  (88661598443554, [(6,0xd04004140410048804012040404300002a40)]),
  (28763954896035, [(6,0x105400401404000cc000032208004108004a02)]),
  (74297175033892, [(10,0x86008021500000d10000522020048401012040204422001084000c110801012)]),
  (39670790620453, [(3,0x81c000084902001084)]),
  (81469311787686, [(5,0x100180200851000613000804112000a02)]),
  (68487822743848, [(5,0x80180202051000053000404820002a40)]),
  (38882686804273, [(3,0x20014021004880002a40)]),
  (19482648822322, [(3,0x10012802004500041012)]),
  (64448819667764, [(3,0x8150010048400210c0)]),
  (47555415223480, [(3,0x4014040084808011140)]),
  (46218437468226, [(6,0xf0002013000104a002011400044110010a40)]),
  (83946366350666, [(3,0x2013000084110008a40)]),
  (57742482576346, [(4,0x851004014024084810008a40)]),
  (61900296160736, [(5,0x2001440000c8200212020104440200a40)]),
  (75477073115501, [(3,0x414400044882001110)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(21,0x1919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(19,0x1919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inr [.inl 24, .inl 24, .inr (ends [(13,0x2000002020202000000000019)] []), .inr (ends [(12,0x20002020202000000000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(6,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(12,0x20002020202000000000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(6,0x20202)] []), .inr (ends [(6,0x2020202)] []), .inr (ends [(6,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(13,0x2000002020202000000000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(13,0x2000002020202000000000000)] []), .inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(10,0x2000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(6,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(7,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 2336]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 2336] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_2336


namespace E19OutsideThreePart52_2060_2192_4114

private def tables : List (Nat × List (Nat × Nat)) := [
  (89784594215173, [(12,0x807001001900100610008148008050802014081004c00041220400482000320400145000810c0)]),
  (23649738337414, [(3,0x414204004812001108)]),
  (37216878861064, [(8,0x2070000058400106080009500000ca008012040404480009108)]),
  (92532195762441, [(7,0x101c0004060802014080104a01001204000c502001120)]),
  (36330004929422, [(9,0x3a0080064011018400015200003220020482200112004044104010c0)]),
  (64139634510480, [(13,0x419000026100011820200520001144080050800213000044a00021208008481004114001444100090c0)]),
  (17917010530833, [(7,0x1001900040520020124008048120011208004420021104)]),
  (110713028757650, [(11,0x41a0001060800035000804a0100124001048802012040044480011108000c4100030c0)]),
  (35516582658966, [(7,0x101c0002060802014802004a000112400014880041104)]),
  (2626425198873, [(10,0x200700030184000854000414802004880101208001481001110800844102010c0)]),
  (40801082379291, [(10,0x8070004019008006080011440200490000922000248104011200404420401104)]),
  (53902647300513, [(3,0x41c000014820009120)]),
  (35891516381218, [(3,0x20018200805400401208)]),
  (83644811707685, [(4,0x1060802014400044820005120)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 24,
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x2000002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(6,0x20002020000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4114]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4114] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4114


namespace E19OutsideThreePart52_2060_2192_4162

private def tables : List (Nat × List (Nat × Nat)) := [
  (18701936012422, [(9,0x4190020060800414200804a00003220000c8428011080014410201084)]),
  (10828599794440, [(11,0xa1c000406080009500000ca01001210008482080120404844808211100024420021104)]),
  (97902655562638, [(9,0x20019000015200005420001504000321002048220011200084440101104)]),
  (19920144541711, [(13,0x1001c00080640020182040054012014204805041201408100484002120402044800051100804420201084)]),
  (20159169399440, [(8,0x106400011820200520010121000848200212040104440041104)]),
  (99717877630482, [(10,0x10070004014800804880201210010482020120400444800031100044422001104)]),
  (55566643996693, [(9,0x21c000026400041500040520000341010048804012084004480101084)]),
  (55168012951576, [(7,0x3a00400608000330000444800111101004420005084)]),
  (106678668573089, [(4,0x1050800052080084440221084)]),
  (107928789474467, [(3,0x401c000014c00201084)]),
  (63982549706791, [(3,0x118201004820005084)]),
  (13321570915124, [(3,0x98200205040101208)]),
  (1385868300471, [(3,0x92200014440021084)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x2000002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(6,0x20002020000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(4,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4162]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4162] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4162


namespace E19OutsideThreePart52_2060_2192_4176

private def tables : List (Nat × List (Nat × Nat)) := [
  (37008074879237, [(12,0x807001001900400608100180202052002014200805020041280000c8100412024004481001102)]),
  (97866773212294, [(9,0x4190020060800414200804a00003220000c80a8011080014410201084)]),
  (45841167949064, [(15,0x201c000406080005802002540008148002050800032804004881001208200481100120204044800091080014410021102)]),
  (72696702674959, [(3,0x58020404a00081104)]),
  (64139633461904, [(9,0x419000026008801480800508000540800848800212082004808041104)]),
  (90352382943256, [(8,0xe801001820100600800330000444804011080044408005084)]),
  (72857730324761, [(8,0x2007000021500010508080122004048200052020404409001084)]),
  (28632412995866, [(7,0x201c00002640000382000148804012080104409001084)]),
  (44848670677026, [(7,0x1021802100488008120810048082011200084420181084)]),
  (92443052213541, [(7,0x5900010608008140802050100212020014482001084)]),
  (4525479990068, [(3,0x9c004004c00021084)]),
  (108659216784324, [(3,0x34040024808041108)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x2000002020000)] []), .inr (ends [(8,0x200000002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4176


namespace E19OutsideThreePart52_2060_2192_4288

private def tables : List (Nat × List (Nat × Nat)) := [
  (98044241122048, [(13,0x401c000206400801820000e0080415001005080401410080488020121008048202012020044440009108)]),
  (54600216490245, [(10,0x80700002182008050802014100805020041220000c8100612024004440821104)]),
  (71478489951366, [(4,0x2006080041420000c840005104)]),
  (90848544467209, [(11,0x101c0012060800058020015080201408010488004120802048104011200014410003102)]),
  (20159169399440, [(12,0x10640001180280050800054081005010101210008482002120420048080411101004420041104)]),
  (55566643998741, [(11,0x21c000086008101420000d040109404102484040120810048090011200024420009102)]),
  (81556289921048, [(3,0x1001820000c840005102)]),
  (77120527341849, [(6,0x200700004140800148100052020204480011108)]),
  (53483702425634, [(8,0x8006081001802000d04004140401048804012081004808201104)]),
  (90336602381475, [(5,0x10182080060080415000804810005108)]),
  (3928430838564, [(3,0x218020025040101204)]),
  (63982549707943, [(3,0x9c008004840801104)]),
  (39709849981748, [(4,0x264000814100804811001108)]),
  (71203042310588, [(3,0x8014100044811001120)]),
  (22185747989695, [(3,0x114101004810021102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(4,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4288]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4288] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4288


namespace E19OutsideThreePart52_2060_2192_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (37216853695240, [(6,0x1610010182020051000094084004840801204)]),
  (4571265540361, [(4,0x4061001018200085041001204)]),
  (106698679374734, [(5,0x1018400015080005410000c840081208)]),
  (55104491497487, [(6,0x80610000948040050801012100404820021204)]),
  (46534563564944, [(6,0x4608080148040050401012100084820021204)]),
  (28779731787800, [(3,0x10018200015200003240)]),
  (35893783135145, [(3,0x1018400205200011220)]),
  (74067058893105, [(3,0x58202005100401208)]),
  (31200258335570, [(3,0x21820000d100081204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4354


namespace E19OutsideThreePart52_2060_2192_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (98580687237381, [(6,0x1600808148008050802014080104880003204)]),
  (46012946717448, [(7,0x5840040608080144000250200814042004811001202)]),
  (36330004929422, [(6,0x4061020018208006008005480000c880081208)]),
  (11124017965071, [(5,0x20184010060802014404005080021204)]),
  (46547398134416, [(8,0x26100011802200520200142004049000212080084810101202)]),
  (6809180209298, [(5,0x4182010052010012400804810201202)]),
  (79497047770006, [(4,0x1060080214400014880081204)]),
  (74056321311025, [(4,0x160800058022005100401208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4368


namespace E19OutsideThreePart52_2060_2192_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (63605132761864, [(8,0x16100009802200510000940802050110012102004811001202)]),
  (106698749107086, [(5,0x1018400015200005410000c840081208)]),
  (90288855164943, [(6,0x80610000580208051000814104005020021204)]),
  (31548183314578, [(5,0x200180202052010012400804840201204)]),
  (55566564831253, [(7,0x98400086008005480000d0404012084004810401202)]),
  (35893781693225, [(3,0x118020205100201208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4384


namespace E19OutsideThreePart52_2060_2192_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4610


namespace E19OutsideThreePart52_2060_2192_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4612


namespace E19OutsideThreePart52_2060_2192_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4616


namespace E19OutsideThreePart52_2060_2192_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4624


namespace E19OutsideThreePart52_2060_2192_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4640


namespace E19OutsideThreePart52_2060_2192_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_4864


namespace E19OutsideThreePart52_2060_2192_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_6176


namespace E19OutsideThreePart52_2060_2192_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2192, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2192, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2192_6400


namespace E19OutsideThreePart52_2060_2336_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (52895679649024, [(18,0x100700008148010050804014104005008041240080488020121008048210012040044440009108020424000508401041200410440044048004c10)]),
  (110587364780547, [(17,0x3c00000e2000218100105400041480002510004142001050404012802004880081208002450200110880044108011022004241000c80)]),
  (38141946767621, [(16,0x807000081480080508020141008050202014020104a00041208000c810005140400444001110800144080210500084120801012)]),
  (29212423669895, [(22,0x87000005810100540040144008050804014082084c0004124040048810012100204820005110200442080110420044080410c0000c21008104801041080210120083200080c10)]),
  (44191905750280, [(20,0x807000005840002540008148020051000814200205008003280400484100120810048108011100024420009102010414000504800141080210121023200024c10)]),
  (21029581283977, [(20,0x40700000584020060400094800025080009408000cc000412400104840041204000c5028011102004420801104000c4088010c08004240005042200404a000c80)]),
  (53129487515916, [(16,0x8620008150020050802012400804880201208080481100111000244100030c040042400410840044048004c800803100004c10)]),
  (22188825566094, [(17,0x11880040610001181000151000054200015010003300000c8800812088004500021110002441200110200842400210128003201000c10)]),
  (58938848673935, [(19,0x41880100604100141040050200254044005008101280001490040121000848102011400014440081104002440840109008041200090420083200840c40)]),
  (67910433540497, [(16,0x26040101480100508100141004050200114040014a0004120880044200050c0020414100104400841080090120023100080c10)]),
  (17987367383186, [(15,0x841810100520044140410050082013000804a002012400104880041208004442000510441041080030120203200004c10)]),
  (64912497488149, [(21,0x21c0000862000098408006040101480000d080081410000d0200034021004c004012201004840481208080481000914000444200810c004042401010844003200400c40)]),
  (29879211958296, [(18,0x16200401840200604000548008050800214100085020003300200484000320410045004010c0001421060104802041082010122003200002c10)]),
  (49209682387225, [(19,0x801c000406040021500010520004142001050200213000014a0008122000148100211100044420021104000c4082010c004041400030120083200010c40)]),
  (50353030695323, [(20,0x162020018104045100201420080502000340408050080093000014a010012400024880009204004444010110800143000050904004120020c800043100002c10)]),
  (5227809491742, [(13,0x1001880005604002150000250204012804004880005210040482002110220042400810440104108004c80)]),
  (74565198134049, [(18,0x10700002188020052000414200205040021402000c88008121000148200211100804410009102200424020108404041202010448004108080c40)]),
  (10759451990947, [(6,0x2006200041500000cc000051088104108002c40)]),
  (55609773383716, [(19,0x21880000e1000218100085400003440002508000941010050200094020404a000052202004840201204000c5000811080804410801050000c110004c10)]),
  (46267860386853, [(3,0x212408004210400c40)]),
  (32094892950569, [(21,0x98800406101001810020540008148000450800854020804c0010124008048400211080084410021102040430000908404041401010488004110004c800023100200c10)]),
  (71026815673007, [(10,0x80061004015002005011001210100444020110840042401010840804120020c10)]),
  (82515403092656, [(6,0x20502040109000442101010500404108040c10)]),
  (100125508281907, [(11,0x2001c0010062020014040084a00003208200444040110408042100090500804110040c40)]),
  (38610296419380, [(10,0x2700008141002050201014044004c0040121000144080210c00084110004c40)]),
  (46190833242295, [(7,0x54040044c0000922000444080030500403200200c10)]),
  (10618688093368, [(4,0x449000411400204048100c40)]),
  (98597498044991, [(4,0x4504000522000844100090c0)]),
  (54666977809472, [(6,0x40061000114100804c000031020084240011044)]),
  (76429757029316, [(6,0x461002014041004a000212200804212001050)]),
  (26473052461256, [(4,0x40050200091100204110080c80)]),
  (62471998321355, [(3,0x8014100044110008c80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(21,0x191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919191919)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_2562


namespace E19OutsideThreePart52_2060_2336_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (81021222657024, [(19,0x801c002006200003802020520040142040050082013000204a0004124040048100032020404440101108040441000310202042400050840104120041044)]),
  (27642956360835, [(19,0x3c00000e200041500010520000944001050800414101004c0080122002048202012028004502001108800441280110200842400090480024110021012)]),
  (54600222126341, [(22,0x8070008018800086100081480080508020141008050202014022004c00801280010488000320401048080051404004440801104020430080108400841400210486004048020c80)]),
  (36457339233414, [(19,0x801840008540002148000850800094020804a000412400204880003208000c8088011400014420005104400424020108440041408010480024108041012)]),
  (49210672368263, [(16,0x8700010180210051000054101005020021300400488008120840048080411402004410801102000c2100810480084048020c80)]),
  (91397921755401, [(17,0x9c0004061008015002005080201408000cc00041280010482004120401048080031408004440801108000c4088010c08004242000c80)]),
  (67897548657553, [(17,0x5880008600840142040050400114048004c00201280010482200111080044200050c0004421008105040041100210420024048008c40)]),
  (44306926776466, [(18,0x4006100401480020508040141001050104014020044c0020128008049002012020084420005104400412100104441041080030124203200008c40)]),
  (20932032377109, [(20,0x870000218800086008101480000d080081410000d0200034021004c001012801004880481208100480800914000444200810c004042401010844003200400c40)]),
  (21083118936088, [(17,0x588000152002014200085040021408000cc00003240000c81040114000444084010c0001421020104802041082010122003200002c40)]),
  (98835881990425, [(19,0x801c0008061000215000105200041420010502000528002048800052040014808021108008441000310208043020010900404140201048000c048120c80)]),
  (48970017942554, [(15,0x3880004610004150008050402014044004a000052201004820009110010442010110240042104010502004110009012)]),
  (99016356180253, [(21,0x109c00000e00810150004050401014080044c0040122080048200092044004500009110004442001110440043000090504004121001044000c1080030121003200018c40)]),
  (21235530602655, [(14,0x4610200180201054008014020014c00021220000c821001202400444004110204042400090841004141000c40)]),
  (74221600717601, [(13,0x41c00008620080148000850080052080044808021110080441000910208042102010448004108080c40)]),
  (29842054879266, [(18,0x410600820150001050102013000104a004012201004810401202008444000910808044081010c0008424010108400841400810440023200100c40)]),
  (19426695994531, [(16,0x10070001018800105400801480100501004128040049000032200804810003202001444080108440041420410424003200002c40)]),
  (2837509169188, [(15,0x21802000d1004014080025008101280001488010120402044202011040204408021090000c1108010121003200400c40)]),
  (11083488298021, [(14,0x207000081408020501000328000849000112080804810201110001440800309020041204010420103200200c40)]),
  (30634128480552, [(7,0x5880100600a00148002051000212040024410003050)]),
  (106211590218415, [(5,0x9880000e0081014040084880201048)]),
  (2598828287025, [(10,0x1620000580220051000114081004a0002124010048804012020804440100c80)]),
  (73775341151284, [(11,0x9c0004062000098020205040081408020501002124004045010011040404048004c40)]),
  (55261803843767, [(6,0x200620000384001050200054048004240003044)]),
  (64605972543932, [(5,0x340448045002010900804048020c80)]),
  (72209218978367, [(5,0x200140400148804012081004808021140)]),
  (90748658393154, [(7,0x10188000861000814040104a002011400104212000c80)]),
  (44908247354703, [(5,0x544000248104011100104422001084)]),
  (24053062222161, [(3,0x33000204242001042)]),
  (70945212044250, [(3,0x214400104820081110)]),
  (80275408817760, [(6,0x80600802150080051020012400024240009012)]),
  (12352905392490, [(3,0x814082004808003044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inr (ends [(19,0x191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x191919191919)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_2576


namespace E19OutsideThreePart52_2060_2336_2624

private def tables : List (Nat × List (Nat × Nat)) := [
  (11631318280707, [(16,0xf000003880008604004148000251000414101004c00401280100488008120808048080091408004422001104a004408801090)]),
  (15140886484996, [(21,0x1188010460400818020445400003440800508200140880050120014020404c000112204004841001208400481080110804044100110c010442400110502044120005012)]),
  (49522604518534, [(19,0x21c00100604002150000852000414200025008201280000c881001210000c8100032020014500041110810442104109008042110010502004120009042)]),
  (105768847154440, [(22,0x807000041810002540008148020051000814200205008009300000ca01001220400484100120810048110012020024440009108002441002110201041400050480014108400c80)]),
  (100194418469129, [(17,0x9c00200604080180208050200033000104a000412200104840041208000c50280111020044100031022004302001090200404a000c80)]),
  (3339843252501, [(21,0x21c0000862020018100086008101480000d080081410000d0200034021004c0010128010048804012101204820041202002450001110802043001010840104049000c80)]),
  (12287025913880, [(17,0x100188020060400054800805080021410008502000330020048400032041004500011102100430000508408041200810420804048800c80)]),
  (53060122122521, [(13,0x801c0000854000414080014a00801220001481000520208043020010840804140003042000c048120c80)]),
  (75357361155098, [(18,0xe200101802010540020141008050101014020104c0100128000148804012080024440041108040440900108410041408010440024048100c80)]),
  (2287395275813, [(16,0x2070002418100205100081420010504008140802050100112080804810021202001440800309080042108010481004108040c80)]),
  (2598826157233, [(5,0x580220051008012800084120100c80)]),
  (100297329948083, [(18,0x1006200005802800520200944080050820014088005010003208002450080111030044100090c0008421040104800241100090420404048008c80)]),
  (6980886546485, [(17,0x21802000d40000341000150200034040804a0001122020048408012080404810801202002450008110402044080090c08004112001042)]),
  (11006461153463, [(16,0x206200401802400520100142001050200054040024880041208080481000511000444204011028004240003050000c108100c80)]),
  (55595585612984, [(17,0x801c00400620080140810450100113000044a000052200084808011140040444020110808044100110c044042400410500104120100c80)]),
  (110695604683705, [(6,0xcc00009204000c4408010c00024240011042)]),
  (55603721091516, [(17,0xa0181008060080034202005040003408000d01010128000448102011400014420201104080430010109048041202010440804108020c80)]),
  (30939017490878, [(18,0x106200005810000d100003420000d0420014020024c000092200084840009208800480808111002044201010c001042100050481004110008c80)]),
  (54617032409663, [(5,0x380208054020014020024241000c80)]),
  (19448204072384, [(14,0x162000218100805400005480002508020130000448200032020804420201104000c4080210900444110003042)]),
  (6370244547524, [(13,0x118020045200003408000d0100113000084880401210010482000509008042120010500844110010c80)]),
  (75461188673733, [(4,0x106008005440000ca00201012)]),
  (92124448766667, [(9,0x41c001004c00101208080480840111008044200051028004240011044)]),
  (23754734441808, [(7,0x21c0000850100053000104a000052202004110041042)]),
  (91639616508012, [(3,0x4014020044240081044)]),
  (32213471187963, [(3,0x5c000404840041044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(17,0x191919191919)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 2624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 2624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_2624


namespace E19OutsideThreePart52_2060_2336_4164

private def tables : List (Nat × List (Nat × Nat)) := [
  (18831830953091, [(16,0xf000401a00000e2000058020105400041480010508004141000150204013002004880081208080480a001108a004408021090)]),
  (101226961298318, [(6,0x46200005408000c8800812080024808021110)]),
  (57765621571861, [(11,0x21c0000862020018100405200003420000d02000921010048202012028004440011108)]),
  (72335935346969, [(11,0x801c00040604002150001052000414200014a0080122040048400052020084420003102)]),
  (92953840067610, [(8,0x807000011810010540001128000148804012080024440041102)]),
  (99557572391197, [(6,0x28060081015000804a004012200024440011108)]),
  (3028635207716, [(3,0x218020404840081108)]),
  (72673209328294, [(4,0x4006008003480000d080021210)]),
  (73737223976371, [(5,0x58028005200009220000c820801110)]),
  (37064141739060, [(3,0x98801004840005102)]),
  (17984609340725, [(3,0x218020205400801210)]),
  (39963753854282, [(3,0x81880000d400101210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x20002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4164]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4164] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4164


namespace E19OutsideThreePart52_2060_2336_4168

private def tables : List (Nat × List (Nat × Nat)) := [
  (44202482867200, [(12,0x1007000801880006604010150000250804014100804c0020121040048100111100204240005084)]),
  (18846863338627, [(13,0x3c0010068000038800105400041480010508004141020048802812020204442001104a004408021090)]),
  (91433857986821, [(12,0x807000009a0000c60400a14800805080201410010488000320401848090011100044410011084)]),
  (26634074200840, [(14,0x20700004181000160080095000015040081404000ca01001220400484180120440048088011100014410021102)]),
  (73246458489615, [(10,0xe00900142040050420013000404a0040121000848100811040024408041090)]),
  (73859677069336, [(9,0x58802006040401802001520000330020048400032040044408005084)]),
  (75436859744537, [(5,0x215002004880005202000c409001084)]),
  (65513554524961, [(7,0x5a00008620080148002048402011040024408201084)]),
  (20105365927970, [(6,0x10600804140410048804012020204410021090)]),
  (81918586047268, [(3,0x218020014882001084)]),
  (90248321827877, [(3,0x118800205010021202)]),
  (72673209328294, [(3,0x1001802000d200081220)]),
  (88619404239535, [(3,0x38021004440101084)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x2000002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x20002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4168


namespace E19OutsideThreePart52_2060_2336_4288

private def tables : List (Nat × List (Nat × Nat)) := [
  (56194012681216, [(10,0x10070000038020505400401420100504020121001048200412040044440009108)]),
  (31422527056387, [(11,0x3c00008604000950001050800414102004880081208080480a0011088004412801102)]),
  (56249485897989, [(10,0x8070000218100805080201408010488000320401848090011100044420021104)]),
  (91398325446921, [(10,0x4070000058020015080201408010488004121002048120011100014410003102)]),
  (56116404465941, [(6,0x800604002180200250104012201004808011108)]),
  (82655765897240, [(4,0x2006040021410000c810005102)]),
  (72301575608601, [(3,0x1018100085400005204)]),
  (65028574157858, [(6,0x10600804140402048204012020084440201104)]),
  (2753757301540, [(5,0x2180280050800052200404840201104)]),
  (17976019399989, [(3,0x218020205400011220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(4,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4288]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4288] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4288


namespace E19OutsideThreePart52_2060_2336_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (110587364780547, [(8,0xe200021810010520000944001050800414102004880081202)]),
  (29345853745413, [(6,0x8610000580202052002014200805040003204)]),
  (17803626683656, [(8,0x16100051810020520080144000450810012106004811001202)]),
  (27712783941778, [(9,0x10018402106040021802100520000341001050102012400104880201202)]),
  (29728125399317, [(7,0x218800086008101480000d0800814101004841001204)]),
  (81077587215766, [(4,0x1060080034400014880081204)]),
  (101157916723872, [(3,0x98800045010005202)]),
  (55609773383716, [(3,0x21802000d100801210)]),
  (63877116239910, [(3,0x58800085100801204)]),
  (91321273076061, [(3,0x418800025100005210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4360


namespace E19OutsideThreePart52_2060_2336_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (99714597923077, [(7,0x21840001600808148008050802054080104820003204)]),
  (49675075855494, [(8,0x400620000584000852000214204005020003220000c810003202)]),
  (44191877438728, [(7,0x9802020520080144040049010012204004821001204)]),
  (6272307200146, [(3,0x118400105010201202)]),
  (63877116142246, [(7,0x5880808510000342010050100812200084822001202)]),
  (4248083405096, [(3,0x58800205100021204)]),
  (79857673673391, [(4,0x262000114084004810021202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4368


namespace E19OutsideThreePart52_2060_2336_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (18228455156227, [(8,0xe200021810010520004142001050404012200204820201202)]),
  (12269020786949, [(6,0x860400814800805080201408000c810041202)]),
  (3437353281801, [(6,0x201600800542008050200412100104821001204)]),
  (20932021891349, [(11,0x218800086008101480000d080081410000d02040122010048404812084004810401202)]),
  (37024846889535, [(3,0x2018108005010401202)]),
  (96874208058358, [(3,0x418800015010021202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4416


namespace E19OutsideThreePart52_2060_2336_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4672


namespace E19OutsideThreePart52_2060_2336_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_4736


namespace E19OutsideThreePart52_2060_2336_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_6146


namespace E19OutsideThreePart52_2060_2336_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_6208


namespace E19OutsideThreePart52_2060_2336_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2336, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2336, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2336_6656


namespace E19OutsideThreePart52_2060_2576_3136

private def tables : List (Nat × List (Nat × Nat)) := [
  (19827217476742, [(17,0x419000806200201480008508002140400850082012800104900081220000c820003202001450200110841042402010844004140801048)]),
  (19258677178514, [(17,0xc1820100520008142000150104014020804a0020124001048800412080804808003110004442000510400841210010444104108003012)]),
  (97897840554261, [(17,0x2188000860081014800205040003408000d00810128010049004012201204820401202002450108112000444200810c00404240101084)]),
  (71800466441110, [(20,0x40064010018804206080041802008504000340804050100814020804a000112400014880081204020450040111000443000810900804210021050000c120021012)]),
  (29987515799833, [(20,0x800620000380200854000414800105080041408200501000528020048800052040014808021140008448001110800844102010c04004210201050000c108003012)]),
  (96920504965279, [(18,0x80064020018020105400801420100504000340820050108014020014c00021220400480900112001044080110c004042400090841004140009044)]),
  (57179170487073, [(15,0x99000086200801480000d08000520800448080211100404420201104002440820108404041202010448004108011012)]),
  (61886804892194, [(20,0x460810418020805400003480000d020041404000d0082013001104a0001122010048082011200084440041108080441020110204042100210500024120081044)]),
  (6223966526627, [(17,0x1018800086080041500200520000940810050100053000024820201204000c808005120001444000510840043008010840024122041042)]),
  (79803323089700, [(21,0x819008006200021802008540000542000250400094020204c00101280000c900021220040481000314008044100030c00084242001084000c1400030480084110801012)]),
  (68278439028143, [(12,0x26200081820000e0084015004005040021220008482040112010044402011081004408201048)]),
  (45768425158067, [(13,0x401880001608000580280050820014088005010003208080481080111010044100090c04004140009044)]),
  (13302201623348, [(13,0x80182002050400814044004c000212400404820401204040450010112040044210011040084300101012)]),
  (63395935331257, [(17,0x1001900008608100180220052000094081004a00401220800482000920400148080111400024480003104000c4088090908004120019042)]),
  (30314953652668, [(11,0x59008006080801410000d020003404004481000510808042400810840804110201042)]),
  (59522024845758, [(16,0x40064000058802006080003420000d0420014020104a00009208020448008110800144101010c000142401010500404110101042)]),
  (99151564554815, [(16,0xe0800215000045042001404800500800522010048204012041004808021140004444002110400242402010482004108011012)]),
  (92397925900354, [(9,0x1019000106200003500010520000324010048804012080084140011044)]),
  (84744864061640, [(5,0x10140280048100091200044420003090)]),
  (50275897487694, [(8,0x1006200021820020508040128000848101211021004302001050)]),
  (48973687162464, [(12,0x28608020180200854004014804005012001240000c82004110200843000090901004212001050)]),
  (63261136239330, [(5,0x382040050800413000404240011042)]),
  (36848743914087, [(10,0x406200401480200508020141000250100053004004900005102000c108201012)]),
  (47400336132712, [(3,0x114100084810401102)]),
  (79392667683311, [(3,0x114104004a00201102)]),
  (92511627723006, [(5,0x1188002050200412400014410801102)]),
  (96921441343647, [(3,0x34080024810041102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(7,0x1919)] []), .inl 24, .inr (ends [(6,0x1b1b)] []), .inr (ends [(8,0x1b00)] []), .inr (ends [(6,0x1b00)] []), .inr (ends [(6,0x1b00)] []), .inr (ends [(3,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_3136


namespace E19OutsideThreePart52_2060_2576_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (37257777521795, [(15,0x201802010540000944040050800414021004c008012200204822001140800448280110220042400090480024110201012)]),
  (26573810570245, [(20,0x2006400009820008510080142008050400034042004c00801280010488001120820048100412020014440005104008430100109020042110010502004121801012)]),
  (24198958886022, [(16,0x10640004142080050201014040085008041240000c880003202200450000510800144102010c041042401010842004120009042)]),
  (82846611413768, [(18,0x1610010182000860080095002005100081404008500800328010048110012020404480801110002442002110201041400050480014108021012)]),
  (111096795618190, [(17,0x110184010060088014200015040009404000cc0000322002048204012028004502001120008444010110480044080210900024110021012)]),
  (90869631912592, [(18,0x261000118020105401001420400504000540840050100213000084a00005208200480804114001044100090c010042401010500024108101012)]),
  (55542565417106, [(17,0x20018024005100401410100502000540410050080113000804a002012400804808011120000c44000510440043000210484004110041042)]),
  (48400395480084, [(17,0x4018200056008005500000d10002140804050104012200094820009204400480820114000844200091040014240009084000c140005044)]),
  (10074354921749, [(19,0x1001900020610002180240054000034200205040003408000d00810128010048804812081004808009140020448001110802043001010900404210041012)]),
  (1431722263446, [(18,0x40064000118404206080041802100540010140402050082012800044900005220020481008114010044400110c00204240201084000c120021012)]),
  (65034447493401, [(14,0x80610002150001050800414080014a008012200014810005202008444001110808043010010840404140201044)]),
  (37974425867676, [(17,0x990040061000038020205080801410020500820124008248802012080014808801110012442004110404043001090904004141001044)]),
  (68449082154142, [(13,0x11900400608002150000250210012804004880101208100481002110200142410010840204110041042)]),
  (21995335269153, [(11,0x200184080051000414200085008009300001482002111000244082210840404122001042)]),
  (80969345570850, [(18,0x206102001820010600800341000250200414040804c000412800104880401204008444004110808044081010c000842401010840084140081044)]),
  (99132296420515, [(11,0x10182080060080214204004900009208080481000512000144208010844004140041042)]),
  (79803323089700, [(16,0x206400003440001508000941000250080813000404a000032400404810003140000c3000210908004210003050000c120801012)]),
  (12990870028841, [(6,0x20504020120800444801010c00024210101048)]),
  (4175332999724, [(11,0x80144000150200412400104820041204100448040910240043000090900404210801050)]),
  (94666449659311, [(8,0x206081001410004500802120820048104011201004408201048)]),
  (61972430987569, [(12,0x1608001142000450220014020804c00801280008490002114008044080210c00084140021048)]),
  (62958385238199, [(7,0x3840010502020122000444800051100204240003042)]),
  (39317205105084, [(14,0x16401001840800608000342020050400034084004900011204400450020112000144200810840804140201042)]),
  (39777934034111, [(7,0x3820800508200140210048100211040084408009090)]),
  (5060857367495, [(5,0x20182000250080031040104110401042)]),
  (66374931655259, [(3,0x418200024c00201042)]),
  (75505846584800, [(3,0x218208004901001104)]),
  (14369380940514, [(3,0x1014100014880011042)]),
  (73440858049128, [(3,0x114040084900401102)]),
  (79392667683311, [(3,0x114100204900201102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(7,0x191919)] []), .inl 24, .inr (ends [(6,0x1b1b)] []), .inr (ends [(6,0x1b1b)] []), .inr (ends [(8,0x1b00)] []), .inr (ends [(6,0x1b00)] []), .inr (ends [(3,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_3200


namespace E19OutsideThreePart52_2060_2576_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (70590626143232, [(16,0x2006200801820020520040142010050410014020404c000812804004810041140004444010110802042400050840104120041044)]),
  (19396619152515, [(20,0xe2002018020105200801440010508004141008050084013002004880081208080480a0011408004482001108800441280110200842400090480024110021012)]),
  (54599819604229, [(20,0x2006200201480080508020141000450202014022004c0008128001048808012040104808005140800448100111020044100810c002042408010842004120801012)]),
  (2372478772358, [(18,0x806200009802008520002142000250082012800104900081220000c8200032022004500005108001441100109008042110010502004120009042)]),
  (35400107760904, [(17,0x58400406080081480200510008142002050400814024004c010012081004811001202002448080111000244100410500014120005042)]),
  (49616479899913, [(16,0x406100101820200508200141008050200033000104a000412080104810041202000c50080112020044200031022004302001090)]),
  (11562100306066, [(17,0x818200405200081420100504040140811050104014020044c002012800804900201202004448000311000841210010440104108003012)]),
  (106984830141334, [(21,0x100188000461000058200106008201480000d02010140402050088013000804a000112400014880081204020450040111000244100110c00204240009084000c120021012)]),
  (82764073933081, [(15,0x20018800105080041408200501000528020048800052040014808021140008448001110800844102010c04004210201050)]),
  (1306916100255, [(20,0x4610200182080060090014400085081001410400502080140420050080053000084880003208400480900112001044080110c004042400090841004141001048)]),
  (94184896748707, [(16,0x406200021820400510004141010050100053000104a000092080804810003202001448000511000144210010c02004212041042)]),
  (44618279936804, [(17,0x21802001508000941010850200094020204c001012800084880101204000c50002110808044100030c00084240003050000c110003042)]),
  (81108642863400, [(18,0x16200081840200608080180280052000814400015081001300008488002120440044200091044004408003090000c1400810480014108003012)]),
  (30563595256364, [(15,0x10018800806008003408001500804128001049000412200104820041204100448040111010244080090900404210009044)]),
  (24297973917103, [(9,0x41880000e008101404008488040112008044204011020404210201048)]),
  (79564549956657, [(11,0x582000160088014400045080401280008490040122008044428011020084140021048)]),
  (19378939336115, [(7,0x58200016008401208000c4208011040024300201044)]),
  (92467038823220, [(10,0x4062000218400016008081410020501000540200849010011084004410201084)]),
  (3584757338295, [(14,0x20062008018204005200041408001501000524000248800111200014440011108100440a001090000c110003042)]),
  (37007656264633, [(3,0x94082004210011042)]),
  (48113298127292, [(3,0x34044004500201090)]),
  (28778509681215, [(3,0x20014041004820021140)]),
  (5536507240514, [(5,0x54100205010041280000c900009102)]),
  (99611039804751, [(3,0x54400084a00081012)]),
  (101787422173279, [(3,0x34400084a00005104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [(7,0x19191919)] []), .inl 24, .inr (ends [(6,0x1b1b)] []), .inr (ends [(6,0x1b1b)] []), .inr (ends [(6,0x1b1b)] []), .inr (ends [(8,0x1b00)] []), .inr (ends [(3,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_3328


namespace E19OutsideThreePart52_2060_2576_4114

private def tables : List (Nat × List (Nat × Nat)) := [
  (5200017466368, [(8,0x2006200811820020520001144010050802013000204a00041240)]),
  (36975920295043, [(6,0x800640000388001054000414800025100201220)]),
  (102428977934597, [(5,0x40184002052002014200204a00041220)]),
  (39346749854609, [(5,0x100190000251004014200804a00201240)]),
  (108508100020370, [(3,0x39001005201001240)]),
  (3725936826649, [(4,0x4061000215000014a00801220)]),
  (36988880459810, [(6,0x20610200182008054010014200804c00041280)]),
  (61668231077069, [(3,0x20018802005400009240)]),
  (47949102583888, [(3,0x38400085200005300)]),
  (22551048359520, [(3,0x818200085400201240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 24,
  .inr [.inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4114]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4114] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4114


namespace E19OutsideThreePart52_2060_2576_4162

private def tables : List (Nat × List (Nat × Nat)) := [
  (93690503670913, [(13,0x401900040608008148002050400094041004c00005280001488000520400844800031084004240009084)]),
  (46746472394898, [(15,0x401c0080062000818201005200081420100504040140810050100113000804a010012084004810011120000c440005104)]),
  (53917381273877, [(11,0x21c000086200041500000d080003408002501010128010048804012080044420101084)]),
  (26758858481823, [(13,0x1001c008006400201880010540080142020050400034080014c0002122000248110011200404240009084)]),
  (109955728619937, [(13,0x41c00002640002188000454008014800105080081410001482002111004044202011040204240201084)]),
  (35584151807025, [(8,0x8006400005880800520001142000450208012801004880201110)]),
  (13302201623348, [(14,0x27000121880208608008141000850200814040084880101208100481110112040844410011084004410201084)]),
  (3584757338295, [(6,0x200608004140800150100412080044482001090)]),
  (19415468647353, [(6,0x860800054800045020401220000c410801090)]),
  (74501582272956, [(6,0x16400003420000d0110012080044811001108)]),
  (107031890666577, [(3,0x21c000044480081090)]),
  (48022856240085, [(7,0x11820040540040128000148220012040084242001084)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4162]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4162] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4162


namespace E19OutsideThreePart52_2060_2576_4168

private def tables : List (Nat × List (Nat × Nat)) := [
  (44065176558592, [(14,0x10070001019002006200801820020520000942010050410014020804c0008128040048100111100204240005084)]),
  (19396619152515, [(14,0xf002001900000e200041500010520004142001050408012200a0480a0011200204442001104a004408021090)]),
  (37191011537541, [(12,0x807000009880002608021148008050400114040805008041300000c8100111200014440005104)]),
  (29932609084168, [(13,0x201c0000160080095000015040081404000ca01001220100481100120204044808011100014410021102)]),
  (37950379372690, [(11,0x818201005200081420100504004140410050082012800804808011120000c440005104)]),
  (1427021562774, [(12,0x4006401011880400608004180204450100814020044a0000522020048104011201004440081090)]),
  (74096829929753, [(14,0x2007000011900004608002150001050800052802004880005204001480801112000444400211048004241001084)]),
  (101824472418587, [(11,0x200190080062000034040405008009300010488000920400448084011201004410005090)]),
  (97879221999775, [(13,0x801c0080060820018020105400003420000d0408014020014c0002322000444400411020404240009084)]),
  (65975263509281, [(3,0x814100044808201084)]),
  (65477515248425, [(9,0x98800106080081410020501000540200444800211021004240009084)]),
  (77074532050351, [(3,0x38021004480101084)]),
  (35584151920817, [(3,0x114202004a00201102)]),
  (3574020083895, [(13,0x801880200608084180240052000054040104c0000922001048100111200014440041104100440a001090)]),
  (101350585191487, [(7,0x3820000e00804142000450404012800084410021102)]),
  (107031832476753, [(3,0x818022005040011120)]),
  (92003336033237, [(3,0x98800405402001204)]),
  (48405224199130, [(5,0x401802000d0800034100084810201102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4168


namespace E19OutsideThreePart52_2060_2576_4240

private def tables : List (Nat × List (Nat × Nat)) := [
  (90031651302531, [(13,0x3c00008600804150000251000414200045008401300020482020120280845020011200044412001102)]),
  (54600624772101, [(14,0x807000801900002608080142000450210014042004c00041220400482000320401048080051402004411001102)]),
  (50038017404038, [(10,0x870000098024005020009402000c880201204000c8088011408804420005104)]),
  (88004426416525, [(13,0x1001c00480610010182040060080054400205080009300041488000920408044804011081004410401102)]),
  (62713390346261, [(8,0x206102001820800500840122010048204012020044422001104)]),
  (71800063722390, [(15,0x101c004006400011840420608004180200851000034080405010081402004490000522000848200812040204500021120)]),
  (10500351270936, [(11,0x80184060060808018020805080021408000cc0000324020048080111202004410011102)]),
  (109281202018585, [(11,0x20184000854000414200105020801220040482000520400148080211200044420021104)]),
  (13863542197275, [(17,0x201c008006401001840800608001144020050800034040024c008012400024880101208002481000920210044804011081004410801102)]),
  (63016972458143, [(10,0x461020018201006008041500200500800530000848800032084004808401104)]),
  (36988880459810, [(7,0x2001820410600820150001050102013001004810201108)]),
  (638127834405, [(6,0x20700020180202050100212400104410005102)]),
  (10760558742955, [(3,0x8019000205081001240)]),
  (24310858818991, [(6,0x20608001140240048110011401004480201108)]),
  (72877682049586, [(3,0x8018400405009001204)]),
  (109137873604791, [(4,0x20060080814020014900011108)]),
  (74501577193916, [(6,0x1640000342020050090012400044810005108)]),
  (44102074897744, [(3,0x34020404900801104)]),
  (62209741409619, [(3,0x218200045400041240)]),
  (35752250545114, [(3,0x4018028005400201240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4240] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4240


namespace E19OutsideThreePart52_2060_2576_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (61657362603008, [(9,0x8018802006080081480102508040141040050080812800024901001204)]),
  (107357549374595, [(6,0xe20000944001050800414102004880081202)]),
  (20999082358024, [(8,0x16100101820020520080144000450800032801004811001202)]),
  (29154286547090, [(11,0x818200086008401480020508002141001050104014020804a002012400084810201202)]),
  (27529102143765, [(10,0x862000818400086008101480000d080081410000d0081012801004881001204)]),
  (80527839987094, [(8,0x46100041802000d1000034100804a000112400014880081204)]),
  (29987515799833, [(6,0x800620002144000850108012200014810005202)]),
  (72173210605602, [(7,0x81840400600800341001050104012801004880009202)]),
  (101263131845428, [(3,0x1018800205010021240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4360


namespace E19OutsideThreePart52_2060_2576_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (66761931234304, [(9,0x801880008610000380202852010014020204a000412404004810003202)]),
  (107632427280899, [(8,0xe201001802010520000944001050404012800204820201202)]),
  (10630880302085, [(6,0x262002014100045022001240000c810041202)]),
  (29154282156178, [(4,0x2062000414040804900201202)]),
  (53917381210389, [(7,0x218800086008003408000d0081012801004821001204)]),
  (80596554746774, [(7,0x11840010600800340804050100052800044900081204)]),
  (38912457840921, [(4,0x8061000414080205010005202)]),
  (46779584621594, [(3,0x38800805010401208)]),
  (84232286374555, [(7,0x20018804006100011440000d0102014020404820009204)]),
  (97110422788255, [(7,0x1184080060088014100084a000212080024810021202)]),
  (72175400097826, [(3,0x10018020105010401208)]),
  (9460425311024, [(3,0x418020205040101240)]),
  (110163096036661, [(3,0x218020045100101204)]),
  (29973036404919, [(3,0x38404005200041208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4384


namespace E19OutsideThreePart52_2060_2576_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4610


namespace E19OutsideThreePart52_2060_2576_4612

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4612


namespace E19OutsideThreePart52_2060_2576_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4672


namespace E19OutsideThreePart52_2060_2576_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_4864


namespace E19OutsideThreePart52_2060_2576_5122

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_5122


namespace E19OutsideThreePart52_2060_2576_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_5124


namespace E19OutsideThreePart52_2060_2576_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_5136


namespace E19OutsideThreePart52_2060_2576_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_5184


namespace E19OutsideThreePart52_2060_2576_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_5376


namespace E19OutsideThreePart52_2060_2576_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_6176


namespace E19OutsideThreePart52_2060_2576_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_6272


namespace E19OutsideThreePart52_2060_2576_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2576, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2576, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2576_7168


namespace E19OutsideThreePart52_2060_2816_4114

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
  .inl 26,
  .inl 26,
  .inl 26,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4114]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4114] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4114


namespace E19OutsideThreePart52_2060_2816_4162

private def tables : List (Nat × List (Nat × Nat)) := [
  (9007516886280, [(12,0x88700010182000254000814800205081001210004482040120400844800211100024420041090)]),
  (96982025404562, [(13,0x401c0080062008418101005200081420000d0404414040104a0008122001048200111200044420005104)]),
  (53573783816469, [(12,0x870000218800105400003420000d020009404100488040921010048200111080404240201084)]),
  (23724476773811, [(12,0x100620000582004052020014208005022001404000c82004112020044401011083004410021084)]),
  (8923482465076, [(16,0x270001218800026080081500020504002140802050100212800084880401210040482020120404044800211104004420201084)]),
  (49101603452088, [(11,0x801c0000160800818102005080881408104501001128000148800911200804410081090)]),
  (21633819255737, [(10,0x8608080548002050800114081004a004012200014840003110000c410011084)]),
  (74501577193916, [(11,0x10018802006040003420000d020401220400482001120410044800051080404240081084)]),
  (63419683025342, [(4,0x80070020018800084840005104)]),
  (75171007996763, [(8,0x80070020014081004880801208000c8101011101004410101090)]),
  (65470750417379, [(8,0x200700080188080060800054104004a00009220000c440011104)]),
  (3856102953188, [(4,0x4050100092808004880005110)]),
  (106528671011045, [(7,0x981002054000814800044a00011208000c810003084)]),
  (44777233334898, [(3,0x218100025400101220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4162]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4162] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4162


namespace E19OutsideThreePart52_2060_2816_4164

private def tables : List (Nat × List (Nat × Nat)) := [
  (47329351703552, [(14,0x1007000801880200608000380202052004014201015041001402001488020121000844800111100404420081090)]),
  (96981215379602, [(12,0x101700084181010052000034101005008201280010488004120808048080111200014440011108)]),
  (53573783691541, [(12,0x87000021880000d080003408000d008101280100488000921010048202012020044420101090)]),
  (107803168084631, [(10,0x26200011810080600810150000250801014080024840005202000c441001108)]),
  (73985177622809, [(10,0x4006080101810008540004148001050800414080014a008012200014808011108)]),
  (38213544149796, [(7,0x3820080504000b4080025008101280040c840201120)]),
  (72638841145894, [(12,0x16200081820400600800342080050404014080024a0004122001048080811200404440101108)]),
  (106449358914345, [(13,0x81c00002620110181002054000114200404a00011220040484030120808048080111200084408101090)]),
  (76486003045811, [(13,0x4018800106080005802800520200142000250420014080025008009220000c8200411202004440101102)]),
  (35311761539892, [(7,0x982000260080815000804a002012201004840101208)]),
  (46851727868479, [(12,0xe080201810000e00820150000450410014080804a0000522010048204012020204408009090)]),
  (70691680527300, [(7,0x20018200016040003480000d0204012100044480011102)]),
  (75893014893530, [(3,0x8014080024480021090)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4164]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4164] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4164


namespace E19OutsideThreePart52_2060_2816_4168

private def tables : List (Nat × List (Nat × Nat)) := [
  (47533364222976, [(16,0x10070008018802006080009810000e00808148000250804014104005008021220080484100120400844800111104004240005084)]),
  (40856326779141, [(14,0x807000081880004604008148008050802014100805008041220000c81004120200444810011101004408811084)]),
  (26634074200840, [(13,0x81c00001600800950002050100052804004881001210100481100120204044808011100014410021102)]),
  (14432243362057, [(13,0x9c00080608080142020050108014020104a0004122001048410012040804480201104000c40a201090)]),
  (77094749186831, [(14,0x106200003820000e009001500400508100141000950110014020404a0040121000848100051100204410041090)]),
  (38500135383186, [(12,0x4006080841810100520008142011050104014020804a000412200804808011120000c440005104)]),
  (1362991056278, [(7,0x1188001060081014800044a000052201004480401104)]),
  (74887103930649, [(10,0x20608010181000854000414800014a0008122000148100052020044409001084)]),
  (101274162956571, [(11,0x200188001060820018100805080003404010488001120210044804011040404408005090)]),
  (2833750000420, [(9,0x21500002504010128000148808012101004480201104100440a401084)]),
  (72638841201318, [(6,0x16200081820000d2020014100104840801102)]),
  (67126782690089, [(6,0x20700000988002054000112200014808401090)]),
  (89753278356911, [(3,0x38021005400101084)]),
  (100889856260540, [(3,0x20018202005040021202)]),
  (47126609969727, [(3,0x114101004808021104)]),
  (49000578562173, [(3,0x94800404840003104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4168


namespace E19OutsideThreePart52_2060_2816_4176

private def tables : List (Nat × List (Nat × Nat)) := [
  (40856326779141, [(13,0x201c000206200081480080508020140840050102014020104881001208000c8100412021004408801084)]),
  (44191900507400, [(16,0x8070001018200016008009500020520008142002050080052804004880011208100481100120204044800091080014410021102)]),
  (14432243362057, [(12,0x2700080142020050108014020104a0004122001048220012028004480201108000c40a001084)]),
  (37666354336279, [(13,0x4988001460081015000405200009420004502010140400148800052080014809001108000c410401084)]),
  (73950817851673, [(4,0x20070000414200014a01001104)]),
  (107823213290150, [(12,0x16200081820080600800342010050100034020024a0020120808048100811202004420401084)]),
  (67279197930537, [(8,0x26200081500001500840120400148080111200084410009084)]),
  (23709446485427, [(10,0x1006200005820001600a001408400501010120201044804011040404408021084)]),
  (127393112884, [(7,0x9820002600808150000850200212800804810201084)]),
  (74492987259324, [(5,0x801c00000d0200112044004480081084)]),
  (37010064580674, [(4,0x4060800098020014a00003104)]),
  (105876052843460, [(6,0x160080034081004a000111202004410801102)]),
  (58292241011674, [(3,0x4014024004a00011104)]),
  (44030453422818, [(3,0x118200405020005280)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4176


namespace E19OutsideThreePart52_2060_2816_4240

private def tables : List (Nat × List (Nat × Nat)) := [
  (99138091910278, [(10,0x8070000414200025008041240000c88000320808048108011408804420005104)]),
  (215735672072, [(15,0x201c000016100141820002540080144002050800414040205008011208100481104120200244800111080024410021102)]),
  (111189241145609, [(15,0x9c0002060800814402005080801408200501080140201049000412200104821081204000c5004011200804420003102)]),
  (50706470119439, [(12,0x100608000580240054002014404005081401408008501000524000848102011400204480081104)]),
  (62369792831509, [(9,0x9840008600a001402100488048120880048100811200044422001104)]),
  (54139552335254, [(13,0x11840010600802144004050800034080805010011240001488000320800844800031081004410201102)]),
  (38013828170532, [(3,0x94202004808003140)]),
  (3936662717733, [(8,0x207000041820020502008140400848088011400014480041104)]),
  (37454469112486, [(3,0x10018020204880101140)]),
  (4235153938728, [(4,0x2061000414080014810021202)]),
  (84871383974953, [(6,0x40610000580202054001012400044880009208)]),
  (21633820828601, [(3,0x8018028004820011140)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4240] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4240


namespace E19OutsideThreePart52_2060_2816_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (94638003732995, [(9,0x3880008604004148000251020014101004a002012200804840081208)]),
  (84836791890181, [(6,0x20620020142008050400054080104880003204)]),
  (50209816075398, [(8,0x1610040181000252000094400025020201280000c880003204)]),
  (35395787562248, [(10,0x161001018200205200801440020508000940800249010012100044820401204)]),
  (5670508732681, [(11,0x218800406100101820200508082141020050208014040104a000212200104841001204)]),
  (44141058887056, [(3,0x118104005010021280)]),
  (54618255040536, [(9,0x5880400608080181000152002014200085040011408000c900003204)]),
  (45287347394719, [(8,0x806200011840800608080142008050408014040084880003208)]),
  (38553980656294, [(9,0x58804006081101810000d0804014040024a002012400404881001208)]),
  (77282203941061, [(5,0x418800086080005440000ca00021204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4354


namespace E19OutsideThreePart52_2060_2816_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (102463309884421, [(10,0x2608000d802020520080142000150200452800104880041208000c810401202)]),
  (44191880584456, [(12,0x1610010182000260080814802005100081420002502008140200249000112081004811001202)]),
  (3315763294354, [(9,0x11840100520008142011050104014020804a000412200104820201202)]),
  (106350274720021, [(10,0x206200009840000d080003408000d00810128010048804012084004810401202)]),
  (38553980740262, [(12,0x16201001802000d202001440000d08200140810050100034020024a002012400404882001202)]),
  (80957185334703, [(7,0x9880000e00801144004050102012084004810021202)]),
  (96869400711988, [(4,0x260800814040084900101208)]),
  (4041634784185, [(3,0x218200405100401280)]),
  (29472146899519, [(3,0x38208005008201280)]),
  (1825692491842, [(3,0x1018200205010005280)]),
  (84790640556647, [(3,0x1018200025010003202)]),
  (80587683629672, [(3,0x38200805020021240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4368


namespace E19OutsideThreePart52_2060_2816_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (103440539200003, [(8,0xe200021810010520000944001050404012800204820201202)]),
  (14491670032645, [(7,0x818800805040201408080500a001240000c810041202)]),
  (61784066628872, [(10,0x161000098020205200801440002502008140240048400112081004811001202)]),
  (5657624881417, [(7,0x40181020050208014020104a000412400104821001204)]),
  (29704038166674, [(8,0x210604008148002050204414040804a002012400104820201202)]),
  (53573783695637, [(9,0x218800026100021802000d0200034020404a004012101004821001204)]),
  (58007899281689, [(4,0x4060400414800085100005204)]),
  (82033263119003, [(8,0x800620100184000451000034040014a001012080024810009202)]),
  (96964402289183, [(5,0x1184080060088014040084840005208)]),
  (12179055633188, [(8,0x86008003440002504040140802050101012800404900401208)]),
  (55046655156902, [(10,0x162001018404006008003480008510200141010050100092800804900041210)]),
  (36080612770601, [(4,0x4061000114100804820201202)]),
  (107414350220597, [(3,0x218020205040101204)]),
  (74501577193916, [(3,0x98402005040005204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4384


namespace E19OutsideThreePart52_2060_2816_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (24275702000131, [(9,0x3880008604004148001050800414101004a004012200204820201202)]),
  (14468046139653, [(10,0x206200021820020520080142008050402014080805008041220000c810061202)]),
  (5636108101897, [(10,0x160088014202005040801408200501004128001048800412100104821001204)]),
  (21481777705237, [(10,0x862000218020405200003420000d02000340200148804012100204821001204)]),
  (54139549189526, [(10,0x16081401810040520000340800450101014022044a00005220000c820401202)]),
  (81006534107160, [(7,0x1001820200604000548008050800114082004840003204)]),
  (38766445795609, [(3,0x1018100805008005204)]),
  (63842748179110, [(9,0x5880020608220141010050100034020024a000812200104840201208)]),
  (61700090925876, [(3,0x98800205010021202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4416


namespace E19OutsideThreePart52_2060_2816_4612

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4612


namespace E19OutsideThreePart52_2060_2816_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4624


namespace E19OutsideThreePart52_2060_2816_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_4672


namespace E19OutsideThreePart52_2060_2816_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_5128


namespace E19OutsideThreePart52_2060_2816_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_5136


namespace E19OutsideThreePart52_2060_2816_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_5184


namespace E19OutsideThreePart52_2060_2816_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_6160


namespace E19OutsideThreePart52_2060_2816_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_6208


namespace E19OutsideThreePart52_2060_2816_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 2816, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 2816, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_2816_7168


namespace E19OutsideThreePart52_2060_4240_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (17803652013320, [(7,0x5840050608080144000450800414046004811041202)]),
  (108615982338961, [(4,0xa60080094401005080201204)]),
  (82726871434646, [(3,0x41802000d100005220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4240, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4240, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4240_4360


namespace E19OutsideThreePart52_2060_4240_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (107907304664195, [(4,0x460800094080025010201202)]),
  (44191875505416, [(6,0x40608000580202050800094084004820801204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4240, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4240, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4240_4416


namespace E19OutsideThreePart52_2060_4240_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4240, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4240, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4240_4616


namespace E19OutsideThreePart52_2060_4240_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4240, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4240, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4240_6176


namespace E19OutsideThreePart52_2060_4240_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4240, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4240, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4240_6400


namespace E19OutsideThreePart52_2060_4368_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_4610


namespace E19OutsideThreePart52_2060_4368_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_4612


namespace E19OutsideThreePart52_2060_4368_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_4640


namespace E19OutsideThreePart52_2060_4368_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_4672


namespace E19OutsideThreePart52_2060_4368_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_4736


namespace E19OutsideThreePart52_2060_4368_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_6146


namespace E19OutsideThreePart52_2060_4368_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_6208


namespace E19OutsideThreePart52_2060_4368_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4368, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4368, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4368_6656


namespace E19OutsideThreePart52_2060_4612_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_5136


namespace E19OutsideThreePart52_2060_4612_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_5184


namespace E19OutsideThreePart52_2060_4612_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_5376


namespace E19OutsideThreePart52_2060_4612_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_6160


namespace E19OutsideThreePart52_2060_4612_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_6208


namespace E19OutsideThreePart52_2060_4612_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4612, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4612, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4612_6400


namespace E19OutsideThreePart52_2060_4616_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_5152


namespace E19OutsideThreePart52_2060_4616_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_5248


namespace E19OutsideThreePart52_2060_4616_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_6146


namespace E19OutsideThreePart52_2060_4616_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_6176


namespace E19OutsideThreePart52_2060_4616_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_6272


namespace E19OutsideThreePart52_2060_4616_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4616, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4616, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4616_7168


namespace E19OutsideThreePart52_2060_4736_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4736_5376


namespace E19OutsideThreePart52_2060_4736_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4736, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4736, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4736_6160


namespace E19OutsideThreePart52_2060_4736_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4736, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4736, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4736_6208


namespace E19OutsideThreePart52_2060_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2060, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2060, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2060_4736_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H1_R1_H3_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2060, 2192, 2336], [52, 2060, 2192, 4114], [52, 2060, 2192, 4162], [52, 2060, 2192, 4176], [52, 2060, 2192, 4288], [52, 2060, 2192, 4354], [52, 2060, 2192, 4368], [52, 2060, 2192, 4384], [52, 2060, 2192, 4610], [52, 2060, 2192, 4612], [52, 2060, 2192, 4616], [52, 2060, 2192, 4624], [52, 2060, 2192, 4640], [52, 2060, 2192, 4864], [52, 2060, 2192, 6176], [52, 2060, 2192, 6400], [52, 2060, 2336, 2562], [52, 2060, 2336, 2576], [52, 2060, 2336, 2624], [52, 2060, 2336, 4164], [52, 2060, 2336, 4168], [52, 2060, 2336, 4288], [52, 2060, 2336, 4360], [52, 2060, 2336, 4368], [52, 2060, 2336, 4416], [52, 2060, 2336, 4672], [52, 2060, 2336, 4736], [52, 2060, 2336, 6146], [52, 2060, 2336, 6208], [52, 2060, 2336, 6656], [52, 2060, 2576, 3136], [52, 2060, 2576, 3200], [52, 2060, 2576, 3328], [52, 2060, 2576, 4114], [52, 2060, 2576, 4162], [52, 2060, 2576, 4168], [52, 2060, 2576, 4240], [52, 2060, 2576, 4360], [52, 2060, 2576, 4384], [52, 2060, 2576, 4610], [52, 2060, 2576, 4612], [52, 2060, 2576, 4672], [52, 2060, 2576, 4864], [52, 2060, 2576, 5122], [52, 2060, 2576, 5124], [52, 2060, 2576, 5136], [52, 2060, 2576, 5184], [52, 2060, 2576, 5376], [52, 2060, 2576, 6176], [52, 2060, 2576, 6272], [52, 2060, 2576, 7168], [52, 2060, 2816, 4114], [52, 2060, 2816, 4162], [52, 2060, 2816, 4164], [52, 2060, 2816, 4168], [52, 2060, 2816, 4176], [52, 2060, 2816, 4240], [52, 2060, 2816, 4354], [52, 2060, 2816, 4368], [52, 2060, 2816, 4384], [52, 2060, 2816, 4416], [52, 2060, 2816, 4612], [52, 2060, 2816, 4624], [52, 2060, 2816, 4672], [52, 2060, 2816, 5128], [52, 2060, 2816, 5136], [52, 2060, 2816, 5184], [52, 2060, 2816, 6160], [52, 2060, 2816, 6208], [52, 2060, 2816, 7168], [52, 2060, 4240, 4360], [52, 2060, 4240, 4416], [52, 2060, 4240, 4616], [52, 2060, 4240, 6176], [52, 2060, 4240, 6400], [52, 2060, 4368, 4610], [52, 2060, 4368, 4612], [52, 2060, 4368, 4640], [52, 2060, 4368, 4672], [52, 2060, 4368, 4736], [52, 2060, 4368, 6146], [52, 2060, 4368, 6208], [52, 2060, 4368, 6656], [52, 2060, 4612, 5136], [52, 2060, 4612, 5184], [52, 2060, 4612, 5376], [52, 2060, 4612, 6160], [52, 2060, 4612, 6208], [52, 2060, 4612, 6400], [52, 2060, 4616, 5152], [52, 2060, 4616, 5248], [52, 2060, 4616, 6146], [52, 2060, 4616, 6176], [52, 2060, 4616, 6272], [52, 2060, 4616, 7168], [52, 2060, 4736, 5376], [52, 2060, 4736, 6160], [52, 2060, 4736, 6208], [52, 2060, 4736, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2060_2192_2336.close
  · exact E19OutsideThreePart52_2060_2192_4114.close
  · exact E19OutsideThreePart52_2060_2192_4162.close
  · exact E19OutsideThreePart52_2060_2192_4176.close
  · exact E19OutsideThreePart52_2060_2192_4288.close
  · exact E19OutsideThreePart52_2060_2192_4354.close
  · exact E19OutsideThreePart52_2060_2192_4368.close
  · exact E19OutsideThreePart52_2060_2192_4384.close
  · exact E19OutsideThreePart52_2060_2192_4610.close
  · exact E19OutsideThreePart52_2060_2192_4612.close
  · exact E19OutsideThreePart52_2060_2192_4616.close
  · exact E19OutsideThreePart52_2060_2192_4624.close
  · exact E19OutsideThreePart52_2060_2192_4640.close
  · exact E19OutsideThreePart52_2060_2192_4864.close
  · exact E19OutsideThreePart52_2060_2192_6176.close
  · exact E19OutsideThreePart52_2060_2192_6400.close
  · exact E19OutsideThreePart52_2060_2336_2562.close
  · exact E19OutsideThreePart52_2060_2336_2576.close
  · exact E19OutsideThreePart52_2060_2336_2624.close
  · exact E19OutsideThreePart52_2060_2336_4164.close
  · exact E19OutsideThreePart52_2060_2336_4168.close
  · exact E19OutsideThreePart52_2060_2336_4288.close
  · exact E19OutsideThreePart52_2060_2336_4360.close
  · exact E19OutsideThreePart52_2060_2336_4368.close
  · exact E19OutsideThreePart52_2060_2336_4416.close
  · exact E19OutsideThreePart52_2060_2336_4672.close
  · exact E19OutsideThreePart52_2060_2336_4736.close
  · exact E19OutsideThreePart52_2060_2336_6146.close
  · exact E19OutsideThreePart52_2060_2336_6208.close
  · exact E19OutsideThreePart52_2060_2336_6656.close
  · exact E19OutsideThreePart52_2060_2576_3136.close
  · exact E19OutsideThreePart52_2060_2576_3200.close
  · exact E19OutsideThreePart52_2060_2576_3328.close
  · exact E19OutsideThreePart52_2060_2576_4114.close
  · exact E19OutsideThreePart52_2060_2576_4162.close
  · exact E19OutsideThreePart52_2060_2576_4168.close
  · exact E19OutsideThreePart52_2060_2576_4240.close
  · exact E19OutsideThreePart52_2060_2576_4360.close
  · exact E19OutsideThreePart52_2060_2576_4384.close
  · exact E19OutsideThreePart52_2060_2576_4610.close
  · exact E19OutsideThreePart52_2060_2576_4612.close
  · exact E19OutsideThreePart52_2060_2576_4672.close
  · exact E19OutsideThreePart52_2060_2576_4864.close
  · exact E19OutsideThreePart52_2060_2576_5122.close
  · exact E19OutsideThreePart52_2060_2576_5124.close
  · exact E19OutsideThreePart52_2060_2576_5136.close
  · exact E19OutsideThreePart52_2060_2576_5184.close
  · exact E19OutsideThreePart52_2060_2576_5376.close
  · exact E19OutsideThreePart52_2060_2576_6176.close
  · exact E19OutsideThreePart52_2060_2576_6272.close
  · exact E19OutsideThreePart52_2060_2576_7168.close
  · exact E19OutsideThreePart52_2060_2816_4114.close
  · exact E19OutsideThreePart52_2060_2816_4162.close
  · exact E19OutsideThreePart52_2060_2816_4164.close
  · exact E19OutsideThreePart52_2060_2816_4168.close
  · exact E19OutsideThreePart52_2060_2816_4176.close
  · exact E19OutsideThreePart52_2060_2816_4240.close
  · exact E19OutsideThreePart52_2060_2816_4354.close
  · exact E19OutsideThreePart52_2060_2816_4368.close
  · exact E19OutsideThreePart52_2060_2816_4384.close
  · exact E19OutsideThreePart52_2060_2816_4416.close
  · exact E19OutsideThreePart52_2060_2816_4612.close
  · exact E19OutsideThreePart52_2060_2816_4624.close
  · exact E19OutsideThreePart52_2060_2816_4672.close
  · exact E19OutsideThreePart52_2060_2816_5128.close
  · exact E19OutsideThreePart52_2060_2816_5136.close
  · exact E19OutsideThreePart52_2060_2816_5184.close
  · exact E19OutsideThreePart52_2060_2816_6160.close
  · exact E19OutsideThreePart52_2060_2816_6208.close
  · exact E19OutsideThreePart52_2060_2816_7168.close
  · exact E19OutsideThreePart52_2060_4240_4360.close
  · exact E19OutsideThreePart52_2060_4240_4416.close
  · exact E19OutsideThreePart52_2060_4240_4616.close
  · exact E19OutsideThreePart52_2060_4240_6176.close
  · exact E19OutsideThreePart52_2060_4240_6400.close
  · exact E19OutsideThreePart52_2060_4368_4610.close
  · exact E19OutsideThreePart52_2060_4368_4612.close
  · exact E19OutsideThreePart52_2060_4368_4640.close
  · exact E19OutsideThreePart52_2060_4368_4672.close
  · exact E19OutsideThreePart52_2060_4368_4736.close
  · exact E19OutsideThreePart52_2060_4368_6146.close
  · exact E19OutsideThreePart52_2060_4368_6208.close
  · exact E19OutsideThreePart52_2060_4368_6656.close
  · exact E19OutsideThreePart52_2060_4612_5136.close
  · exact E19OutsideThreePart52_2060_4612_5184.close
  · exact E19OutsideThreePart52_2060_4612_5376.close
  · exact E19OutsideThreePart52_2060_4612_6160.close
  · exact E19OutsideThreePart52_2060_4612_6208.close
  · exact E19OutsideThreePart52_2060_4612_6400.close
  · exact E19OutsideThreePart52_2060_4616_5152.close
  · exact E19OutsideThreePart52_2060_4616_5248.close
  · exact E19OutsideThreePart52_2060_4616_6146.close
  · exact E19OutsideThreePart52_2060_4616_6176.close
  · exact E19OutsideThreePart52_2060_4616_6272.close
  · exact E19OutsideThreePart52_2060_4616_7168.close
  · exact E19OutsideThreePart52_2060_4736_5376.close
  · exact E19OutsideThreePart52_2060_4736_6160.close
  · exact E19OutsideThreePart52_2060_4736_6208.close
  · exact E19OutsideThreePart52_2060_4736_7168.close

/-! Erdős 19 degree-five star branch. -/
