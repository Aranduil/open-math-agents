import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H1_R1_H4_R1_H1_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_76_274_2240

private def tables : List (Nat × List (Nat × Nat)) := [
  (47112043115011, [(26,0xf000081808202510004142001050104013001004a004012200204820201202800450200112022044208011040023400280c200803040200c040202c02000a200242842000a088002812000a020022420010904)]),
  (102463336747013, [(24,0x2680000990000260800098100026020401802020520020142008050402014020104880041208000c8100412020014500003104000b400002c101002c00100a202002820800a040202480100908)]),
  (112194785820678, [(27,0x3a00011640040182010060404018081006010401802008510004142000850200094020804a00003240000c8400032042004500101104000b400200c200823040010c080012880020a084002810020a022002480040904)]),
  (100629919898376, [(22,0xa07000201804002540080144002050100032804004820801204400480800912020044200091040083400020c108003020020c04100ac00400a200202840400a081002808002920)]),
  (9701211878286, [(20,0x800640010181000460100054200015020005404000cc00003220020482200114080044801011040803400400b000202880400a1010028202009200802420100904)]),
  (65513369676559, [(24,0xe080003808000e010003802400540020144000950110014020014900401210040482012120402045000051200204410020c102003022000b001002880020a100202810020a020102481020908)]),
  (96779186614928, [(20,0x1064000818084005400801480400504000540840050110014020084c000212800084900021220040484080120201045000411040403020008a040802480004904)]),
  (111410958352402, [(25,0x119000106040401480020508000341011050104014020804a002012400904880201210010482100114000444200051040013400004c200203010002b004002880050a10000a810008a020802480008908)]),
  (6931427427222, [(25,0x1001900020608100180840060081015000805200101410000d0200814022004a0081124020148800812041004480200d008003082200c080803010004b000042880008a100022820010a020842420004904)]),
  (108528682967064, [(18,0x8700100182000152000214100085020003300000c900801210000c8104011400044410002c100082880800a080042810010a020012480004904)]),
  (35785721663769, [(16,0x4060400038020085400041480010508000528020048800211202044420400b000202840080a0801028084009201002420010904)]),
  (63599887130906, [(10,0x26040003802010540020140400148200411080082880040a080122810040a02)]),
  (65462708879643, [(23,0x201c008006402001820a0060402114400805080201408000d0100093000014a00009240010488000920400448084011201004420040b000012881000a104002821000a020102420800904)]),
  (37108530696479, [(21,0x1001c00800608200180408060080415002005080401410200502000522010048400052020104501001120000c420040c200022c00008a1010028080809200202420080904)]),
  (35401964791072, [(18,0x20070000098202006040801804002540008141000450100814024004c0000521000148100052024004481001108000a820408a041002808080920)]),
  (39694359148833, [(19,0x41c004006801001810400601004148001050400214020014c0008121000848200052020404422080c080a02880080a080102810080a021002480080904)]),
  (108890861100195, [(10,0xe8001018042005200041280000c9000032020014480400b000042420800904)]),
  (106161044005542, [(12,0x4006008003480000d10004130001049000a122000848408011084002820008a040082480020908)]),
  (18988406447528, [(13,0x5804200600a00148002051020014080014c000212200404820080a20000a821000a040202420100904)]),
  (83842521137705, [(8,0x205200041408040490004120840048080111202002840800a04)]),
  (62450168637999, [(13,0x8018202006040801804000e008401500008490100121008048200212041004480201108000a880020904)]),
  (76597131199280, [(5,0x1148010050202012100104481000a08)]),
  (49802637844785, [(4,0x1600a0014020804c00002a10)]),
  (65513971557172, [(3,0x814104004c00020a10)]),
  (112160993856441, [(6,0x400601008148002050404012080024480010a10)]),
  (112395863247688, [(3,0x10014808004810011108)]),
  (90564905186506, [(3,0x35000083080004a04)]),
  (79938535916879, [(3,0x54808004c00002a10)]),
  (90874311153747, [(3,0x21900000d100401208)]),
  (101284861809626, [(3,0x1018100085100041208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000002)] []), .inr (ends [(29,0x1010101000202)] []), .inr (ends [(29,0x1010101020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(18,0x20000000000020202020202000000000000)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x2)] []), .inr (ends [(11,0x202)] []), .inr (ends [(11,0x20202)] []), .inr (ends [(11,0x2020202)] []), .inr (ends [(12,0x202020202)] []), .inr (ends [(12,0x20202020202)] []), .inr (ends [(12,0x2020202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000002)] []), .inr (ends [(29,0x1010101000202)] []), .inr (ends [(29,0x1010101020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(18,0x20000000000020202020202000000000000)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x2)] []), .inr (ends [(12,0x202)] []), .inr (ends [(11,0x20202)] []), .inr (ends [(11,0x2020202)] []), .inr (ends [(12,0x202020202)] []), .inr (ends [(12,0x20202020202)] []), .inr (ends [(12,0x2020202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000002)] []), .inr (ends [(29,0x1010101000202)] []), .inr (ends [(29,0x1010101020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(17,0x200000000020202020202000000000000)] []), .inr (ends [(18,0x20000000000020202020202000000000000)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x2)] []), .inr (ends [(11,0x202)] []), .inr (ends [(11,0x20202)] []), .inr (ends [(12,0x2020202)] []), .inr (ends [(12,0x202020202)] []), .inr (ends [(12,0x20202020202)] []), .inr (ends [(12,0x2020202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(10,0x202)] []), .inr (ends [(10,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(11,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 274, 2240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 274, 2240] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_274_2240


namespace E19OutsideThreePart52_76_274_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 274, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 274, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_274_6400


namespace E19OutsideThreePart52_76_530_2192

private def tables : List (Nat × List (Nat × Nat)) := [
  (47501554621440, [(24,0x10070008018202026020801802040540008148010050404014084005008201300010490120120400444411011084004300280d000803100008c200803010008a401402820002a040242480400902)]),
  (22368265841409, [(28,0x2070020019000406080003808800520008144002050400094040014a028012400044880005208001481080114000844800031082004300204c080013010080b001002880400a0820028100029408002482000908a002412002902)]),
  (28933497565445, [(25,0x9a000026010281480080508020141008050080812800104880041208000c81000514060044408011020204300080d00000b080040c040403008880b000402881000a0802025000809200202421000902)]),
  (22155089708166, [(23,0x3a000106402001808100601006142000850400094022104900003220000c8208011408004420005104000b400010c080803010820a20400281200094020024800409080102410040902)]),
  (89945409769991, [(19,0x421c00040600840150008050804014101005008021300010490120122020044808011080104300020c400043080020c040102c00300a040042480040902)]),
  (33372877429512, [(23,0x281c00400680020180400254008014400205040081404400ca01001220200481000912020044400091040084409020d000023008002b000102880400a080202810080940000a420002904)]),
  (105778924595339, [(26,0x260201098040026008021480004510001142020050400053000104880201208001481200912080044220011020024300020d000803080400c080803008400b00110290040094000224800209080082410400902)]),
  (26431987597580, [(26,0x20680000990000860200218020205402001420200504080140820050102012800804902001220080482100111000244100030c00803100200c080013008088a400202880400a045002500002920000a410004902)]),
  (3303389563277, [(25,0x1001c0000860202018044006008081480020508020141002050204013000804a00009240040488060112020044404011041004408004c401003080400c041003008004a2004028220209402002482004908)]),
  (14648338920334, [(24,0xe802001900040610001180404050400054080015010003300000c880081208800450200112000844421011048004408200d000403100002c080402900480a2010028202029200802420200902)]),
  (39674846619663, [(29,0x201840800602000380400160090015004805100025404400500810128000149000212040a04500081120001444008110802044100811020803400800c400803080a00c08200300a000b000202900480a200202820080a040102481200908)]),
  (107012914512018, [(28,0x1068000418200106020401480020508000341011050104014020044c0020128040049000412200104820201204004448000311000144101010c00013400008c400303010002b000042900002a20000a8200089080802410200902)]),
  (45499161485333, [(22,0x870000298400086020101480000d0404012200204820201204020448100111040444210011020204300800c080023011000c02000a900100a2004028104009201002420010902)]),
  (2011140129686, [(32,0x4007001001a00500640101184042060810018084006011001802000d0200814021004c0080128020148800812040204500401110100442040110410044080110c08003402000c408003082000c080043012000c020012c00008a0810028100109080012410004902)]),
  (40183808610585, [(18,0x200700002150001052000414200105020005280400481008112000444200211040804300400d000202901000a2004028204009401002420010904)]),
  (35578309681434, [(22,0xf000401900000e01004150008052002014100805008005220001482004112000244400411040104408008c408003020080c020202900040a200202820008a040402500400902)]),
  (70968932440347, [(24,0x80060800118080845100201408080d0102014020024c00009240014488000920410044800111101004420800c200083010002c020102c00800a400042820400a0404025000409080202410040902)]),
  (47835620455452, [(19,0x201a004006100003802020520000944002050808014100104c0020124020044400411080104410020c200803012000c024002c00080a200012820010902)]),
  (23674694028062, [(13,0x118020085400009420002501040128004048210011400204410020c200403010004a200202500400908)]),
  (1229234438945, [(19,0x1001a000086100021820400601000950020052000414200105040003220000c4800210c08003022820c020802900200a2001028101009200102420400902)]),
  (10291363559458, [(15,0x818408006081001802080540000341001050102013000104a002011020204301000c200403020002a400042810008904)]),
  (79307245931300, [(6,0x85400201104000b081000a040022500040908)]),
  (56952610268463, [(11,0x41a002006100401500004501001140200848204011200804420100c404003080002c04)]),
  (22321292794033, [(18,0x100680000584020051000114200045020801280008490002114008044808011028003400400c200403010002a400082880040a040082480080904)]),
  (54648272129203, [(16,0x161000058208005200009440800508000320808048108011101004410028d000043020020c024002c00002a040042500008904)]),
  (66010040443316, [(13,0x9a0020060800098020205200081402040482010114040044201011020084300200c200042810200940)]),
  (82657225513526, [(13,0x4182002054010014804005080011408800482200120400145000091020043100002b004002882000940)]),
  (19356008846647, [(3,0x411080803020400940)]),
  (54428043398073, [(11,0x9c004006400801480020500840124010048200092040044500100c400402c00040a40)]),
  (11805792084412, [(6,0x40061008014104004500040d000043100100b00)]),
  (46336348564543, [(11,0x3900000e082001420004504200140408049004012080804810020c204003010200a40)]),
  (111639382466626, [(9,0x101900040600804148002050402013000804500040c08000b010008940)]),
  (23513307283907, [(5,0x240182008049000111400024408400a40)]),
  (46337365841988, [(10,0x4068008019000406020801500000d1008011022003020800c040203008002b00)]),
  (57970037807304, [(5,0x590000452010014200403080800a08)]),
  (2957634536655, [(6,0x806402001820000d1000811022003080400a40)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 530, 2192]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 530, 2192] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_530_2192


namespace E19OutsideThreePart52_76_592_644

private def tables : List (Nat × List (Nat × Nat)) := [
  (77343855782657, [(32,0x2051000894040084c000112200014820021120000c42002110410044090010901004108004c800023080004c100813020004c040023008400b001002880008a08008280800894080024820009088002412000902000a30000889000220482005201001410008490),(7,0x101a00800640010188004060801018100026012001480)]),
  (11702478537730, [(32,0x100520040144010050202014041005008011220008480808114002444800811042004300800d00000b080010c080103008010b0004028808009202002440800908204241000889000421080208120401500010508010141010050280013028004900008c20400302),(7,0x201a00800610001182080060420018088006010401500)]),
  (801289810435, [(32,0x1004c0040122002048206012028004502001120800442200110420044080090c00044240200c200803040220c04004300a000a208042822000a020102500008920002242000890403023001008900102109000812008150010252010014110004c0c001240240308),(7,0x3c00004620004150001052008014400085040041402)]),
  (12455850291461, [(29,0x9a0000260102814802005080201402010488004120801048090051100203400002c200103010100c022002c00100a20080282008092002024204008c000422400048122001482000510800142300050480014080204901000c20002302)]),
  (45718136062470, [(32,0x8540002144001050800214108005020021404000c88200320800144200051044004240041042000b402000c800043020200c040082c00080a020102500040902000a300008890020204a0005400009480002510000942201050480014084004c00800c21400302),(5,0x3a0001064004018801006020401802)]),
  (88038554966792, [(30,0xa070002018042005100101420020504008140404048810012084004808009120202444002110200143000050420083400004a080202500002920000a42000290440023000108900022049000510480142100050404014080044900080c20100302)]),
  (61904785025289, [(32,0x40602002180200251002014080025010041220000c480003104000c4080050c08004242000c808003100020c108003022200c040282880004a020082500080920200242080090200423000108904002108040540010148004051000414101005020081240090308),(3,0x101c002006400101810)]),
  (57323721184142, [(32,0x460100054100015020005404000c8820011402004480021110040441200110240043000210904004108200d002003200800c402003040008c081002880400a08080248020090808024102009020012242000842800204802852080013000084900100c20004302),(3,0x20019000046200101840)]),
  (90252363148047, [(32,0xe080003808000e01000380240054010014804805100025404400500800520800248080811400014440800d000083200800c400803040800c08800300a000b001002881000a0800128080409200102441000908040230001051000414200105020021241000302)]),
  (99231344669585, [(32,0x20060408018082006010801802100508010141004050100214028004c0004120880044820011108004420080c800203040020c081003010400c021002c0100094040024800049104002421000902000a300010842001142002050400094088004900008c20044302),(4,0x20068010019002006100401820)]),
  (36085824684178, [(31,0x801a0020062000418101005200081420100d04004140410050080113000104880041208080480800311000444200051040013400008c400203010002b00000a880002a0800228082009100022420200904080240a00889000821080025080401410080302)]),
  (67183489866388, [(29,0x2801880800610200182080060220018048016008005500000d1001214080804c01001220001482001120208045000211080024410040c402003020042c0400228200809100022420080904020240800852000114100205024001240020302)]),
  (91128977924373, [(32,0x8700002188000a61000218080206010101480000d080081410000d0200034024004c00401220020482040120200245010111084003201000c084023010008b000402880100a0210024804089101002420400904004240800284200814400405080121410004490)]),
  (106499104637846, [(32,0x400620001184002060810018104006008101440000d020081402020482008114010044200110c0000b202000c408003082000c100043012000c0200228200109080012410004902000a2408008420042048800520400144080050440014090004900040c21000302),(3,0x1001c004006801001900)]),
  (26606711671319, [(21,0x4188001061000418080026010041802042508010141004050201014040024808009140000c422000c800203040020b00080282001090202022410008120101422000308)]),
  (53621822724120, [(16,0x1620100184040060410018080015200021404080cc001012080013080002c102002820002910001240a0008c08001440008308)]),
  (106461564897563, [(26,0x8070020019008006082001810004602100144004050202014021024c000112021044440100c400083010040b00400282004094001024400409020802240002842000a04900052000214400045080800c20200302)]),
  (97916845076765, [(18,0x270008018202006010801802040520010141080050200113000023400008c040103008020b000102820020a0240024400028900802048800308)]),
  (63261164444830, [(16,0x46400011880004602020180200844400211022004240080c10040b008004a20200250040091010024100028420009420002490)]),
  (1935584332576, [(15,0x80988000254000814100804408004c200013040010c020202c00400a02010250008091080022402005100801240100302)]),
  (99749089888290, [(11,0x818408006080041802000d0402013000084440010a020022410080890004140a000308)]),
  (47318213614755, [(15,0x10188001054008014800104109000c80000b101000c202003010010b00001280801090800424100048120101420800308)]),
  (10587769195300, [(5,0x2180200252000089400102410020510)]),
  (75559537220133, [(17,0x5900080604100180802050800414100014c000051020083400440c200402c00080a08001280802091000824102008128001440100502)]),
  (8924050805286, [(18,0x170000219000016101001802000d2000034200104820800c402003080020b000022821000940008244040089010020480105100201420010502)]),
  (82584329552681, [(11,0x100181040050802012020084408200d000023100200c0800430080089100042048800490)]),
  (5088337736366, [(5,0x214204004c02000c100012808020502)]),
  (14106016523439, [(6,0x1005400100c4040030802009020202240004508)]),
  (21071844131632, [(5,0x8018400043040100c041002808040812)]),
  (27269093138609, [(3,0x114080804408400812)]),
  (31002330205619, [(5,0x584080028080808900009440020302)]),
  (12443208164148, [(4,0x261010013000802240200812)]),
  (26565182376757, [(4,0x206400401810001300a000510)]),
  (3492254112566, [(10,0x10680002184002054010014200024408800c4080030400029080082412000812)]),
  (2374339939257, [(3,0x101810000d400008c04)]),
  (31954779191486, [(7,0x1001900000d2020014022003020200c042003008200a02)]),
  (28862274128447, [(3,0x38400083010200890)]),
  (88013595841472, [(3,0x119000015200800c10)]),
  (33214099884353, [(5,0x818100085400008c100082822000902)]),
  (21278501876938, [(4,0x460400035000083200100a02)]),
  (66744517240020, [(3,0x101c00000a808004502)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 1, .inl 1, .inr (ends [(32,0x101010101010101010101010000000000000000000000000000000000000000),(14,0x1010101)] []), .inl 7, .inr (ends [(32,0x101010101010101010101010101010100080800000008000808000008000800),(10,0x80800000000)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inl 7, .inl 7, .inr (ends [(32,0x0),(7,0x0)] []), .inl 7, .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inl 7, .inr (ends [(32,0x8080000000000080800000000080008080000010101010008080000000800),(2,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x90101010101010000000000000000),(2,0x0)] []), .inl 7, .inl 7, .inr (ends [(32,0x1010101010101010100000000000000),(1,0x0)] []), .inl 7, .inr (ends [(26,0x808000000000008080000000101010101010101010101)] []), .inr (ends [(26,0x808000000000008080000010101010101010001010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x90101010101010101010101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x80800000000000101010101010101010101010101010101)] []), .inr (ends [(26,0x80800000000010101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(32,0x101010101010101010101010000000000000000000000000000000000000000),(14,0x1010101)] []), .inr (ends [(32,0x101010101010101010101010000000000000000000000000000000000000000),(14,0x1010101)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010100000000000000),(1,0x0)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x10101010101000101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x1010000000000000000000000000000),(8,0x0)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010101000000000000)] []), .inr (ends [(32,0x101010101000000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000)] []), .inr (ends [(32,0x10101010101010100000000000000),(1,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010001010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inl 7, .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inl 7, .inr (ends [(32,0x8080000000008080000000008000008080000010101010008080000080000),(2,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x90101010101010000000000000000),(2,0x0)] []), .inl 7, .inl 7, .inr (ends [(32,0x808000000000808000000000800010101010101010101000808000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inl 7, .inr (ends [(32,0x80800000000000808000000010101010101010101010101000808000000)] []), .inr (ends [(26,0x808000000000808000001010101010101010001010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x9010101010101010101010101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x80800000000010101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(5,0x0)] []), .inl 7, .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inl 7, .inr (ends [(32,0x80800000000080800000000080000080800000101010100080800000800),(1,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x90101010101010000000000000000),(2,0x0)] []), .inl 7, .inl 7, .inr (ends [(31,0x8080000000008080000000008000101010101010101010008080000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inl 7, .inr (ends [(32,0x80800000000000808000000010101010101010101010101000808000000)] []), .inr (ends [(26,0x808000000000808000001010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x9010101010101010101010101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x80800000000010101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(32,0x1010101010101010101000000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(32,0x10101010101010101010101000000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101000101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x1000000000000000000000000000000),(8,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(32,0x10101010101010101010101000000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101000101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [(32,0x0),(4,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x900000909090909090909090909090909)] []), .inr (ends [(22,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inr [.inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(22,0x9000000090909090909090909090909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inr [.inr (ends [(31,0x10101010000000000)] []), .inl 7, .inr (ends [(26,0x80800000000080800000000080000080800000001010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x8080000000008080000000000080000080800000001010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x8080000000808000000080000)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inl 7, .inl 7, .inr (ends [(14,0x80800000000000808000000)] []), .inr (ends [(13,0x0)] []), .inl 7, .inr (ends [(14,0x80800000000080800000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [(6,0x8080000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x808000000000808000000000008000808000001010101010008080000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inl 7, .inr (ends [(26,0x80800000000080800000000080000080800000101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x8080000000008080000000000080000080800000101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inl 7, .inl 7, .inr (ends [(13,0x808000000000808000000)] []), .inr (ends [(13,0x0)] []), .inl 7, .inr (ends [(14,0x80800000000080800000000)] []), .inr (ends [(6,0x8080000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x90000000909090909090909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x9010101010101010000000000)] []), .inr (ends [(31,0x9010101010101010000000000)] []), .inr (ends [(31,0x9010101010101010000000000)] []), .inr (ends [(26,0x901010101010101)] []), .inr (ends [(26,0x901000101010101)] []), .inr (ends [(26,0x901010101010101)] []), .inr (ends [(26,0x901010101010101)] []), .inr (ends [(26,0x901010101010101)] []), .inr (ends [(26,0x901010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 8, .inr (ends [(16,0x9000000090909090909090909)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [(26,0x80800000000080800000000080001010101000101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x8080000000008080000000000080001010101010101010101)] []), .inr (ends [(26,0x8080000000008080000000000080001010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inl 7, .inr (ends [(14,0x80800000000080800000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [(6,0x8080000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(6,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101000101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x900000009090909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inr [.inr (ends [(26,0x8080000000000080800000001010101010101010101010101)] []), .inr (ends [(26,0x8080000000000080800000001010101010101000101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 7, .inl 7, .inr (ends [(26,0x808000000000008080000000001010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x808000000)] []), .inr (ends [(6,0x808000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x80800000000)] []), .inr (ends [(7,0x80800000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x8080000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inl 7, .inl 7, .inr (ends [(7,0x808000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inl 7, .inl 7, .inr (ends [(7,0x808000000)] []), .inr (ends [(7,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x9000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 8, .inr (ends [(7,0x9000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x80800000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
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
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 7,
  .inl 7,
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 592, 644]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 592, 644] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_592_644


namespace E19OutsideThreePart52_76_644_2312

private def tables : List (Nat × List (Nat × Nat)) := [
  (58116037809152, [(19,0x401c002006200801820001601010150010050404014084005008201300010490100122008448401011200404440200c400813040200c040052880100a10)]),
  (17843720040963, [(23,0x3c0010068000118800105400041480200510002141001050084013001004880021210020482020120280045020011200803080200c100883010010c028002902000a200042842000a02)]),
  (53584457117957, [(18,0x807000009a0000260100814802005080201408080500804122001048200412022004500005110000b080040c040403008800a400402880200a02)]),
  (45238391417222, [(16,0xe80040188010060080614200085040009402010490000322040048400032022004500008c100803010020a200082840020a02)]),
  (5885086734472, [(21,0x201c0000161002018040025400081480200510008142002050200814040205008005240400488100121040048080091202004440004c10002300a000a401002880080a10)]),
  (88396143307017, [(21,0x101c00010680010188004060100218020025100201408002501004524001048800412100104820003140000c4800031108003200020c100803011008a400282880004a02)]),
  (73713322152846, [(15,0x11880040610001980400150800054100025011001240000c88100114020044800211102003200808c401002880008a02)]),
  (102349143681807, [(21,0x41880000e080003804000e009001480080510100141000950110014020014900101210040482008114020044800051100083200840c400803042000c020202900400a20)]),
  (103079769492369, [(15,0x801a0010060808018040086008401420440504011140401048200811408004480080c800203010010c020102900100a10)]),
  (107351534736531, [(21,0x418400206010061802800520200142000850420014044004c0002122000148210011200024440002c801003100002c201003010020c020022900080a200202840080a02)]),
  (19917374762388, [(22,0x200620200184080060820018048016008005500040520000344000850201014040804c0000520800448082011400804480040c800103100040c20000b010800a400202880410a10)]),
  (84806785874197, [(16,0x86200009840001608000342002050400034024004c00401220100484008120810048080091400013201000c04000a900008a10)]),
  (33386270360470, [(18,0x400620108582040060410418020805200003408020500801124000148808812080204500002c808803102000c200103042000c020102880004a02)]),
  (56370601695256, [(21,0x10018202006040005480080508002141000850200214040085008003300000c90080121004048200111400044480100c800013080002c100413010014a400042880800a02)]),
  (55148055449759, [(16,0x168020018208006012001802200520080142010050400034080014c0040121040048090011204003101000c101003008400a02)]),
  (29176271756451, [(18,0x406200021820010604010180401054008014801005010005300004484000320240045000051200014441000c80000b101000c20200301000ca02)]),
  (44672629656356, [(11,0x118100046010021802008540000344000250080212200404840002c200803040208a02)]),
  (36891803230246, [(17,0x588000160800058104006008003500000d100003404008488002121001048200412020204481000c801003040800c040403008100a20)]),
  (57849613943849, [(17,0x98800406101001810020520101142002050100054020804c0001122008048410012020084480008c400803040010c020402840010a02)]),
  (101230831796780, [(8,0x8604000340801049000092200104808002c800402900100a10)]),
  (56715462812077, [(11,0x218404006040081420002504080120801048084011100823040200c020102900008a20)]),
  (52917093544622, [(3,0x34020404440004a02)]),
  (36096249144495, [(8,0x10620004180410054002012081004440100c40400300a000a10)]),
  (54065791382448, [(11,0x401a002006100003804100502010124004045000411100803101000c200043040400a02)]),
  (44861281051697, [(9,0x5840001608080144001048404012020804440400c10000a840002a02)]),
  (91436252406834, [(10,0x80610008181002060082015002004901001210000b200020c40000b080400a10)]),
  (28214449818421, [(3,0x2001840000d009000c20)]),
  (193719229238, [(8,0x10680002184002054000212408004820008c808003040020c02)]),
  (97106588345914, [(6,0x168001014040045008080c80000b100010c20)]),
  (28331828879423, [(3,0x401a000805400020c40)]),
  (18993042694338, [(5,0x1018400016040081500000b008010a40)]),
  (88670107500995, [(3,0x801440000c440020c20)]),
  (81715293071557, [(4,0x20060400054400203080040a40)]),
  (41559053772895, [(3,0x9810000d100201300)]),
  (73204683509344, [(4,0x2061000215008004900008a02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(14,0x9)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(16,0x9000009)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x9090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(14,0x90909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(16,0x90000090909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x9090909090909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x90909090909090909)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 8, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 644, 2312]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 644, 2312] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_644_2312


namespace E19OutsideThreePart52_76_644_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 644, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 644, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_644_6400


namespace E19OutsideThreePart52_76_656_2066

private def tables : List (Nat × List (Nat × Nat)) := [
  (21646711532033, [(32,0x207002021900040608008148002050800814100025010081402a00490001122000148200052042004500021110000c4208010c000242110010502004108004c800083100204c080013010080b001002880200a0820828120009208002422800904000a300800884)]),
  (98245776249347, [(29,0x3c00000e200041500010520080944001050084013001004880081208080480a001140800448200110880044128011022004210108d000803080200c048002902000a208042822000a04010250000892000224200109040302300080884)]),
  (10802732470917, [(24,0x268000098800026080009808080520020142008050400114080805008005300000c81100111000144100810c00084140002c200143010100a20020250001092002024200409044402300100884)]),
  (3463392046214, [(28,0x106400081820100601006142000850400294020104900003220000c8200032042004502001108001441020108440041400090420023200008c400063020280c040082880010a08402281008094020224800409080012301000884)]),
  (82249776435719, [(26,0x8700200988010050800054102084c010012204004808a011202004410801102000c2100050500104108008d000403200020c400043080004c080083010018a2004028100109200102420200904000a300200884)]),
  (30074342552840, [(32,0xa070000099000806200201804002540080144002050800814080014901001220200481100120204244808011100024410009102001430000308401041400050420083400008c800023080008c04000ac02008a401002880404a080202500002908040a410108884)]),
  (9231306270985, [(25,0x101c0004068008019001006080101808002510020140800250100052400104881001204000c500003120000c4100031020014302000c800803011408a400082880008a0400825000809202002420220884)]),
  (17601335593357, [(30,0x4007000005880080601008148002050802014101004c00009240002488020120800248102012021804480401110100442040110410044082010c000441422010420013100002c201003020004a200402820200a04800250080092000124200808c0)]),
  (109207009997710, [(27,0x3a00004620010184000460100054100015020005404000cc01001240200c882001140800448002111084044110010c000242110010420803400040c40002b020040b001002880400a0840028102029200802420006884)]),
  (82191201325457, [(30,0x200680100190000162008018080046010101480040508100141000450101014028004c010012084004810201202800448200111080044200050c040042100810500084108004c084002c00010a400402880100a04001250100090840024100028c0)]),
  (23508928864277, [(27,0x2188000861000318080206010101480000d04000924010048804812081004808081120400444001110840044080810c004042100810424003200800c08000a900100a200402820100a0410024804009080042300040884)]),
  (32797465707414, [(28,0x4007000801a00100640100184042060810018084006010003408020500801124020148800812042004808081140100444040110810044100110c0a003400402c808003102000c208003022000c040012c00008a0800124100028c0)]),
  (110552487186713, [(28,0x10700002150001052000414200105020041402200488001120840048100052020084500021120200442002110408043010010841003400120c800202c00080a400102880040a080042810400940100248040090801024100208c0)]),
  (53067508746523, [(31,0x2001820004602000380408052010114400805080201410000d0102014020024c00009240010488000920400448084011201044440501108001430001108440041410010420083200020c040102c00004a204002820400a0404025000029080402300800884)]),
  (103773274506268, [(29,0x3a00000e200003840000e0200098040205200009440020508080141002050100814020104c002012400024880005202010444004110801044101010c00084210020c800083080200c040202880004a0802028102009408002480040884)]),
  (45758852446497, [(26,0x4006800821880000e0810018084006010801480010508008141000850080212080024500009110040442020110408042120010428003200002c408003020800c040802c00080a4004028808009400402480020884)]),
  (11584085712035, [(26,0x4062001418200506020101804010540080148010050100053004004900201204000c808005120400430020108440041420410420103401000c80000b101000c202003010400b00004248001090820024120008c0)]),
  (35882979150116, [(27,0x40180800854000034400025040401408002501000324000848800051200204420201104020440a001084000c1400030420013400400c40000b080004c080013010400b00000a880080a0800228100089401002300100884)]),
  (81398444762150, [(21,0x219000806100005820000d2000034408005040401404000d008041300010480810114002044801011100024210800c402003080010a20002281002090802024100408c0)]),
  (50410452892711, [(27,0x984000260200215004005080021410008501002140210048804012081004810401202020448080110402044081010c000142108010504003400400c201003020200c040802c00200a400012880100a080402480020884)]),
  (29983639635497, [(11,0x38804006010041408020501004120800844081010500023100040c202002c004008c0)]),
  (5056825723691, [(15,0x8019000016100801820021540100148002051000032040084808100c800023020200a0802028100809400102480100884)]),
  (73468909659311, [(18,0x2006200081820010602004180410054000114401004c0002122000848204011401004441000c800403101000c204003020080a400012480080904)]),
  (101327545418290, [(11,0x2190002062002018400025081001208400481080114020041408010420043080800908)]),
  (26610720400819, [(16,0x16800005880800520000944080050802012042004440021084100414000904200a3400080c800083080020c0800224104008c0)]),
  (83655913415476, [(18,0x2680000982008060100814100205010101208040448010110204041400050422003400004c400803080200c0820028100109040402300010884)]),
  (107945858751286, [(19,0x41a00001640002184001060800815004005200021440400508200120800144080810500084108020c200083020004c04000ac0000290800824100048c0)]),
  (44099315569975, [(5,0x201a0000160204011020084210080904)]),
  (37075694660920, [(6,0xe4008014108004820100c200012900080884)]),
  (28589520145337, [(7,0x10018081004820003110000c408400d000403100040a04)]),
  (19948006583359, [(16,0x106100003820000e0202015008005081001408100482040120200844800211020044140200d002802900010a080012811000904)]),
  (85635714253251, [(3,0x20018200025020021042)]),
  (2617258586827, [(3,0x10018201004c00080a40)]),
  (29433864112461, [(6,0x20610000348020050200093000803400400c80)]),
  (2928182702414, [(3,0x218200404408401084)]),
  (35957533939023, [(7,0x9a0000154000210c004042100030500203200002884)]),
  (4755791129812, [(3,0x2018200205020005084)]),
  (63577079454293, [(3,0x118200105100020d00)]),
  (4148044696152, [(4,0x80068000215004003100400940)]),
  (70447308966745, [(3,0x9a000805401000920)]),
  (100341755460970, [(3,0x814081004c02000a40)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 656, 2066]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 656, 2066] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_656_2066


namespace E19OutsideThreePart52_76_656_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (38647764124806, [(14,0x106400081820100604040180400850800214100025008841240000c880003208000b400008c100043020280c04)]),
  (57338026594951, [(13,0x200988010051006014201005020401404100500802130001049010012200023400020c800043080200c04)]),
  (9231306107145, [(12,0x20064001018100406020009440080502000940401049000412204004812000c800083040200c04)]),
  (52820266025228, [(18,0x26400021880008602008150080050808014102005020801404080490200122008048201012040013400004c800803100004c100803020200c04)]),
  (47288216752525, [(15,0x588008060100814200805040081408020500800930000249000092200804820004c401003080002c100023020400c04)]),
  (58918447589391, [(17,0x5880001608000381080160200038044005401201440400508102540440050082052400084810020c802003100200c102003020004c04)]),
  (64611895005585, [(16,0x40064004018202006020011804040520040142040050401014080045012001300400490100122040048210012040203040400c04)]),
  (23437682788498, [(15,0x38100086020401480020508040141001050120014020044c0100124001048800412080804810004d008003200080c04)]),
  (63091431350293, [(10,0xa6100081804040520000341010048804812080804811000c804003020008c04)]),
  (48979836084505, [(12,0x2060801018100085400041480010502002130002048800112084004810400d000083200880c04)]),
  (3901407500571, [(16,0x4006102001820800604001180808052002114400c05020003404080500800930000249000112200024810020c800403100020c04)]),
  (59792809395228, [(13,0x3840000e02000980402052000094400205080801410020501004130008049000092200083200020c20)]),
  (6632263731998, [(10,0x16040011804008540100140800250104012200404820200d000013200020c20)]),
  (80539240015135, [(11,0x200190080060820018108006010401410200501100124000148810012080023100040c20)]),
  (72147190219041, [(8,0x400604100180420052000214020484822000c800203102000c08)]),
  (45888052402722, [(13,0x818408046080201500000d20000342001050100034020804c0040122000248204012040043400400c08)]),
  (13233353149347, [(10,0x1060400098080406010041500100520040140840049000092080104811000c20)]),
  (53475165194532, [(10,0x86200021810008540000344000250400212200804810004d00000b080004c08)]),
  (62506154437671, [(9,0x98400026020021500008500840122010048204012040043080200c04)]),
  (30533661328169, [(5,0x381002051000054024004810200c20)]),
  (4132636724010, [(5,0x8184000150404014080043400010c20)]),
  (74579156051119, [(10,0x10620200184010054000114801004c020012404003200100c404003081000c08)]),
  (4729106749617, [(8,0x16100011420004502001140210048808012081003040100c04)]),
  (96979469798963, [(7,0x5840001608000944080050102012040083400080c10)]),
  (38026583519668, [(7,0x982000260400814104004c004012040013200040c20)]),
  (38676626202166, [(6,0x1640100148000851002012208004810800c08)]),
  (71730702877245, [(6,0x80064000094020084810040c804003100040c20)]),
  (53911018640320, [(12,0x8464010018400086040201500001520020130004049000112082003100204c202003040200c08)]),
  (15267161998659, [(9,0x2001900002620040182080060408114400404820100c800043040100c04)]),
  (71666521841734, [(4,0xd1000812080403080008c08)]),
  (91073120780621, [(4,0x40060100034800024c00200d00)]),
  (108481298968910, [(4,0x460200214402004820040d00)]),
  (97530721866959, [(3,0x34401004c00800c08)]),
  (9950670295511, [(3,0x20019004005008100c10)]),
  (18202139927261, [(6,0x1640040180480051000813000204880020c20)]),
  (24276417120992, [(5,0x8180480051000413000084820040c10)]),
  (54817879919208, [(3,0x10019000045020100c20)]),
  (5638758505453, [(3,0x10018040105100080d00)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 656, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 656, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_656_2562


namespace E19OutsideThreePart52_76_656_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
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
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 656, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 656, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_656_3328


namespace E19OutsideThreePart52_76_776_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 776, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 776, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_776_6160


namespace E19OutsideThreePart52_76_784_1344

private def tables : List (Nat × List (Nat × Nat)) := [
  (98440727309057, [(32,0x40608010181000260120014800225010005280a004900005220008448000310800244108010c04004240009084200410800cc800013080004c100803020028c021002880208a082002812000920800242080090480224080028c000222408008840202140008812),(1,0x2001900)]),
  (65226067685891, [(29,0x3c00000e20004148001050084112801004880201202c004482001108800441080110200442400210500803080200c100803010010c028002a02000a408002880010a088002811000a02002248000890800224110009020102301000812)]),
  (109016105626758, [(32,0x1006100401810100601006142000850400094020804a00041240000c882001208000c81000320200144200051040104240201084000b080008c100043020202c04000b00a000a800082881000a0400828088029200102420002904000a4080088904002210008850),(2,0xe800441900)]),
  (91646993701640, [(24,0x20700020180402050100032804004880011208200481100120200244800111080024410021102000c2400030844003200008c028002900400a201002820002908000a4100108900402210010850)]),
  (55655153587086, [(19,0x200190004061000118100105200005420001501000322002048208011201004408800c802003040004a800202880400a0808024202009020012210100850)]),
  (6690034975503, [(29,0x3a00000e080003808001600804148000150110014020404a000052400404820101204002480800512002044100410900104210200c102003020010c048003008080a401002880080a04400242001090400124080208900042210100850)]),
  (67981596000402, [(25,0x841810100520000341011050104014020804a00201240010488004120880048080111208003200008c200013040008c048002a00010a40000a880002a08002280840890802024102009028022240080884)]),
  (35981596729621, [(29,0x218800026100021810008602008180404052000034200205040003408000d0080092400204820401202020448001110801044080810c00404240040c804003081000c080023010002a400402880100a0210024200109020102210800850)]),
  (88357162779542, [(32,0x400620001184042060810018104006008021410000d0200814022004a000112400014880881204020442040110400443000810900084140002c808003082000c108003022000c048003008010a800042880008a0802024800109080012410004902000a300010812),(3,0x1001c004006801001900)]),
  (106943268526615, [(28,0x10640004188001060800418080126010041802100520000942004050200052040014809001108000c4104090c0004424040108400841400090424003008200a80000a880010920001242100090280022400088840202141000812)]),
  (2906848794648, [(18,0x162010018204006020201420008504002140208048200032041004300100c800013080004c040012900800a0802024100208900102212000850)]),
  (32487186784537, [(16,0x200700000990001052000414080014a0020124020048800052020083202000c100202900080a0801028084009040082210002850)]),
  (30277606979867, [(30,0x80700200182080060400118080805080101408000d0102014020024900041220002481001120210044800211020084108020c800083010200a404802820600a040802808004920010242020090401024081008c008022408008840202140002812)]),
  (24058672985116, [(26,0xe100003804000e008081480020508080141008049000092200014808401120010442004110404043000090900084210020c800083080020c080102a00080a200012822000a0201022400408840802142000812)]),
  (89619594296097, [(28,0x107001001a0000862010018084006010003420004500a00124000848202011040024408201084004410a000c20000b042000c080023010200a800802900200a200022810200a02040248040090810024080208c00022210040812)]),
  (79856363227940, [(16,0x2700002180200250201012800404900401208000c3020010908004210003050001320000292001024104008908002140020812)]),
  (10742452486953, [(12,0xe400009880000e100009480020504008140400844081010c00404140004a040202410008812)]),
  (72947037184684, [(17,0x21c0000862000218400086080009808000d02000940401048100091020043080010c100023022000a4002028080809202002408200890)]),
  (23252044054830, [(14,0x10062008018082006010003410000d0200114040084881000a0800128080809080202410040890000a140040812)]),
  (92550778396079, [(6,0xe00800948004050104011020042420080890)]),
  (11326176469169, [(11,0x11420200502080128004048202011204004300100c801003040002a400102810400812)]),
  (48060789493171, [(8,0x1610000582010050204012080804810020c040202480010812)]),
  (27580870730548, [(14,0x270000098800026080009802200508008141002050101012080404480020a8020028100029080802140200812)]),
  (82657225513782, [(23,0x41a00008610004182001060090014800045020081404400500a0012808004902001220800482200120408044800091022003021000a04400280800290800824100208900042142000812)]),
  (88625241396535, [(9,0x801a0000160200812800204300100c200022a00020a02000a410008890)]),
  (35744935726009, [(10,0x4006401001808400601100180204050404012801004820040a400402810010812)]),
  (109481077094590, [(7,0x1001900000d0400811020023200020a408002810200890)]),
  (1327851112769, [(5,0x21c000206200011408000a810010890)]),
  (107791091802178, [(3,0x1018020013080800a04)]),
  (74443368014788, [(3,0x118402003200002a04)]),
  (2617330414283, [(6,0x40060800058022005040008c800402810002890)]),
  (80306308821326, [(3,0x119000085022000a04)]),
  (67356932117840, [(3,0x818020103200008a40)]),
  (59514588056915, [(3,0x21820000d040080a02)]),
  (50905231502164, [(3,0x4019000015010002a02)]),
  (31754894793330, [(3,0x10014080103080004a04)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0xb0000000b00000b0b0b0b0b0b0b0b0b0b0b0b0b0b)] []), .inr (ends [(22,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 9,
  .inr [.inr (ends [(32,0xa00000a0a0a0a0a0a0000000000000a0000000a0001010a0a0a0000000a0000),(3,0xa0000)] []), .inr (ends [(32,0xa00000a0a0a0a0a0a0000000000000a00000a000001010a0a0a0a00000000),(2,0xa00)] []), .inr (ends [(32,0xa00000a0a0a0a0a0a0000000000000a00000a000001010a0a0a0a00000000),(2,0xa00)] []), .inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inl 9, .inr (ends [(30,0x10100000000)] []), .inr (ends [(30,0x1010000000a)] []), .inr (ends [(30,0x10100000a0a)] []), .inr (ends [(30,0x10100000a0a)] []), .inr (ends [(30,0x1010a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 0, .inl 0, .inr (ends [(17,0xa00000a00000a0a0a0a000000000a0000)] []), .inr (ends [(20,0x0)] []), .inl 9, .inr (ends [(16,0xa00000a00000a0a0a0a0a0000000000)] []), .inr (ends [(16,0xa00000a00000a0a0a0a0a0000000000)] []), .inr (ends [(16,0x0)] []), .inl 9, .inr (ends [(11,0x0)] []), .inr (ends [(11,0xa)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(13,0xa000a0a0a)] []), .inr (ends [(11,0xa0a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 9, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 9],
  .inr [.inr (ends [(32,0xa000a0a00000a0a0a0a0a0a0000000000000a00000a000101010a0a0a000000)] []), .inr (ends [(32,0x10101000000000000)] []), .inl 9, .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x1010100000a)] []), .inr (ends [(29,0x1010100000a)] []), .inr (ends [(30,0x101010a000a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inl 9, .inr (ends [(16,0xa000a0a00000a0a0a0a0a0000000000)] []), .inr (ends [(17,0xa000a0a0000000a0a0a0a0a0000000000)] []), .inr (ends [(16,0x0)] []), .inl 9, .inr (ends [(11,0x0)] []), .inr (ends [(12,0xa)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(12,0xa000a0a0a)] []), .inr (ends [(12,0xa0a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inl 9],
  .inr [.inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(30,0x101010100000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(20,0xb00000b0000000b0b0b0b0b0b0b0b0b0b0b0b0b)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 9,
  .inr [.inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x101010101010000000a)] []), .inr (ends [(30,0x101010101010000000a)] []), .inr (ends [(31,0x10101010101000a000a0a)] []), .inr (ends [(30,0x101010101010a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0xa00000a0a00000a0a0a0a0a0000000000)] []), .inr (ends [(17,0x0)] []), .inl 9, .inr (ends [(12,0x0)] []), .inr (ends [(11,0xa)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(12,0xa000a0a0a)] []), .inr (ends [(11,0xa0a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inl 9],
  .inr [.inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x10101010101010000000a)] []), .inr (ends [(30,0x10101010101010000000a)] []), .inr (ends [(31,0x1010101010101000a000a0a)] []), .inr (ends [(30,0x10101010101010a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inl 9, .inr (ends [(11,0x0)] []), .inr (ends [(12,0xa)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(11,0xa0a)] []), .inr (ends [(12,0xa000a0a0a)] []), .inr (ends [(11,0xa0a0a0a0a)] []), .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 9, .inl 9, .inr (ends [] []), .inr (ends [] []), .inl 9],
  .inr [.inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0xb00000b0000000b0b0b0b0b0b0b0b0b0b)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 9,
  .inr [.inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0xb)] []), .inr (ends [(12,0xb)] []), .inr (ends [(12,0xb)] []), .inr (ends [(13,0xb)] []), .inr (ends [(12,0xb)] []), .inr (ends [(7,0xb0b000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 9, .inr (ends [(26,0xb000000000101010101010101010101)] []), .inr (ends [(26,0xb000000000101010101010101010101)] []), .inr (ends [(26,0xb000000000101010101010101010101)] []), .inr (ends [(26,0xb000000000101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0xb0b)] []), .inr (ends [(12,0xb0b)] []), .inr (ends [(13,0xb0b)] []), .inr (ends [(12,0xb0b)] []), .inl 10, .inr (ends [(7,0xb0b000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 9, .inl 9, .inr (ends [(26,0xb0b000000010101010101010101010101)] []), .inr (ends [(26,0xa0000000a0a0a0a0a000000010101010101010101010101)] []), .inr (ends [(26,0xb0b000000010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0xb0b)] []), .inr (ends [(13,0xb00000b0b)] []), .inr (ends [(12,0xb00000b0b)] []), .inl 10, .inl 10, .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0xb000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 9, .inl 9, .inr (ends [(26,0xa0000000a0a0a0a0a000001010101010101010101010101)] []), .inr (ends [(26,0xb000b0b000001010101010101010101010101)] []), .inr (ends [(26,0xb00000b0b000001010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0xb000b0b0b)] []), .inr (ends [(12,0xb000b0b0b)] []), .inl 10, .inl 10, .inr (ends [(6,0xb000000)] []), .inr (ends [(6,0x0)] []), .inl 10, .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 9, .inl 9, .inl 9, .inr (ends [(26,0xa0000000a0a0a0a0a000101010101010101010101010101)] []), .inl 9, .inr (ends [(26,0xb000b0b0b000101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0xb0b0b0b0b)] []), .inl 10, .inl 10, .inl 10, .inr (ends [(6,0xb000000)] []), .inl 10, .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 9, .inl 9, .inl 9, .inl 9, .inl 9, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 10, .inl 10, .inl 10, .inl 10, .inl 10, .inr (ends [(7,0xb0b00000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 9,
  .inl 9,
  .inl 9,
  .inl 9,
  .inl 9,
  .inl 9,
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
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inl 9,
  .inl 9,
  .inr [],
  .inr [],
  .inr [],
  .inl 9]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 784, 1344]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 784, 1344] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_784_1344


namespace E19OutsideThreePart52_76_2128_4240

private def tables : List (Nat × List (Nat × Nat)) := [
  (101858124503808, [(13,0x801c00020640003182000260201015000045100401420100502004124008048802012040804808111108)]),
  (92198462304771, [(14,0xf000011808008601004150000251004012401004880081208080480a02114080044820011088044412001102)]),
  (97901133071494, [(8,0x16400401804008510004142000850200032080804810801140)]),
  (1658843634440, [(12,0x20700004182000254008014400205011001240400482180120441048080091200024410021102)]),
  (112014143301897, [(12,0x40700040182004060200218020025100201408010490004122002048100031401004480003102)]),
  (39388021646222, [(6,0x10600800322002048220011408004480101104)]),
  (47921183860751, [(8,0x1006080005802400540020144004048200212040204500081108)]),
  (20618541878161, [(8,0x400640080180420060084014200045010041208001480a001108)]),
  (67489472094485, [(6,0x8006080081804000d0204012020024500081120)]),
  (58161797333910, [(5,0x100180200449000052201004420401104)]),
  (9022884419608, [(5,0x100180808050800214042004808011140)]),
  (105602561499417, [(3,0x414080014808021104)]),
  (12385578518811, [(3,0x2014200024810801102)]),
  (91389121608481, [(4,0x1050800212080204410009102)]),
  (35582278481954, [(4,0x40060082015000104900041220)]),
  (40274583145252, [(3,0x20014202004808201104)]),
  (1383293557032, [(3,0x4018020015080041204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(7,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(7,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(7,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(7,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(7,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2128, 4240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2128, 4240] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2128_4240


namespace E19OutsideThreePart52_76_2128_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2128, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2128, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2128_6146


namespace E19OutsideThreePart52_76_2308_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inl 7,
  .inl 7,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2308, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2308, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2308_4612


namespace E19OutsideThreePart52_76_2312_2564

private def tables : List (Nat × List (Nat × Nat)) := [
  (65262855003136, [(16,0x10070008018802006080003802040540040141010050210014020804c00041240400488020121004044800111100803100004c10)]),
  (36672588493315, [(16,0xe2000038100105400041480002510002141001050084013001004a00401220020482020120280045020011200803082000c10)]),
  (91517608276229, [(11,0x201c0002052008014200805020201402010488004120801048088011400014440002c20)]),
  (99583417920646, [(14,0x87000401810008510004142000850200214020804a00041240000c882001208000c8088011408003200010c20)]),
  (4235819293448, [(14,0x207000005840002540080144002050108012806004881001210200482180120200244808011101003200004c10)]),
  (23503482431753, [(14,0x4070000218020025100201408000cc0004128001049000412200104840041208000c502000c800803080020c10)]),
  (76771416988558, [(15,0x11880040610040180200150400054080015010003300000c880081208100480a00114080044800211108003200008c40)]),
  (58918451161871, [(17,0x41880000e080003802080510100141040950110014020404a00005240200488010121004048200811400014440020c800103100200c10)]),
  (67895397403537, [(9,0x98100086008401420004501020128001048200811408004480008c40)]),
  (66939721916693, [(18,0x86200009840001608008180204052000034200205040003408000d0090013001004880401210020482040120200245000811204013200080c10)]),
  (10846281991062, [(16,0x40062000818204006041041802080520000340804050100814022004a000112400204820081140000b202200c400023080040c10)]),
  (29707350876824, [(13,0x1005880400608080181000152002014200085020201300000c880801210000c808100c800103100004c20)]),
  (82515007772953, [(11,0x20184004060400215000105200041420010502000528000148080211200083200010c40)]),
  (49035912493857, [(9,0x415002005200041420008500808121000148200211100203100004c20)]),
  (28967986903074, [(15,0x81840800608004180208054000034100105010401280010488040121011048204012020804480008c801003080400c10)]),
  (19849372999718, [(11,0x58200016041001802000d400003440000d01002122001048080811204003200400c10)]),
  (82616809521838, [(12,0x20062000058404005200021420000d0400034084004c000092800014900008c808003082000c10)]),
  (50908595232945, [(16,0x4006200005840000e080005810200510001142000450220014020804c0080128010048082011200104440100c800203080400c10)]),
  (84710342009906, [(5,0x942008050100213000083100002c20)]),
  (45287385830835, [(6,0x1600a00148080050820014042004440020c20)]),
  (89686047499060, [(9,0x9820000e040081500020501040130000849001011204004440200c10)]),
  (17786039474998, [(3,0x418024005082000c10)]),
  (90951764782264, [(8,0x206008801480200508001140401449000052200044480100c20)]),
  (48949812677561, [(7,0x9c0000860808014801004a00011240000c440200c20)]),
  (64605972550076, [(7,0x201810000d08100124008044808011100083200010c40)]),
  (19302317105218, [(3,0x81500000c902000c80)]),
  (49637444714947, [(3,0x20018400105200003110)]),
  (75956519918797, [(3,0x8014801004440008c10)]),
  (66056919615072, [(3,0x215008004900002c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0xb0000000009)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(15,0xb0000000009)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0xb0000000009)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0xb0000000009)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 8, .inr (ends [(10,0xb0b)] []), .inr (ends [(9,0xb0b)] []), .inr (ends [(9,0xb0b)] []), .inr (ends [(9,0xb0b)] []), .inl 10, .inr (ends [(4,0xb0000)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2312, 2564]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2312, 2564] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2312_2564


namespace E19OutsideThreePart52_76_2312_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2312, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2312, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2312_6208


namespace E19OutsideThreePart52_76_2320_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (106492147020291, [(11,0x3c00000e20000984000251000414021004c0040128002048208012040804808009140)]),
  (38098008343686, [(14,0x2006100401804002600804142000850400294020014c002012800104900003210000c8208011400023200008c40)]),
  (79552365796104, [(9,0x1180808060100095002005100081404000ca010012102004811001202)]),
  (36697621965065, [(16,0x407000081880040602080180420060080094400805020009404000cc00041280010490004121040048100031408003200080c40)]),
  (53127622091662, [(10,0x462001018400046020401802001504000540800150104012028004500200c80)]),
  (55617689725327, [(13,0x201840000e020003804000e00900150000150110014020404a0000524010048400212040083200800c40)]),
  (4762628358290, [(15,0x10018400106020401480020508000341001050102012804004900041210010482020120408048090011404003200008c40)]),
  (66939722047765, [(14,0x86200009840008602008180404052000034200205040003408000d00a00121012048204012020024501000c80)]),
  (27925220197270, [(16,0x400620100184040060081015000805200101410000d0200814022004a0080121020048200092040104808081140000b200200c40)]),
  (26604332947480, [(11,0x58804006020009804020600800548008050800214020804c00003240000c810100c80)]),
  (82515007791385, [(3,0x20018800105080005300)]),
  (75429022350113, [(9,0x218800406021001804002540080148001050800093000084820002c40)]),
  (20936376999075, [(5,0x1018800406010401404000c808002c40)]),
  (49259352793265, [(3,0x8014401004808020c80)]),
  (27715739289907, [(5,0x4018800016102001404000c820400c80)]),
  (72615733764404, [(4,0x261000814080405011001300)]),
  (61920781682741, [(3,0x34048004820010c40)]),
  (29328254580793, [(3,0x10018022005200100c40)]),
  (75617287576127, [(3,0x818040045040401202)]),
  (67848308787521, [(5,0x8188008060080034200804900008c40)]),
  (71545859614786, [(6,0x8610010180201052000814041004c00401208)]),
  (46046785110467, [(6,0x800620080150020051000092400404820100c80)]),
  (38112147562693, [(4,0x260108018020015100003208)]),
  (44076649721931, [(4,0x40062010018082005040401300)]),
  (35206737054412, [(3,0x1018801005040009240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 8, .inr (ends [(15,0xb00000b0b0000000909)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 8, .inr (ends [(13,0xb00000b0b0000000909)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 8,
  .inr [.inl 8, .inl 8, .inr (ends [(9,0x909090909)] []), .inr (ends [(10,0xb0b0b0b)] []), .inr (ends [(9,0xb000b0b0b)] []), .inl 10, .inl 10, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inl 10, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2320, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2320, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2320_2592


namespace E19OutsideThreePart52_76_2562_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2562, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2562, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2562_5128


namespace E19OutsideThreePart52_76_2564_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2564, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2564, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2564_4616


namespace E19OutsideThreePart52_76_2568_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (64543447981056, [(7,0x801820001601002142010050404014080404c00201240)]),
  (4606696696065, [(10,0x80064001018200406040009804100600808142080050420014080014a00005240)]),
  (81751389051656, [(7,0x5840080601000950020051000032804004881001210)]),
  (107066365088137, [(10,0x20064001018400406080021802002510000942008050200033000104a00041210)]),
  (106458230940558, [(4,0x4061004018020015040003300)]),
  (91833583864464, [(4,0x1064000098400405040021280)]),
  (3447417476243, [(4,0x260401014208005021001300)]),
  (49053241453588, [(6,0x2601200180200154000034400804c01001220)]),
  (13063652155669, [(5,0x4180240054000812800204900401210)]),
  (1536949027734, [(5,0x8182010054008012800044900021210)]),
  (67296996925464, [(3,0x119000085040003240)]),
  (41522636654875, [(4,0x20060400114400024c00005280)]),
  (12237036637476, [(4,0x460400215000404a00005220)]),
  (66078529882795, [(3,0x118100015400041240)]),
  (103681585915183, [(3,0x418041005400801240)])]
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
  .inr [.inl 2, .inl 2, .inl 2, .inl 10, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inl 2, .inl 8, .inl 8, .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inl 2, .inr (ends [(4,0x0)] []), .inl 10, .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0xb000000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 2,
  .inl 2,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2568, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2568, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2568_3200


namespace E19OutsideThreePart52_76_2576_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (73889162599424, [(6,0x200620080182000260200814801005040101300)]),
  (19630694871555, [(5,0x388008060080414802005100401300)]),
  (54771618296069, [(4,0xe0102014800805040801300)]),
  (35571900685064, [(4,0x460202018042005101001300)]),
  (75912395740046, [(4,0x4061004018020015040003300)]),
  (74511587776808, [(3,0x818408005200005300)])]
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
  .inl 8,
  .inr [.inl 2, .inl 2, .inl 2, .inl 2, .inl 8, .inl 8, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inl 2, .inl 2, .inl 10, .inl 10, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 2, .inl 2, .inl 2, .inr (ends [(6,0x0)] []), .inl 10, .inr (ends [(5,0xb000000)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 2,
  .inl 2,
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 10,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2576, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2576, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2576_3328


namespace E19OutsideThreePart52_76_2576_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2576, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2576, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2576_6152

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H1_R1_H4_R1_H1_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 76, 274, 2240], [52, 76, 274, 6400], [52, 76, 530, 2192], [52, 76, 592, 644], [52, 76, 644, 2312], [52, 76, 644, 6400], [52, 76, 656, 2066], [52, 76, 656, 2562], [52, 76, 656, 3328], [52, 76, 776, 6160], [52, 76, 784, 1344], [52, 76, 2128, 4240], [52, 76, 2128, 6146], [52, 76, 2308, 4612], [52, 76, 2312, 2564], [52, 76, 2312, 6208], [52, 76, 2320, 2592], [52, 76, 2562, 5128], [52, 76, 2564, 4616], [52, 76, 2568, 3200], [52, 76, 2576, 3328], [52, 76, 2576, 6152]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_76_274_2240.close
  · exact E19OutsideThreePart52_76_274_6400.close
  · exact E19OutsideThreePart52_76_530_2192.close
  · exact E19OutsideThreePart52_76_592_644.close
  · exact E19OutsideThreePart52_76_644_2312.close
  · exact E19OutsideThreePart52_76_644_6400.close
  · exact E19OutsideThreePart52_76_656_2066.close
  · exact E19OutsideThreePart52_76_656_2562.close
  · exact E19OutsideThreePart52_76_656_3328.close
  · exact E19OutsideThreePart52_76_776_6160.close
  · exact E19OutsideThreePart52_76_784_1344.close
  · exact E19OutsideThreePart52_76_2128_4240.close
  · exact E19OutsideThreePart52_76_2128_6146.close
  · exact E19OutsideThreePart52_76_2308_4612.close
  · exact E19OutsideThreePart52_76_2312_2564.close
  · exact E19OutsideThreePart52_76_2312_6208.close
  · exact E19OutsideThreePart52_76_2320_2592.close
  · exact E19OutsideThreePart52_76_2562_5128.close
  · exact E19OutsideThreePart52_76_2564_4616.close
  · exact E19OutsideThreePart52_76_2568_3200.close
  · exact E19OutsideThreePart52_76_2576_3328.close
  · exact E19OutsideThreePart52_76_2576_6152.close

/-! Erdős 19 degree-five star branch. -/
