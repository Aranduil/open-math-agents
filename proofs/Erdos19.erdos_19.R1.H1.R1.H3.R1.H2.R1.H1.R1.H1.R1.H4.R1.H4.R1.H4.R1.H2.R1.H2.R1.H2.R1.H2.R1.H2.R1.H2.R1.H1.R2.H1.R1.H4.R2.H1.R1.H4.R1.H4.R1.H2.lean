import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H1_R1_H4_R1_H4_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_76_208_2312

private def tables : List (Nat × List (Nat × Nat)) := [
  (22379473940995, [(23,0x3c00000e200041500010520000944001050084013001004a004012401004880401210120482020120280045020011200803080200c040202a02000a408002880010a108002812000a02)]),
  (53019713606277, [(18,0x8070000098800026080081480080508020141008050202014020104c0004124001048400032040014501001110000b080800a400402880a00a04)]),
  (44145322263686, [(20,0x1006040401804018508002141000a5008201280010490000322040048400032082004500010c400043080018c100803010010a800082880020a104002810020a02)]),
  (2582257081096, [(19,0x281c00080620000584008060100095002005100081404000ca01001220400484080120440048081011202004440020c200012a00400a401002880080a10)]),
  (91123447539977, [(14,0x860080094400805020009404000cc000412200104821001204000c502000c800083041008a400082880008a04)]),
  (75122149516174, [(19,0x11880040610001181000660100054100015020005404000cc00003220020482100114080044800211108023200008c400012a00400a401202880008a02)]),
  (98498719655951, [(21,0x41880000e040003804001600920144000950110014020404a00005240040484010120804848102011400014440020c802103100200c100082a00400a200202810080a02)]),
  (21240270080018, [(23,0x401c002106040401480020508000341010050200414040804c0020128040049000412200804840041208080481020120200444800031100013200004c20000a900400a200102840002a04)]),
  (81237584158741, [(20,0x8700002188000a61000058200206010101480000d040401220100484008120810048080811208004441004c800023010002a400402880008a100402810100a02)]),
  (32323265954710, [(22,0x400620100184002160810418020805200003408020500801124020148808012082204810081140000b200200c408003080040c100022a00004a400102880004a100012810004a02)]),
  (54429184301720, [(20,0x162010018404006081801810001520020142000850100214020804c00003220200484000320210045000111200403200002c100012900010a200102810800a02)]),
  (82514997862681, [(14,0x806100101810008540004148001051000414200014a0080122000148080811200084440100c802003100040a02)]),
  (47020199381275, [(17,0x201c008006080011804080520101144008050802014100024c00005280002490000920400448080111100043100020c040012880010a02)]),
  (45123065066781, [(13,0x8018402006010101440800502001130010048400092040044480400c800082a00020a404002840020a02)]),
  (55767067599007, [(21,0x2001880800610200182080060120018020105400801420000d02080140420050080053000014900021220001484000320840048090011204003100008a800082900008a20)]),
  (45209096338209, [(16,0x8620100181040060100414800105100041420001490002120800244800211100203100004c200802a00080a400802840200a02)]),
  (28626512272547, [(13,0x21820040601004150010050404014040014c0004128008048100032024004500002c40400308000ca02)]),
  (46871652911908, [(16,0x460400218020085400003440002502010128000148800051200204440004c801003040004c040022a00080a400202840200a02)]),
  (36608474615077, [(13,0x20181002050800414100205020081404000ca0001120808048100212020014500010a800202900004a10)]),
  (35861019402278, [(12,0x16081001802000d400003440800504002128000848401011102003200400c100402880008a04)]),
  (101469024233639, [(6,0x2610002150040050804012800012840100a04)]),
  (55925533148201, [(8,0x406100011420020501020130008048110012020023100100a10)]),
  (91543815326634, [(11,0x818020015200005410400490100120840048110012020404440400c40000aa00100a04)]),
  (98037523317932, [(4,0x860080094040104c00100a10)]),
  (158146472367, [(4,0x10054000114100403102000a10)]),
  (93081208341042, [(18,0x8061000818200206040081802002540020148000250800094100084c01001280400484100120840048102011200084440020c400082840004a04)]),
  (23305743209907, [(9,0x4182000160080094408005010081280000c8210011104002900010a10)]),
  (55848206377268, [(7,0x801820020500900130004045010011100082a00200a10)]),
  (4042144127542, [(6,0x10608000980240051010014104002a01000a40)]),
  (49212893444540, [(3,0x201810000d401001240)]),
  (55560801339712, [(3,0x10018100025400020a20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0xb0000000009)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(16,0xb0b0000000909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(18,0xb00000b0b000900000909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0xb000b0b0b0000090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0xb0b0b0b0b0909090909)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(11,0x202)] []), .inr (ends [(10,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 8, .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(11,0x202)] []), .inr (ends [(10,0x20202)] []), .inr (ends [(10,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 208, 2312]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 208, 2312] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_208_2312


namespace E19OutsideThreePart52_76_208_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 208, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 208, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_208_6656


namespace E19OutsideThreePart52_76_592_2066

private def tables : List (Nat × List (Nat × Nat)) := [
  (22757711682560, [(28,0x30070008018802006020101500100508040140840050082013000024821201204000c8081011200444441101108040441008109000142100410420803400200c408803010040a800402882100a08040a8100109208002300400884)]),
  (22368266038017, [(32,0x40608200148002051000814100025010005280004488200520880148120012022004500021120000c420021102200430100109000242104010420013200020c400813020004c048202c00400a201002820820a0480025020009208002422800904000a300800884),(2,0x207002021900)]),
  (38084315153026, [(30,0x806802001840004608200180880060104015001005200401440100508040141010050206014041005008005202020450001112002044082010902003400002c200043020200a800802880200a08004281080092020024200409040012300008884)]),
  (97689577990659, [(31,0x3c00000e200041500010520080944001050800414101004c004112801004880081208080480a0011408004482001108800441080110200442400090420023400200c200803012080a808002882010a08800281004094000224200109040302300080884)]),
  (39115392129924, [(27,0x2001c0002068000918400445400003440800504200140880050120014024004c00011220400481020112004044100030c000242400030421003100008c20000b020004a808002822000a04200250080092008024100108c0)]),
  (15750132142725, [(25,0x9a0000262000098200026020281480080508020141008050080413000204a0000320440044400051040204300080d00000b080040c040202c00100a20020250001092002024200409044002300010884)]),
  (55690194388102, [(27,0x3a000106400401804018508002141000a5008201280000c880003208200450000510800144102010900904210009042000b400008c800023100010c080803010020a2040228108089200102420040904002a301000884)]),
  (17669810789128, [(28,0xa07000011808080601080144004050800814100205010101220400482180120440048080091202004440021102000c2100050420083400010c200403010010b001002820180a040202500002920000a4201029044042300100884)]),
  (14157633759497, [(26,0x407000101a00200640040182004060200094400805020009404000cc000412800104881001204000c50000310220043020010908003200200c040082880008a04008250008092020024208009040042300020884)]),
  (109000851567502, [(27,0x3a00004620010184000460100054100015020005404000cc008032208004502001120008444210110400842410010420803400840c40002b020800c040102c00004a801002880400a0808025002029200802420002884)]),
  (84939842507153, [(28,0x4006400005880200602001180404052005014204005040101404048500a0013000804a00041208008480a001120800444200110800143000810420093020100a800402880020a080402811004940400248100090840024100028c0)]),
  (29571359154453, [(31,0x21c000086200029840008602008180404052000034200205040003408000d00840122012048204012020024500081120400444001110840044080810c00c042100810424003201800c080023010008b002002a00100a2004028104009201002420040884)]),
  (27299902950294, [(28,0x2006800401900400620100184042060810018084006010101440000d0200814022004a008012200204810801202120450040112010044100110c00204240800d00100b202000c408003082000c088003010008a080402810002884)]),
  (79921964784280, [(27,0x3a0040064010058804006101001820400602000548008050800214040085008201300000c820009204000c80801114000444804010c000142102010420403200002c400013080002c080042880800a0801028120008c0)]),
  (108353489096985, [(25,0x41c00008540004142001050200414020014a008012204004810005202008450001110800844102010c04004210400d000483200400b004002880080a08100250040092010024200109040082300020884)]),
  (840706427163, [(25,0x20018200046021001440080508000340408050080093000104880009204004480841111004044200110844004108020c800083010040b002002a00080a08100281004094001024200809040402300800884)]),
  (91535551571103, [(24,0x800680200190080060800038088006010041500200508000340820050100053000014a00021220000c82004110801044080110c004042401090844003100040c204003020008a800012420080904)]),
  (45838740555040, [(15,0x9880200610008142000450100814024004c00009204400444100110808044080210900043080010c08000a822000904)]),
  (49873782159394, [(18,0x2061020018208006020201500000d0400414041104a00401204008444004110808044080410c00403101000c200403020010a800042810008904)]),
  (12133841525923, [(26,0x40620010182005060201418040105400801480100510040141010050100053000104a00201204000c80800512040043008010908104108040d004003200002c404003080800c041002c00040a800042480800904)]),
  (36976048261924, [(20,0x2700001180800854000034400025020101280001488008114002044402011048004210004d000013200402c200013010400b00000a8800089400102480040904)]),
  (79292793930278, [(18,0x16800005880001610000582000160100034800085100041208008481010111020044202010c00024210800d00c003200200b004002500020904)]),
  (29433882772265, [(14,0x2620100142002050400414080015008021300008442002110210042400090840023100040c200202c00080904)]),
  (74031550340527, [(7,0x41a00010620040150000848104011020403100002c04)]),
  (31208482878899, [(13,0x81a008005200009440000c82080111010044100090c00023400020c400083021000b008002a00002a04)]),
  (82502714925876, [(15,0x9a000026100801820020501100130004048202012040404501001108400441010110200843002010842003400020a80)]),
  (12290629114678, [(18,0x106800021840010608008150040052000114082004a0200120880048104011042004212000c802003082000c082003010002b008002500002908)]),
  (37075695184312, [(6,0xe4008014802005040100c200043010004a80)]),
  (31888055094201, [(3,0x10019000024810040a80)]),
  (76156960377531, [(7,0x2188001061020015000084a00400c080012880800920)]),
  (2758443481532, [(3,0x20018200014420040d00)]),
  (21047581125695, [(9,0x3840000e08020150080050810014081004a000111100083200004a04)]),
  (55889112965188, [(7,0x1018800406010003500000d1000113000083020004940)]),
  (66610702427337, [(3,0x58400105080101104)]),
  (107086926848347, [(3,0x218402004821001090)]),
  (77180575075318, [(3,0x419000405100400a80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(23,0x9)] []), .inr (ends [(20,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x909)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x90909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x90909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(23,0x90009090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x90909090909)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x9090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x9090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x90909090909090909)] []), .inr (ends [(20,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x9090909090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x909090909090909090909)] []), .inr (ends [(20,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x90909090909090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x90909090909090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(23,0x90009090909090909090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x90909090909090909090909090909)] []), .inr (ends [(20,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x9090909090909090909090909090909)] []), .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inl 8, .inr (ends [] []), .inr (ends [] []), .inl 8, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 592, 2066]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 592, 2066] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_592_2066


namespace E19OutsideThreePart52_76_592_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 592, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 592, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_592_6400


namespace E19OutsideThreePart52_76_656_832

private def tables : List (Nat × List (Nat × Nat)) := [
  (57002823396097, [(32,0x80148220052048004808021120000c42040110220043008010502004108004c800023100008c200013040004c080013010008c021002880208a08200281200092080024420009082002412000902000a3008008840022140008842002204820052010014100204c0),(6,0x800640010182000260120014800225010011220)]),
  (36123134407171, [(32,0x200510002141001050084012200204820201202c004482001108801441280110200243008010840803080200c100883010010c028002882010a088002811000a020032480008908002241100090202023001008500102109000812040948000450810014108004c0),(2,0xf000003880)]),
  (55718153585158, [(32,0x1006020401802008540002144001050800214100085010009402000c880003208800442000510408042110010500024108002d000023040010c080803010010a08408281080092001024080068c040022100088500202048002520000944000250800414100084c0),(2,0x100e800041900)]),
  (30314195327752, [(32,0x80601008150022051001014200205040081404400482180120440048080091202024440021102000c30000308401041400050420083400100c041002880004a0802028100029200202440002904400221008085000220490005100c0142100050444014088004c0),(3,0x281c000806200201810)]),
  (79324861999369, [(32,0x2005008041220200482100120420048080031200804420003104000c4080050c08004140800d008003202000c400083042000c088003010020a200022810004a020202480800908080241080090208022110008504002108040520010144001050404014088004c0),(9,0x101c000406800801900040604010180800860080094402005020009404)]),
  (91814075517325, [(32,0x400600808148002050802014100804820201202180448040111000844202010c000142100110500804108004c401003080402c101003020004a200802810040a0280024820009108012420004904008230002088400221080048124001440010504000940a0004c0),(3,0x1001c000016200201804)]),
  (40796717896590, [(32,0x1510000542000350100032200204820801120800444210110480044090010c000242110010420803402000c802003100808c080202880400a084002810040a020802480002910080242004090200123000048840402142000812002148000250802014100084c0),(3,0x20019000406100011810)]),
  (6127392370703, [(32,0x80060200038040016009001500480510100142040150110014028014820101204002480808112000144400811082003100200c102003022000c020202880080a088002810004a028002482200910400242200090401024080208c000422102005200041420010502),(2,0xf000003810)]),
  (14642395054226, [(31,0x4181010054004014801005100403410010501040140201048800412080804812201202000c4401010c00404212000c800023100004c10000a880002a0800228082009100022420080904080240a0008c00202210020842040948000250804014100024c0)]),
  (111944049298326, [(32,0x4006021001804400600820148004051000814020014880081204000c42040110400443002010848003200200c408003082000c108003022010c048003008010a200022820100a040202480010908000a300200850204204880052020014410005084001410280502),(4,0x40070010019004046101081820)]),
  (17608888359447, [(31,0x41a000106200041820010602000980401060080094200405020005204001480a00110410042100110500804108800c800203041000c020802820200a040042481000902880230000888402021410008120101481000510010142002050401014090004c0)]),
  (75525084289048, [(31,0x58804006081001808008540002144008050800214040085008003204020480801111000143002010840403200002c101003008800a080102810080920000a4404049020082300020884000a1420008421001482000510100142040050480014080404c0)]),
  (70522188859675, [(30,0x800640200188080060820018100046020201480080508000340408050080412200024810011202100448041111000442108010500083040002c02100281004090801024081008c028022100808500402108080812400148000451000194200104c0)]),
  (11001980433436, [(32,0x4006100009804000e00808148000251000814202005040009220010448080111001044101010c04003200020c088003008080a204002823000a024002481200910400242100090400424080408c00102210200850800210b000812200148080050808014120004c0),(2,0xe800003880)]),
  (110131732066589, [(32,0x20064008018200106040801808200601080180204051001014108005020401220002481001112000244400111080023400400c800023100008c100103008040a200042810020a02400244100090840024110009020042210002850200144002050810014100104c0),(2,0x27000801a00)]),
  (90367324136735, [(27,0x2001a0080064020018208006040003808800601200180201054000034082005010005220000c820005202010444004110200242104010504003100040c2040030200049080042210402842080144002050800114100084c0)]),
  (72365142246176, [(32,0x25400081440020504004140800450100032200104820009204001480900112000444110011020404300040c400103080040c040013008040a20000a820400a041102808080910020241001090200823020408500102108040812002148001050804014100024c0),(4,0x20064008098802006080041808)]),
  (66870764222753, [(29,0x1001a00008620100180420052000414200205040021402004480800911008044102010848004142000d008003200080c408003082000c108003010200a200102810200a02100248004090810024080408c000822100808420102048800510)]),
  (88356680743458, [(29,0x2001a00800640008184080060820018080805400003420000d020041404000d008041220100481040120200844400411080804408100c400403020080c020202820010a0401428080089100022410002842400148200051000414082004c0)]),
  (57439341253795, [(18,0x40608004181001054008014804003200002c402003011000c021002810004a02004248001090810024120008c010021400028420012048040504)]),
  (17741112705316, [(26,0x4680001184000460400118080085400009410100502000940402044200811020013400004c80000b080400c100013010080a200202820080a02000a4800409080402210400850800210842081200814408004c0)]),
  (27093392524073, [(16,0xe400003840000e040011420020504008140408048200211200013010010c022002880008a0820028100089100012410002508)]),
  (38869873775021, [(16,0x26020021802020540008142000250400814080014810800c800803100200c20800281001090440024080408c00202108100812)]),
  (72380132795567, [(9,0x4188001060104115001004441000c804003081000c080042420002850)]),
  (4570544914994, [(5,0x818800025040020c400042140100502)]),
  (26610726145459, [(22,0x1680000588000161000058208005200009440800502020120402048088011100404408008d000203200020c200203040020c04020300808092000224100089021002300010812)]),
  (2842215097140, [(15,0x9a00002608000981000260080814400105020800d000103080004c04200281008091000424100108848002108800502)]),
  (79169975470901, [(19,0x81900800610040182010060400035004005040005408008480a0011022003100800c082003010804c0200424200408c0080204810052040014090004c0)]),
  (63956803706422, [(7,0x218404005080800c202003040800c048002440080502)]),
  (23204299673655, [(6,0x20064000058084005200100c400082808080904)]),
  (10997334100921, [(9,0x100180820052000031021003400040a0800424420008c08002141000510)]),
  (74296716376254, [(3,0x1001804000d100400842)]),
  (31928801238079, [(15,0x4184008060400038080805401001408800500808120410048080211080103081000c0410024404009024002211000510)]),
  (1134108021696, [(6,0x2060810018102003400800c2000828204008c0)]),
  (2237975568450, [(4,0x160400c14800103020002c04)]),
  (42007774995396, [(3,0x101810000d200200c20)]),
  (107827330852041, [(3,0x58400202211000502)]),
  (88634722321134, [(3,0x38800025020020908)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inl 9, .inl 9, .inl 9, .inr (ends [(32,0x10101010101010101010101010101010a0a0a0a000000000a00000000000a00),(10,0xa0000000a0a00000000)] []), .inl 9, .inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x100000000000000000000000000),(7,0x0)] []), .inr (ends [(32,0x10000000000000000000000000000),(8,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010100000000000000),(1,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x100000000000000000000000000),(7,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010101000000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(32,0x1010101010100010101000000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(32,0x101010101010101010101000000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x1000000000000000000000000000000),(8,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(5,0x0)] []), .inr (ends [(32,0x10000000000000000000000),(5,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(32,0x10101010101010101010101000000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(2,0x0)] []), .inr (ends [(32,0x0),(4,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(22,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 656, 832]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 656, 832] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_656_832


namespace E19OutsideThreePart52_76_656_3088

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
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 656, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 656, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_656_3088


namespace E19OutsideThreePart52_76_770_2688

private def tables : List (Nat × List (Nat × Nat)) := [
  (46401514509312, [(12,0x4064008018202006020801802140540040141010050204014020803400200c100403020200c04)]),
  (88307125465349, [(8,0x40060400098040a052002014100805008080d000103010100c02)]),
  (40846846231686, [(11,0x4190010060420018081006010021500008508002141000a5008008c100043020200c04)]),
  (33029006393612, [(13,0x99000206040021808008600888150080050808014082005010080d000023040200c080803010004c02)]),
  (39674846620431, [(12,0x206400003820000e020003804000e00900150040052012014400015010280c102003022000c02)]),
  (6069529447056, [(11,0x898400206020081804020600880148040050800054084005010004d000023020100c02)]),
  (62412871740817, [(8,0x100608080180820060110014100405020400d000203040002c02)]),
  (22139383779347, [(9,0x41900010610200142000850420014080203400002c101003021000c02)]),
  (72692339058708, [(3,0x20018400015400040c08)]),
  (32813571967894, [(5,0x1001810000e0202014808003022000c04)]),
  (73958834051735, [(5,0x2184004054001014800405008080c10)]),
  (36885248555289, [(3,0x1018100105020400d00)]),
  (83602097327011, [(3,0x20018022005201000c04)]),
  (89971916416175, [(3,0x20018402005009000c08)]),
  (5828618264881, [(3,0x58400045020100c04)]),
  (36926669234996, [(5,0x10184002050400814040803040004c04)]),
  (100855496511932, [(3,0x2001810000d010040d00)]),
  (11034068266562, [(3,0x1019000105200002c04)]),
  (59069700464840, [(3,0x58100205100400c08)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x80800000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7],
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
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7],
  .inr [],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 770, 2688]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 770, 2688] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_770_2688


namespace E19OutsideThreePart52_76_772_2180

private def tables : List (Nat × List (Nat × Nat)) := [
  (46401573229568, [(23,0x401c002006080801808000e008101500100520040141010050210014020104901001220080484001111044244200810900803400200c400803040002c08100a840100a080022440080902)]),
  (59082116966915, [(25,0x3c00000e8000218100105400041480202510004142001050404012801004880081208080480a0011408004482001108a0044088010900023400010c028002902000a200042842000a088002808008908)]),
  (49289531764997, [(19,0x9a00400604008148020050802014020104880041208010480802114000144400810c04004240080d00000b080100c020402880200a080202421000902)]),
  (101773901867526, [(30,0xe80004190010060820018081006008021500008510004142000850420014080804a000412404004840003208000c8080051080104240002d008003102000c208003040010c08800300a020a408002882020a10800280a0409100042422000902)]),
  (54675915214088, [(26,0x807001001a00040608080144002050800814080205008003280400490100122040048410012084004808005140002448080111000844080030904083400008c028002900400a201002820102910000a420100902)]),
  (38896376785161, [(23,0x101c002006400101808002510080142020050408014020104a0004124001048800412102004808003140080442000310220043020010902003400008a4000428208009102002420004902)]),
  (11915179449230, [(19,0x2001900040610000541000150200032200204822001140200448002111080044080210900803401000c100023020800c020202880400a080802420200902)]),
  (31428492634895, [(25,0x3820000e0200038024005401201440400500810128000149008012208004820081140200448000511080044204410902003400800c400883040800c08808300a000a208082840020a020102441020908)]),
  (24211471305360, [(24,0x868000419000206100081808020600980148040050800054080084a000092400084840021208200480804114001044400111020404240004d000403100100c080083009000a4000c2440020908)]),
  (5231824647057, [(22,0x20068010019001006080009810200602080180210050811014100804a00041208800448200110800844080810c00023100080c100043008100a1000228200049100082421000902)]),
  (2325205232660, [(25,0x20190080061020018080016008005500000d1000214084004a010012200104840005208404480800314010044800411100114240040d000103100040c200103020010a1010028200809100202420080902)]),
  (44124855775509, [(27,0x21c00022610002180204052000034200205040003408000d00840128000148804012101204820401202002450000512040444200810c00404240080c104003020100a200422840004a0804028084009100012420010902)]),
  (6382344276886, [(21,0x11840020608100181008052000814022004a0001124000148800812080204500401120000c4200411020044302000d000803102000c088003008008a100022820010908)]),
  (23862335511191, [(7,0x41a000405200101408000c500080c104003008020a10)]),
  (39809206243352, [(20,0x4006081001808001520020142000850400214080085008003240200484010120820044400111020804300040c400013080002c102102820050a02000a440800908)]),
  (37984744904985, [(16,0x4060400215000105200041420010502000528008049000052020804300400d000202840080a0802028080109100802420400902)]),
  (38590552029985, [(19,0x41c004006800009900400604080148001050800814100085008005280800490002111000244200091028003082000c080802840200a021002440400902)]),
  (35565098612770, [(10,0x80068020019000206100201500000d04020112000844401010c00403020010a02)]),
  (66662870647588, [(3,0x21500000c300004c10)]),
  (8987529976357, [(7,0x100180808051002012020014408010c100402820008902)]),
  (108909841011238, [(15,0x219000016040003480000d100003402080490080120801048081011102004420800c201003040080c080022820200a02)]),
  (55815530289448, [(7,0x1001900001604200140840044080030900012840002a02)]),
  (11665604117033, [(10,0x86401001810010502000540210048401010c01004240040c200803008800a10)]),
  (5676440816172, [(3,0x218100015400008c08)]),
  (99143612252976, [(3,0x401a000104440010c10)]),
  (83220536989107, [(5,0x81a0000251008011100024300010a10)]),
  (64478293039167, [(6,0x10610020150080050084012080044441000c10)]),
  (53572142323912, [(3,0x814400404408400c08)]),
  (72579847689552, [(3,0x81a00000d009000c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inl 7, .inl 7, .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 7, .inl 7, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inl 7, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inl 7, .inl 7, .inr (ends [(12,0x808000000000808000000)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inl 7, .inl 7, .inr (ends [(12,0x808000000080800000000)] []), .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inl 7, .inl 7, .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x8080000)] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 7, .inl 7, .inr (ends [(26,0x808000000080800000000000808000008080000000800010101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inl 7, .inr (ends [(16,0x80800000008080000000008080000)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inl 7, .inl 7, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inl 7, .inl 7, .inr (ends [(13,0x808000000080800000000)] []), .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inl 7, .inl 7, .inr (ends [(5,0x8080000)] []), .inr (ends [(4,0x8080000)] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inl 7, .inr (ends [(16,0x80800000008080000000008080000)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inl 7, .inl 7, .inr (ends [(12,0x808000000000808000000)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inl 7, .inl 7, .inr (ends [(11,0x8080000000808000000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x8080000)] []), .inr (ends [(5,0x8080000)] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inl 7, .inr (ends [(16,0x80800000008080000000008080000)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inl 7, .inl 7, .inr (ends [(10,0x8080000000808000000)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inl 7, .inl 7, .inr (ends [(11,0x808000000080800000000)] []), .inr (ends [(5,0x8080000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inl 7, .inl 7, .inr (ends [(10,0x80800000808000000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inl 7, .inl 7, .inr (ends [(5,0x8080000)] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inl 7, .inl 7, .inr (ends [(5,0x8080000)] []), .inr (ends [(4,0x8080000)] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [(5,0x8080000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(5,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inl 7,
  .inl 7,
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 772, 2180]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 772, 2180] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_772_2180


namespace E19OutsideThreePart52_76_772_2688

private def tables : List (Nat × List (Nat × Nat)) := [
  (46401514509312, [(12,0x24064008018202006020801804040540040141010050210014020803400200c100403020200c04)]),
  (59253647223299, [(10,0x8006400003804010540004148020051000414200085042000c100083010010c02)]),
  (107290778675718, [(12,0x1064004018081006008021500008510004142000850420014080085010002d000043020200c04)]),
  (11904525919246, [(10,0x8006400101840004601000541000150200054040803400008c081003010800c02)]),
  (40774349859599, [(12,0x206400003820000e020003804000e00900150040052012014400015010280c102003022000c02)]),
  (1671482935952, [(9,0x419000206100081808020601008180220052010014200013400008c08)]),
  (5223234720657, [(7,0x1001900100608080180810050801014100203040010c02)]),
  (72693932895764, [(6,0x800610000580200154001014800103020002c04)]),
  (33363327781782, [(5,0x100181008052000814028003022000c02)]),
  (76707613121175, [(6,0x8610010150004052000094200405020080c10)]),
  (55576905802009, [(6,0x40604002150001052000414081003400820c04)]),
  (4570528949535, [(5,0x200182080060080034080803040400c02)]),
  (3038972156200, [(3,0x58108005010200d00)]),
  (67354226393772, [(5,0x8181000150100054020043400008c08)]),
  (4179350815025, [(5,0x584000160080114208005008400c10)]),
  (98050254086966, [(5,0x2184040050110014028003040800c08)]),
  (20554170830903, [(3,0x58084005200100c04)]),
  (47850301049785, [(5,0x10181002054000814040023020800c02)]),
  (50928942328005, [(4,0x20060400054400105080010c08)]),
  (53572100376776, [(3,0x58104005020040c02)]),
  (15265539249354, [(3,0x4018104005008002c04)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x8080000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x808000000)] []), .inr (ends [(5,0x808000000)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inl 7, .inl 7, .inr (ends [(6,0x80800000000)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7],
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
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 7,
  .inl 7,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 7, .inl 7],
  .inr [],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 772, 2688]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 772, 2688] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_772_2688


namespace E19OutsideThreePart52_76_772_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 772, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 772, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_772_6160


namespace E19OutsideThreePart52_76_776_2180

private def tables : List (Nat × List (Nat × Nat)) := [
  (3678983760129, [(26,0x800640080184004060801018100205200081440020508000340802050100814020014a02805240004488080114000844808010c04004240004c402003080004c081002880800a0200225020009208002442800902)]),
  (55777139646979, [(24,0xf000021810010520080944001050084012801004880201202800450300112008044088010900823400200c200803040200c08004300a000a408002880010a1040028080209400022481000902)]),
  (50270928646405, [(20,0x268010018100a0520020142008050402014020104880003204010480800514020044108810c04004240080d00000b080100c021002900100a200202500080920)]),
  (102000731105798, [(28,0xe80004190080060204018020085400021440010508002141000850100094020804a00041240000c881001210000c8100032020014410041090080b400200c200023040010c080082900020a1080025020009208102442000902)]),
  (99206119372040, [(27,0x281c000806400101820080602000950002052008014400205080081408000ca010012404004881001210200481100120200244808411100024410043090002300a000a401002880010a100202500040920000a440100902)]),
  (37247109343497, [(25,0x101c000406020009440200508080141020050200094042005008041280010490004122001048418012042004808003140400441000310220043020010902003401008a4040025000809202002440800902)]),
  (36854486484365, [(25,0x12018400806020081480020508020141000850200092800404880009210002481020112020044404011022004240004c40000b040400c081003008004a20000a840040a028002500a009208002440008902)]),
  (11900147063694, [(23,0x200190044061000054100015020009404000c8800032044004500801120008444210110480044080210900803401000c100023020800c028002900080a208002842000a020802480200902)]),
  (28679713565455, [(26,0xe080003808000e0090015000805100025404400500804128000149004012100404810081140200448000511002044100410902003400800c400083040800c088083008080a409002882000a100102480040910)]),
  (41803657349776, [(24,0x10640008984002060200818026005201001420001502100140400848402012042004808041140010444004110400243001010900013400100c400023020100c024002900200a200012480008910)]),
  (50721841656981, [(28,0x87000081a0002261000818080086008101480000d080081410000d0200034020204a000812400014880401210100481000512008044100810c00404240080c104003020002a400402880008a1004028080809201002440010902)]),
  (2085228448662, [(26,0x4006801001900004610008182040060210018020805200101404020500880128020049000052200084840881204020450040110400443000210908003400200c408003082000c108003008100a400022840100910)]),
  (48605299253272, [(22,0x400608100180800152002014200085040021408000c900801210000c81040114000244100111021804300004c20000b042004a400082880010a020082500008920000a440404902)]),
  (92409409192219, [(19,0x201c0080060820018100046020011440000d010005280002490004122000248100112021004480011110100c4110010c0100b008080a100402500002902)]),
  (41889086913313, [(27,0x41c00400680000990040060410018080105400801480010508008141001050200052800204840005204002450002111008044100091020203102000c202003008080a400802880200a1008028081409201002440400902)]),
  (38331057551394, [(25,0x2001a00800640008184080060820018080106008201500000d0400414041004a000812401004808201120008444020110408044081010c00413100100c080203008002a4000428080809200022440004902)]),
  (62264815766308, [(4,0x86008009408000b080008940)]),
  (9569925956137, [(8,0x400604020120200844101010c00023100020c100803020800a10)]),
  (62987393079979, [(14,0x1610080182020060400855000205020041240041488000320404048080211020023008400a10000a808020920)]),
  (80992987316780, [(16,0x8604000b80800251000054080025010081210010480840112004044104091024004300002c20000a900100a100202809000940)]),
  (39222384409392, [(16,0x3006800801840001608008141010050200814040084808005120010444002110204043004010900403080010c100012840400a02)]),
  (47863792477234, [(12,0x206040081802080540000948000250102012104004810021120000b020004a200012808200940)]),
  (4070732273075, [(10,0x2068004018200016008009440800502008120240044400090c00023400020c20)]),
  (30295224263476, [(4,0x4060800814102003400200a10)]),
  (39931790642741, [(15,0x20018401006080081500000d0080112202004842001204008480800914002044400090c02003040004c020402882000940)]),
  (53156070926904, [(16,0x80640001180220050808014080044a00031240004488002120400444801011100044300100d000803080020c100012808800940)]),
  (65442487082169, [(12,0x86081001808400600808140800449004012100024480003110000c4080110c01083400400940)]),
  (75110852666810, [(13,0x5a000016100005802800540000922000245000091200204240002c401003080080c080022808002902)]),
  (32685775606460, [(14,0x80068020018202006040201808000d080801410000d02000340408044808011101004408040d00000a808040940)]),
  (46886106994751, [(9,0x20150080050080111100024300020c200403040200a104002808400902)]),
  (80298898067904, [(9,0x100181008054000114100044900100d000203100020a200202808010940)]),
  (1327892531777, [(3,0x201802000c880041110)]),
  (91848172906050, [(3,0x581002054000210c0)]),
  (21325020299715, [(9,0x201a0010060808014400804810003120000c4400091020403008004a02)]),
  (59069639641160, [(4,0x2051000032101003400010a02)]),
  (18573116912331, [(4,0x160088014100044500200c40)]),
  (6821012680015, [(3,0x201a000015008401110)]),
  (76668689651024, [(3,0x214100014900002a10)]),
  (99219337208913, [(3,0x94020204900011110)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 776, 2180]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 776, 2180] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_776_2180


namespace E19OutsideThreePart52_76_776_2320

private def tables : List (Nat × List (Nat × Nat)) := [
  (59595645656064, [(19,0x401c002006200801820202602010150010050404014084005008241240008488020121048048110011400084480200c400023080200c040502a00028a40)]),
  (54634475759873, [(18,0x40608200180800260120018020205200081420000d0200814020014a028052402004500021120801b200004c400013022000a401002880800a04)]),
  (48124653011462, [(20,0xe80040180810260080215000085100041420008504002140400250082012800104900003220000c8408011400023200008c400803080010c080082901028a04)]),
  (26775807662856, [(16,0x20700000388008060202018040025400801440020501100122040048408012040084808009120008302000ac028002900400a20)]),
  (90023667476745, [(23,0x101c00100608010180800860080095000025100801420002504080140820250108014020104a0004124001048800412106004810801202000c502000c801003009408a400082880008a04)]),
  (3104137929614, [(17,0x1188004061000118040015040005408001501000322040045020011208803200200c200023020a00c020012a02000a400202880200a04)]),
  (46271840889615, [(24,0x806100003820000e020003804000e00900150048051000254044005008041280001490040121004048100811402004480020c802003100200c202803022000c020202902400a200202810200a02)]),
  (14034368416017, [(21,0x801a004006100401820200602080180420060081014801005081001410040502001140404050082012800024840081140c004480090c024402a00040a400022810100a02)]),
  (50286356136082, [(18,0x8068008018402006010401480000d0404414041005008041280080490004122008048080111208003200008c400803022000a80000a880008a02)]),
  (85906230524181, [(22,0x87000009840020601002180204052000034200205040003408000d008081280020490000522012048080091400014481000c806003020008c042002a00002a400402880080a04)]),
  (2975566700568, [(20,0x16201001820400602008180200152002014200085040021408000c90200122020048400032041804500100c800013080004c040202a02004a400042810010a02)]),
  (81476336302881, [(23,0x41c004006800021880000e0810018084006010049500200520004142001050200214028004902001140000b102000c208003020008c04a003008200a800802900200a200022810202a02)]),
  (24587120384034, [(19,0x8184080060800418020805400003410010501040128001048804012020804480100c404003080400c080403010180c020042a00002a400202810040a02)]),
  (79857001810724, [(10,0x8600800344000250201012800084880101210000b080004c040022a02000a40)]),
  (39640582135846, [(6,0x1620000344080050400412020404500008a04)]),
  (101552800020647, [(16,0x2700010184000260200098040085400021440008508002140220048804012020204480040c201003020400c020082a00040a02)]),
  (62417975057832, [(21,0x588002061008018202006020401802800520008144000150820014108005020009404008488000920400848090011400023100200c20000aa00080a204002810002a02)]),
  (97603602154281, [(15,0x81c00002620008144040050800414080205010005402040490020121048048080111200013010200c020122880008a02)]),
  (45189016914603, [(8,0x2070010014800205080005220040c8101012020023008002a02)]),
  (98793479209644, [(15,0x2188000a60200094400015008081210010481020120220045004011200023020080c040402a00200a200802810080a02)]),
  (82244701626545, [(5,0x584000450820014020403012000a20)]),
  (18314417513522, [(9,0x81880080610000942008050110012104004810020c400043080002c08)]),
  (21662918317491, [(4,0x2068000094408005040020c04)]),
  (56683519025972, [(3,0x2012040803008020a80)]),
  (72367417085493, [(11,0x20018401006020003480001502020128020048420012040043100080c080203010100a20)]),
  (77080313206071, [(10,0x2006801001480400502000521008048100111200403200100c200403020100c04)]),
  (85916573539519, [(5,0x4184080050404012040043021000c04)]),
  (30121046213059, [(6,0x200700040182020051002012800403010004a02)]),
  (50801477780815, [(3,0x201a00000d100401120)]),
  (90401727407185, [(3,0x201a000025100002c02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 776, 2320]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 776, 2320] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_776_2320


namespace E19OutsideThreePart52_76_784_2568

private def tables : List (Nat × List (Nat × Nat)) := [
  (68391738678272, [(13,0x80188020060800058040405400401410100502100140201049000212200803400200c400813040200c04)]),
  (72224221243649, [(14,0x80064001018200406040009804100600a001480020508000940402050080052802004900004c800013040004c04)]),
  (30076055335427, [(13,0x2001900000e200041500010520080944001050200414021004a004012200023400200c200803040200c04)]),
  (89269240074885, [(11,0x98800026080281480080508020141008050200812800203400002c200103010100c02)]),
  (55367404952840, [(13,0x58400806010009500020520080144002050080032804004880400c800083080004c100083010008c02)]),
  (110856277451662, [(14,0x46200101840006601040180200150400054080015010041280000c880200d000023100800c101003010800c02)]),
  (6305865629842, [(15,0x801840210604080180410052000034101005020441404100500810128008049000412200013402000c800023100004c10)]),
  (62541675536661, [(14,0x8640002188000a61000058200086040101480000d080081410000d02008128000249004012204013200008c04)]),
  (17988418601878, [(20,0x4006401001880004610008182040060410418020405400101410000d0200814022004a000112400014882000d00000b202000c408003080040c100043012000c02)]),
  (90936496922648, [(3,0x58800805080002c10)]),
  (67671574143257, [(6,0x80610004148001050802012401003400200c02)]),
  (49867665974426, [(3,0x4019000805010005220)]),
  (74259338770715, [(15,0x2001900800620100184080060820018100045100201420080d01000528000249000412200083200010c400083010002c02)]),
  (24464163754143, [(10,0x8006012001802010540080142010050408014080044901000c400103080400c02)]),
  (97891101418150, [(14,0x864000058800016080005810000d200003440100501002128008049000212202003400008c201003040100c02)]),
  (847471386024, [(14,0x200640008184000460808018028005200081440001508200140800250100112200803400010c800023100200c20)]),
  (9063616490680, [(3,0x38042005080100d00)]),
  (47909899549118, [(9,0x58104006012001802000d1000034200014a00800d000013040200c04)]),
  (47400510380905, [(3,0x1018402005082000c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 784, 2568]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 784, 2568] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_784_2568


namespace E19OutsideThreePart52_76_2066_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2066, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2066, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2066_4736


namespace E19OutsideThreePart52_76_2192_2308

private def tables : List (Nat × List (Nat × Nat)) := [
  (54772060137733, [(14,0x20520020142008050402014020104c000412800104880041208000c8100051404004440002c200402881000a08)]),
  (45244833891462, [(15,0x2001808018508002141000250082012800104900003220000c84000320820045020011080043021000a404082880020a02)]),
  (1899357080328, [(19,0x81c0004060800095002005100081404000ca010012404004881001210400482180120440048080051400024480801110008440a000a401002880400a08)]),
  (92772714981641, [(19,0x101c00100608010180800860080094400805020009404000cc0004128001049000412200104841001204000c5000031022004300408a400082880010a08)]),
  (46271907999759, [(22,0x8061020018080016009001500480510002540440050081012800014900401210008481008114002044800051100204420800c400803080800c080202900010a200202820200a02)]),
  (28609517554320, [(18,0x261000058080206009801480400508100141000150210014040084c001012100084820021204200480804114001044400051080024301000a40)]),
  (9080115352465, [(13,0x10018401006081001802100508010141000450102012800104823001120c0044200211020102900008a08)]),
  (77384082849938, [(25,0x41a0020061000c18200106020401480020508000341011050104014020804a0100124001048800412100104820201202004448000311000444220011020404300008c400203020002a20000a820008a02)]),
  (9197023069078, [(24,0x4070000118404206081001802080520000340804050100814022004a0081124000148808012080204810081140100444040110801044080110c08803102000c200402900010a200022820400a02)]),
  (2425810886680, [(14,0x4006081001808020600800548008050800214080804c000032101004300040c400013080040a202002820010a02)]),
  (81415444306201, [(12,0x20070000118080085400041408200488000520202044800111080804300080a400402820040a02)]),
  (57465496537371, [(17,0x20018204045100201420000d0102014020024c000412200024810011202100448001111004044200050c02003080800a400102820040a02)]),
  (5055497387553, [(4,0x1070000812100024420200a02)]),
  (18299330336802, [(14,0x2061020018208006021041802000d400003410010488040120208044800211100204300100c404003080040a02)]),
  (47971164539684, [(3,0x94080404810005120)]),
  (55390286160550, [(14,0x161000058084006008003480000d1020014100084c0002122000848200211200404440400a400022822000a02)]),
  (62406247782696, [(13,0x801c000206100801820100600808144080050420014080014c0002120240044810011024202880002a02)]),
  (38797783739695, [(5,0x801840000e0084015000084820200a02)]),
  (109182711267633, [(3,0x8014401004808201110)]),
  (80471757919667, [(3,0x38080025100081202)]),
  (57216136847668, [(6,0x20520100130008048110011200043100020a20)]),
  (41975295285814, [(3,0x10014208004810009102)]),
  (57745905623993, [(3,0x10018020044900009120)]),
  (101449356319295, [(3,0x20150010048200090c0)]),
  (27842616525251, [(6,0x100608080141008048100031200024408004a02)]),
  (80686548366538, [(4,0xd40020121020048100810c0)]),
  (1195624315595, [(3,0x415000044300400a20)]),
  (22265166154061, [(6,0x40060088015008004c000092401003020800a02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x9)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x9)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x9)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(20,0x9)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inl 8, .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(13,0x2000000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(9,0x2020202)] []), .inr (ends [(10,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2192, 2308]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2192, 2308] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2192_2308


namespace E19OutsideThreePart52_76_2192_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2192, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2192, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2192_4616


namespace E19OutsideThreePart52_76_2306_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (21112780624896, [(4,0x20062008018201005040201204)]),
  (88753802064133, [(9,0x81880004604000980402052002014200805040041220000c810041202)]),
  (11978223550982, [(6,0x10062000818200085100041420000c880003210)]),
  (55604858728591, [(9,0x38208006040003804080510100141000150101012100084810101202)]),
  (50318243735953, [(5,0x40182000460101014801005082001210)]),
  (98825559253269, [(7,0x9840040520000342002050404012201004840401202)]),
  (80115522880406, [(12,0x400620001184042060810018100805200003440000d08000340400449000052200204810801202)]),
  (61863542968603, [(3,0x4018040045100041220)]),
  (90218117087270, [(3,0x2018408005040021204)]),
  (99796045568296, [(3,0x8018048005200101240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2306, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2306, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2306_4360


namespace E19OutsideThreePart52_76_2308_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2308, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2308, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2308_6152


namespace E19OutsideThreePart52_76_2564_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inl 7,
  .inl 7,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2564, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2564, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2564_5376


namespace E19OutsideThreePart52_76_2568_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 10,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2568, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2568, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2568_4624


namespace E19OutsideThreePart52_76_2568_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 76, 2568, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 76, 2568, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_76_2568_6160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H1_R1_H4_R1_H4_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 76, 208, 2312], [52, 76, 208, 6656], [52, 76, 592, 2066], [52, 76, 592, 6400], [52, 76, 656, 832], [52, 76, 656, 3088], [52, 76, 770, 2688], [52, 76, 772, 2180], [52, 76, 772, 2688], [52, 76, 772, 6160], [52, 76, 776, 2180], [52, 76, 776, 2320], [52, 76, 784, 2568], [52, 76, 2066, 4736], [52, 76, 2192, 2308], [52, 76, 2192, 4616], [52, 76, 2306, 4360], [52, 76, 2308, 6152], [52, 76, 2564, 5376], [52, 76, 2568, 4624], [52, 76, 2568, 6160]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_76_208_2312.close
  · exact E19OutsideThreePart52_76_208_6656.close
  · exact E19OutsideThreePart52_76_592_2066.close
  · exact E19OutsideThreePart52_76_592_6400.close
  · exact E19OutsideThreePart52_76_656_832.close
  · exact E19OutsideThreePart52_76_656_3088.close
  · exact E19OutsideThreePart52_76_770_2688.close
  · exact E19OutsideThreePart52_76_772_2180.close
  · exact E19OutsideThreePart52_76_772_2688.close
  · exact E19OutsideThreePart52_76_772_6160.close
  · exact E19OutsideThreePart52_76_776_2180.close
  · exact E19OutsideThreePart52_76_776_2320.close
  · exact E19OutsideThreePart52_76_784_2568.close
  · exact E19OutsideThreePart52_76_2066_4736.close
  · exact E19OutsideThreePart52_76_2192_2308.close
  · exact E19OutsideThreePart52_76_2192_4616.close
  · exact E19OutsideThreePart52_76_2306_4360.close
  · exact E19OutsideThreePart52_76_2308_6152.close
  · exact E19OutsideThreePart52_76_2564_5376.close
  · exact E19OutsideThreePart52_76_2568_4624.close
  · exact E19OutsideThreePart52_76_2568_6160.close

/-! Erdős 19 degree-five star branch. -/
