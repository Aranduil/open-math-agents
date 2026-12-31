import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2240_2306_2564

private def tables : List (Nat × List (Nat × Nat)) := [
  (57740352429056, [(14,0x2007000021820200602008148010050804014104005008201300010490100122008048400111100404420200c10)]),
  (91655049840901, [(13,0x814802005080201402010488004120801048080051400014480005110000c410002c201003040004c08)]),
  (38330742003718, [(16,0x206080401808008508002141080050200214020804a00003240000c84200120800145010011108004422000c208003040010c08)]),
  (71239499111310, [(14,0x4060400054800015040009404000cc000032200204820401202800450200112000844421011044003040008c08)]),
  (55674140852367, [(21,0x3c00000e0800038084005400201440400508100141000150110014020404c001012800414900801220100484010120208045000811200014440100c200803040800c08)]),
  (18301594514064, [(19,0x1001c0080060808018086005201001440400508100141000150210014044005008021300008488010121020048080411400104440041104000b080100c08)]),
  (67929757165969, [(13,0x9810010602010148004050800114040405008201280080490004120880044800411080103080080c10)]),
  (35476473786514, [(17,0x818202106040401480020508040141011050104014020804c01001240010488004120808048080111080014412000c200013040080c08)]),
  (66630478704917, [(13,0x3c000086020101480000d0210013001004880401210120482000914002044810011044003080080c10)]),
  (13217103414166, [(16,0x407000081820400604100180808052000034080205008801280004490080120212045004011200024410008c208003042000c08)]),
  (11015065442466, [(3,0x34200104a00201104)]),
  (27904969825443, [(11,0x401c0004060800415001005010041280000c900009208000c8080051100014421000c20)]),
  (55390235673254, [(10,0x851004014040104c00009280010484080120804044408011080023080200c10)]),
  (89922315846185, [(11,0x100181002054000114200804a0010124000448802012080804808200c200083040200c08)]),
  (79971114554030, [(11,0x8018200206040801808000d1010013000024a0000922000844801011080023080200c10)]),
  (77211973851695, [(3,0x114400804421000c08)]),
  (38730555509812, [(3,0x814101004a01001104)]),
  (24372396449079, [(5,0x80181001050202012200014440200c10)]),
  (1452865689660, [(3,0x35000044820040c08)]),
  (72327841944640, [(6,0x20608002181000251000112081004808801108)]),
  (58146492046666, [(5,0x10014400804a00005202000c410800c10)]),
  (111712574683353, [(3,0x81810000d100800c08)]),
  (632334067807, [(5,0x344000848202011200804410010c08)]),
  (67122069777888, [(3,0x98108005101001104)]),
  (72261228376802, [(3,0x4018104005020041300)]),
  (19972826153471, [(3,0x58100105080003140)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 2564]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 2564] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_2564


namespace E19OutsideThreePart52_2240_2306_2568

private def tables : List (Nat × List (Nat × Nat)) := [
  (58152669289472, [(14,0x2007000021820001601008148010050804014104005008201300010490020121040048100111100404420204c10)]),
  (110684001556995, [(14,0xf001001820010540080944001050200414021004a00401220080480800914080044820011040023080200c10)]),
  (19414673566985, [(16,0x4070008018106006010009480002508020140800250080033000104880041210400481000314020044408011040013080020c10)]),
  (62899210100749, [(14,0x4006080041804020508020141000850204013000024a00009210002481040114008044804011080083080002c10)]),
  (110272092165006, [(14,0x17000101810002601000544000150800054100025010005402000cc0000322010048088011200084442101104)]),
  (50294153259151, [(17,0x3820000e010201440400508100141040050200254040204c0000524010048400212040404808201140020448000511002044100a0c10)]),
  (949926638224, [(16,0x80060810015002005201001420400504000540840050110014020084a00021240008488010121008048100411400104440041104)]),
  (67772990925201, [(14,0x1006080011804040520100141000450101014020804a00201240002484020120480044800411080103080080c10)]),
  (105707778920594, [(13,0x401c00210604040148002050804414041005008101280080490004122008048080111080014410004c10)]),
  (5066954152213, [(12,0x8700000582002060100814100045020081240100488040121002048090811200044421000c20)]),
  (88943634030616, [(3,0x21c00000c810011120)]),
  (49151700318489, [(12,0x200700010181000854000414800014a00081220001481000520202044801211100044420020c10)]),
  (80401892724895, [(10,0x80060100415001005040011240008488000920440048080031080103080200c10)]),
  (10037905874083, [(14,0x406080011810040601004150020052004014042104a00003240080481000320200144800051100804411000c20)]),
  (38347802911782, [(11,0x348000851004014040024a00081220010484100120204045008011080023080200c10)]),
  (19572899021353, [(4,0x2054002012100803080020c10)]),
  (110210204654127, [(6,0x200601040150000450100213004004841000c20)]),
  (97049765360304, [(3,0x814100104410100c20)]),
  (65204733912116, [(4,0xe0402014041004808101140)]),
  (33162923423157, [(9,0x1001810000d020201280800490080120200245000111200204420080c20)]),
  (14166027154762, [(6,0x406011001440000cc00081280000c420080c20)]),
  (99542918337871, [(4,0x806080201810000d100401108)]),
  (41343830505689, [(5,0x81810000d1020012800014810480c20)]),
  (74063358825434, [(3,0x101810000d020011104)]),
  (84714255822304, [(4,0x80051000032800104440040c20)]),
  (106762563355747, [(3,0x54400084810041108)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 2568]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 2568] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_2568


namespace E19OutsideThreePart52_2240_2306_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (82891680914432, [(15,0x801c000086080809808100540008148010050804014020804c000812800104901001204000c8080111100404420008c20)]),
  (29560659270147, [(15,0x3c00400608008180801052000494401004c004012801004880081208080480800914080044820011088004410008c20)]),
  (30067770658821, [(18,0x260800098082006010201480080508020141000450202014022004c008012800104880041208000c8100412020014501001110000c410800c20)]),
  (59452585748486, [(11,0x21c0010060100414200025008201280000c90000320400145000411100104420040c20)]),
  (5064750374152, [(15,0x81c000806010009500020520080144002050200814024004a01001240400488040120440048081091200024440008c20)]),
  (98751309457673, [(8,0x27000401820040602020140801049008011202004410004c20)]),
  (1314882013197, [(12,0x4006080021808090601008142008050404013000024a0010122000248106011201004420440c20)]),
  (13530171026318, [(11,0x1180400154000054800025010005402000cc0000322002048204012028004500021110)]),
  (39470835673231, [(19,0x3820000e0200038044005400201440400508100141000950110014020204c001012800414900101204002480820114002044800051100204410200c20)]),
  (50064489820816, [(9,0x20018200105401001410400501002128000848208012020014420002c20)]),
  (26542966753426, [(10,0x20060104014801005040041404800500820124001048802012020044420005104)]),
  (22659140458773, [(6,0x206010081410000d0080112084204481000c20)]),
  (57911871412506, [(8,0xf000021808080501000522000148200411200024441000c20)]),
  (98981998014749, [(8,0x806010101440800502001130080048200092040024440011108)]),
  (26955836561954, [(6,0x2602020150001050104412200024421000c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_2576


namespace E19OutsideThreePart52_2240_2306_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (47707308825600, [(14,0x10070000118102006020401500020520040142010050404014020804c0008128008048400052040044440101108)]),
  (106286022154755, [(12,0xf00008180801054000094400105008801300020482020120200245008011208004422001104)]),
  (65251738521605, [(13,0x9808200601008148008050802014100805008801280010482000320401048080051404004440003104)]),
  (15403401096326, [(14,0x87000441810010602040180401050800094020804a000412404004840003204000c8080051404104440041108)]),
  (5335325088520, [(12,0x20700004181008060100095002005100081404400484100120810048110012020024480009110)]),
  (37178658302217, [(14,0x270001018084006010201408000cc000412800104900041210400481000314020044808011102004420801104)]),
  (13515068920718, [(13,0x101810020602001180400151000054100025010005402000cc0008120810048088011200084442001104)]),
  (57063021717647, [(16,0x1006040003808000e011001500080510100142040050400254044005008101280041490040121000848102011400014440081104)]),
  (96911685994642, [(14,0x21060408018041005200081420100504004140480050082013000804a0020124001048202012020044420005104)]),
  (98999560848147, [(4,0x260420014080204811001104)]),
  (110619668027669, [(8,0x860200818040405200081410000d0081012800044821081120)]),
  (30809287885718, [(11,0x10018100026010201480000d0200814022004a0000920401048080811401004480009104)]),
  (27027385245720, [(5,0x100180800152000032402004840401140)]),
  (49151700318489, [(8,0x406040041480010502004140220049000052020204480021110)]),
  (44550170090018, [(5,0x414040404a004012020804500201120)]),
  (38347803894822, [(3,0x214400024a00801108)]),
  (45960909816361, [(3,0x10018100105020201300)]),
  (4450932365871, [(10,0x4060100114400405010021240400484020120800848120011401004480401108)]),
  (85577539760435, [(3,0x4014804004840201104)]),
  (38197979554868, [(8,0x26010081480020504008140210049004012100804810101120)]),
  (49134498894777, [(3,0x1018101004820011140)]),
  (19551283811392, [(3,0x218100025100801108)]),
  (10250637083459, [(3,0x114400024a00003120)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_2592


namespace E19OutsideThreePart52_2240_2306_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (50587773338758, [(6,0x2060804018100405200003220000c840003208)]),
  (916249422089, [(5,0x10180840052000412400104880041210)]),
  (57063013329039, [(9,0x3820000e020021480080510100142040050400052400084840021202)]),
  (44930391749264, [(5,0x220182040050400054080804820801202)]),
  (22013196436374, [(7,0x5820500604100180808052000034080044900401202)]),
  (37165085065769, [(4,0x40060400114200804820201202)]),
  (72328362038336, [(7,0x81820400604100180800251004012200044820401202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4356


namespace E19OutsideThreePart52_2240_2306_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (89955216435465, [(4,0x40060102014200104840003202)]),
  (44713495901584, [(8,0x8006080805480400510100141000150100212400014840801202)]),
  (50352603474321, [(4,0x460101014800804902001210)]),
  (31446098295061, [(3,0x818040405200401220)]),
  (91963893866777, [(4,0x460100414800085040005202)]),
  (100195827253664, [(6,0x10608004181002050400114040024810005202)]),
  (18559120989347, [(7,0x1018200046040805480000c9000052200804810003202)]),
  (59107781224615, [(6,0x10604000980400851010014202004880401202)]),
  (89920564859968, [(5,0x8182040060400094400025080401204)]),
  (94860309340509, [(3,0x4018040025100005210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4360


namespace E19OutsideThreePart52_2240_2306_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (12477302704133, [(7,0x980802052002014204005010041220000c810041202)]),
  (50587773185158, [(5,0x818201006011001408000c810003202)]),
  (89463004863240, [(7,0x41820080601000948000250800814044004821041202)]),
  (39643576380302, [(3,0x118048005200003220)]),
  (13082523052175, [(4,0xe0800038080805100021204)]),
  (45136551840400, [(8,0x8006080801808020601180148040051001012400084820101202)]),
  (38631755030944, [(7,0x982001060200118044005200081440000c880005204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4368


namespace E19OutsideThreePart52_2240_2306_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (65297210022912, [(6,0x200602002148010050400412400804841001204)]),
  (12498802575621, [(6,0x2601008148008050420012400104820041202)]),
  (63074725796616, [(4,0x8060108014404004821001202)]),
  (89955216435465, [(5,0x40181040060102034084004810003202)]),
  (90858479386767, [(7,0x3808080510008141000150104012100404810101202)]),
  (46473158380306, [(7,0x801810004602008180410052010012400044840201202)]),
  (83585847591830, [(3,0x10018100805200005204)]),
  (9228058106149, [(6,0x80604000980408051000814040084840021202)]),
  (30018259485225, [(3,0x10018100205200201208)]),
  (81639415530162, [(5,0x4181000851010012084004811001202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4384


namespace E19OutsideThreePart52_2240_2306_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (12475180388357, [(9,0x982000260200a148008050802014100104880041208000c810021202)]),
  (11772065128454, [(5,0x80182010060200214800085080003210)]),
  (1994244270345, [(3,0x10018040015080041210)]),
  (110012320557966, [(5,0x10181000460100054200015040081208)]),
  (73266293342351, [(4,0xe0800038080015010101202)]),
  (44621154103952, [(4,0x80060800054080024810801202)]),
  (22650005272853, [(4,0x2060101014801004882001210)]),
  (57197565903766, [(7,0x14018104006010201480000d0200114040014880401202)]),
  (70938440768034, [(3,0x81804000d080041202)]),
  (64736084534310, [(3,0x201804000d200021208)]),
  (63553372521001, [(5,0x100181002052000114200804820201202)]),
  (90435505931698, [(3,0x418100025080021204)]),
  (65204733912116, [(3,0x98040205040401202)]),
  (31769943497657, [(3,0x1018100205200009204)]),
  (30082893714394, [(3,0x101810000d020021204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4416


namespace E19OutsideThreePart52_2240_2306_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4610


namespace E19OutsideThreePart52_2240_2306_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4612


namespace E19OutsideThreePart52_2240_2306_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4616


namespace E19OutsideThreePart52_2240_2306_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4624


namespace E19OutsideThreePart52_2240_2306_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4640


namespace E19OutsideThreePart52_2240_2306_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4672


namespace E19OutsideThreePart52_2240_2306_4736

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
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4736


namespace E19OutsideThreePart52_2240_2306_4864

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
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_4864


namespace E19OutsideThreePart52_2240_2306_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_6148


namespace E19OutsideThreePart52_2240_2306_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_6152


namespace E19OutsideThreePart52_2240_2306_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_6160


namespace E19OutsideThreePart52_2240_2306_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_6176


namespace E19OutsideThreePart52_2240_2306_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2306, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2306, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2306_6656


namespace E19OutsideThreePart52_2240_2592_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (24378781215235, [(14,0x2060200058040806008801440010508004141008050084013001004a00081208080480a0011408004412801102)]),
  (56627486003845, [(13,0x1001810002602080180410060082014800805080201410000d0102014020104c000032040014502001120)]),
  (106112575089798, [(7,0x44181010060100414200025008041240000c808005140)]),
  (29158870796679, [(12,0x28602202180400852004014400805080021408008501100121002048210012020104500801102)]),
  (96938390723336, [(9,0x201804008600880144002050100214024004a004012044004808009120)]),
  (73713370911630, [(10,0x4060404018020015080005410020502000940410048088011208404412001102)]),
  (14860630771858, [(10,0x21060408018048006008101480020508004140480050082012800804900201202)]),
  (58867386434323, [(10,0x260402018080086008003440040508200140800248400052080204811001104)]),
  (48213717727509, [(4,0x860201014801004808081120)]),
  (107225346016150, [(12,0x40060400818084006008201480000d0200814022004a0000920401048080811401004480009104)]),
  (107291734073368, [(9,0x101808001520002142004050200214040085008003240000c810011102)]),
  (84885828231449, [(3,0x1018102005100005202)]),
  (63950595440922, [(7,0x9810080520002140810050110012800014820041102)]),
  (71179364014622, [(7,0x1180800252000814042004a004012080084500081104)]),
  (21726776410928, [(3,0x114800804840401104)]),
  (109972917330225, [(3,0x58102005100201102)]),
  (24004619120947, [(5,0x580200852020014200024900401104)]),
  (90424815424564, [(5,0x580208050100054021004900101120)]),
  (82119847722169, [(7,0x101810400601080148000449000092040024480003102)]),
  (62554138952013, [(3,0x8014100024900401102)]),
  (91888758690896, [(5,0x8181001050080412408004840201104)]),
  (79218896111959, [(3,0x8014100044900041104)]),
  (40244318877913, [(3,0x814100014810003102)]),
  (23783870707939, [(3,0x54400084810011102)]),
  (67737141480680, [(4,0x8060202014080084901001104)]),
  (91584464997832, [(3,0x1014028004900009104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inl 23, .inl 23, .inr (ends [(9,0x181800000018180000)] []), .inr (ends [(9,0x181800000018180000)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inl 23, .inl 23, .inr (ends [(9,0x181800000018180000)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_3328


namespace E19OutsideThreePart52_2240_2592_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (94741082948099, [(8,0x20602000580400251020014100804a002012400804840081208)]),
  (40519680400136, [(10,0x1060402018042005100009420020501000328000249010012104004821801204)]),
  (106355080418318, [(3,0x818080025010401280)]),
  (56223896666511, [(11,0x401810000e020009480080510100142040050400054040404a001052401024840101204)]),
  (32479173421843, [(5,0x981002060120014080024840081204)]),
  (28470492147736, [(5,0x98040015200021420000c900801210)]),
  (46358409394458, [(6,0x2604000380404052001014084004a00005208)]),
  (89083605492785, [(3,0x58100045020201240)]),
  (93747098536900, [(3,0x11804000d020009240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4354


namespace E19OutsideThreePart52_2240_2592_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (15582755301891, [(5,0x8180800251000414200105040201202)]),
  (13031417844357, [(8,0x2602040180202052002014200805040201402000ca00003240)]),
  (65192185160590, [(5,0x200181000260200054800025100409202)]),
  (56341458823567, [(11,0x421810000e020003802008520020144040050810214020084a000052401084840021202)]),
  (14860630771858, [(7,0x801810800600840148002050804014100045008041208)]),
  (41266584464147, [(3,0x98108005020081240)]),
  (19264450921366, [(5,0x40181040060080034082004a00041202)]),
  (20916856723752, [(3,0x8018020205100101208)]),
  (2822297172803, [(3,0x818102005100101208)]),
  (88898457875786, [(3,0x118024005020101210)]),
  (80126964177229, [(3,0x1018020045020009240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4356


namespace E19OutsideThreePart52_2240_2592_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (13048600334981, [(8,0x26020801804100600808148008050402014028004900003204)]),
  (10996748035206, [(10,0x10060420018081006010021480008504008140400250082012800104900003202)]),
  (66907959466760, [(8,0x106040201804002600880144002050100032804004811001202)]),
  (91408235200911, [(5,0x401810000e0202014404005008101204)]),
  (50044994472082, [(4,0x20060408018040205020201202)]),
  (41277413933843, [(4,0x260400418020405020081204)]),
  (28676619132952, [(3,0x20018100015200003204)]),
  (38637621960985, [(3,0x38020205010801240)]),
  (21318800039112, [(3,0x218080205100011202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4384


namespace E19OutsideThreePart52_2240_2592_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (112339710913027, [(8,0x206020005804010508004141000250200094041024a00201202)]),
  (13024960189061, [(11,0x21810002602080180410060080a148008050802014100805008801280000c810021202)]),
  (9356087143558, [(6,0x100604040180401050800094020804a00003202)]),
  (108893422932878, [(5,0x10181010060080094044004a00401202)]),
  (50118714034832, [(3,0x818020015020009204)]),
  (33002576824466, [(3,0x418101005200201202)]),
  (100681038215701, [(3,0x2001810000d020401202)]),
  (49214563959600, [(3,0x98101005020003204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4416


namespace E19OutsideThreePart52_2240_2592_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4610


namespace E19OutsideThreePart52_2240_2592_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4612


namespace E19OutsideThreePart52_2240_2592_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4672


namespace E19OutsideThreePart52_2240_2592_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4736


namespace E19OutsideThreePart52_2240_2592_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_4864


namespace E19OutsideThreePart52_2240_2592_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5122


namespace E19OutsideThreePart52_2240_2592_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5124


namespace E19OutsideThreePart52_2240_2592_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5152


namespace E19OutsideThreePart52_2240_2592_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5184


namespace E19OutsideThreePart52_2240_2592_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5248


namespace E19OutsideThreePart52_2240_2592_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_5376


namespace E19OutsideThreePart52_2240_2592_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_6146


namespace E19OutsideThreePart52_2240_2592_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_6148


namespace E19OutsideThreePart52_2240_2592_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_6400


namespace E19OutsideThreePart52_2240_2592_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2592, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2592, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2592_7168


namespace E19OutsideThreePart52_2240_4384_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 25],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_4610


namespace E19OutsideThreePart52_2240_4384_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 25,
  .inr [.inr (ends [] []), .inl 25],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_4612


namespace E19OutsideThreePart52_2240_4384_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_4672


namespace E19OutsideThreePart52_2240_4384_4736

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
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_4736


namespace E19OutsideThreePart52_2240_4384_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_6146


namespace E19OutsideThreePart52_2240_4384_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_6148


namespace E19OutsideThreePart52_2240_4384_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4384, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4384, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4384_6656


namespace E19OutsideThreePart52_2240_4864_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4864, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4864, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4864_6146


namespace E19OutsideThreePart52_2240_4864_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4864, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4864, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4864_6148


namespace E19OutsideThreePart52_2240_4864_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4864, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4864, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4864_6176


namespace E19OutsideThreePart52_2240_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4864_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2240, 2306, 2564], [52, 2240, 2306, 2568], [52, 2240, 2306, 2576], [52, 2240, 2306, 2592], [52, 2240, 2306, 4356], [52, 2240, 2306, 4360], [52, 2240, 2306, 4368], [52, 2240, 2306, 4384], [52, 2240, 2306, 4416], [52, 2240, 2306, 4610], [52, 2240, 2306, 4612], [52, 2240, 2306, 4616], [52, 2240, 2306, 4624], [52, 2240, 2306, 4640], [52, 2240, 2306, 4672], [52, 2240, 2306, 4736], [52, 2240, 2306, 4864], [52, 2240, 2306, 6148], [52, 2240, 2306, 6152], [52, 2240, 2306, 6160], [52, 2240, 2306, 6176], [52, 2240, 2306, 6656], [52, 2240, 2592, 3328], [52, 2240, 2592, 4354], [52, 2240, 2592, 4356], [52, 2240, 2592, 4384], [52, 2240, 2592, 4416], [52, 2240, 2592, 4610], [52, 2240, 2592, 4612], [52, 2240, 2592, 4672], [52, 2240, 2592, 4736], [52, 2240, 2592, 4864], [52, 2240, 2592, 5122], [52, 2240, 2592, 5124], [52, 2240, 2592, 5152], [52, 2240, 2592, 5184], [52, 2240, 2592, 5248], [52, 2240, 2592, 5376], [52, 2240, 2592, 6146], [52, 2240, 2592, 6148], [52, 2240, 2592, 6400], [52, 2240, 2592, 7168], [52, 2240, 4384, 4610], [52, 2240, 4384, 4612], [52, 2240, 4384, 4672], [52, 2240, 4384, 4736], [52, 2240, 4384, 6146], [52, 2240, 4384, 6148], [52, 2240, 4384, 6656], [52, 2240, 4864, 6146], [52, 2240, 4864, 6148], [52, 2240, 4864, 6176], [52, 2240, 4864, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2240_2306_2564.close
  · exact E19OutsideThreePart52_2240_2306_2568.close
  · exact E19OutsideThreePart52_2240_2306_2576.close
  · exact E19OutsideThreePart52_2240_2306_2592.close
  · exact E19OutsideThreePart52_2240_2306_4356.close
  · exact E19OutsideThreePart52_2240_2306_4360.close
  · exact E19OutsideThreePart52_2240_2306_4368.close
  · exact E19OutsideThreePart52_2240_2306_4384.close
  · exact E19OutsideThreePart52_2240_2306_4416.close
  · exact E19OutsideThreePart52_2240_2306_4610.close
  · exact E19OutsideThreePart52_2240_2306_4612.close
  · exact E19OutsideThreePart52_2240_2306_4616.close
  · exact E19OutsideThreePart52_2240_2306_4624.close
  · exact E19OutsideThreePart52_2240_2306_4640.close
  · exact E19OutsideThreePart52_2240_2306_4672.close
  · exact E19OutsideThreePart52_2240_2306_4736.close
  · exact E19OutsideThreePart52_2240_2306_4864.close
  · exact E19OutsideThreePart52_2240_2306_6148.close
  · exact E19OutsideThreePart52_2240_2306_6152.close
  · exact E19OutsideThreePart52_2240_2306_6160.close
  · exact E19OutsideThreePart52_2240_2306_6176.close
  · exact E19OutsideThreePart52_2240_2306_6656.close
  · exact E19OutsideThreePart52_2240_2592_3328.close
  · exact E19OutsideThreePart52_2240_2592_4354.close
  · exact E19OutsideThreePart52_2240_2592_4356.close
  · exact E19OutsideThreePart52_2240_2592_4384.close
  · exact E19OutsideThreePart52_2240_2592_4416.close
  · exact E19OutsideThreePart52_2240_2592_4610.close
  · exact E19OutsideThreePart52_2240_2592_4612.close
  · exact E19OutsideThreePart52_2240_2592_4672.close
  · exact E19OutsideThreePart52_2240_2592_4736.close
  · exact E19OutsideThreePart52_2240_2592_4864.close
  · exact E19OutsideThreePart52_2240_2592_5122.close
  · exact E19OutsideThreePart52_2240_2592_5124.close
  · exact E19OutsideThreePart52_2240_2592_5152.close
  · exact E19OutsideThreePart52_2240_2592_5184.close
  · exact E19OutsideThreePart52_2240_2592_5248.close
  · exact E19OutsideThreePart52_2240_2592_5376.close
  · exact E19OutsideThreePart52_2240_2592_6146.close
  · exact E19OutsideThreePart52_2240_2592_6148.close
  · exact E19OutsideThreePart52_2240_2592_6400.close
  · exact E19OutsideThreePart52_2240_2592_7168.close
  · exact E19OutsideThreePart52_2240_4384_4610.close
  · exact E19OutsideThreePart52_2240_4384_4612.close
  · exact E19OutsideThreePart52_2240_4384_4672.close
  · exact E19OutsideThreePart52_2240_4384_4736.close
  · exact E19OutsideThreePart52_2240_4384_6146.close
  · exact E19OutsideThreePart52_2240_4384_6148.close
  · exact E19OutsideThreePart52_2240_4384_6656.close
  · exact E19OutsideThreePart52_2240_4864_6146.close
  · exact E19OutsideThreePart52_2240_4864_6148.close
  · exact E19OutsideThreePart52_2240_4864_6176.close
  · exact E19OutsideThreePart52_2240_4864_7168.close

/-! Erdős 19 degree-five star branch. -/
