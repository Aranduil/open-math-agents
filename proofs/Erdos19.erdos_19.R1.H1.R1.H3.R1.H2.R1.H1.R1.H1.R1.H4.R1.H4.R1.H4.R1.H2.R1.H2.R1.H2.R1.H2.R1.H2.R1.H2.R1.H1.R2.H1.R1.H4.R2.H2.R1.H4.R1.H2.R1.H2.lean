import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H2_R1_H4_R1_H2_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_196_584_2128

private def tables : List (Nat × List (Nat × Nat)) := [
  (24512205822976, [(27,0xc01c0020062000218202006020101500100508040141010050210014020804c002012104804810101120044444010110804044110010900803400020c800803010020b000102a00500a2004028100109200202420080902)]),
  (59434101418241, [(22,0x800640004188004060800098040205200081420020d02008140402050080152202004500021120000c421001090000b200004c200803020440a2020028100409082002412000902)]),
  (38161624564738, [(28,0x806800011820800602200180400160084015001005200401440100508040140818050104014024004a0000321000848100252020804500011120000c240800d00000b200002c200043020040c020012a01010a040012480800908)]),
  (64607592395267, [(29,0x3c00000e200041500010520080944001050084013001004a004012201004840005204080480a001140800448200110880044128011022004240008d000803080010c020202a02004a208002812000a0200224800089080022410040902)]),
  (20351203421318, [(23,0x3a000116400401804008510004142000850200094020804a000032204004840101204000c8080051408004421041090000b400010c080803010004c020012881000a040082808800920)]),
  (26526033255176, [(21,0x81c000806010801440040508008140444048810012106004810021202002450000912000244400211020083400020c208003020100c048002a00100a048002480100904)]),
  (81159123413257, [(25,0x80190004062001018080406010021802002510020140800250100033000104a000412200104841001204000c5000031028004243000c808003022200c044082880008a0440028080809202002420800902)]),
  (5881309897869, [(27,0x81c00001620100182040060202018044006008081480020510008142008050400214081004c002012800404880401140080448040111010044108010900083200400c040102a00004a2001028088009208002420080904)]),
  (68308100043662, [(20,0xe802001900004620001180400150400094040084840801120008444010110480044080410900803400800c80002b020004a8002028802009200802420200902)]),
  (106361180029711, [(29,0x3c00000e800003820000e0200058024005400201440400504100540440050080412800404840081140200448000511002044104010902003400800c800403080a00c080102c00400a200202810200a0201024810009080102410040902)]),
  (91382375227669, [(23,0x2188000860200818040405200081410000d020401280800484044120200245010811200044421000c804003081000c080023010040a800402880100a04000a808400908000a410010902)]),
  (83074755134870, [(23,0x10019000806200081820400601010148004050800034080205008801280201488002121022048100811401004480021090000b202200c080843012000c020012c00010a800042880004902)]),
  (6891488024600, [(15,0x1001900001620100182040060202014200085010003300000c812000d000403200400c020042880040a041002808080904)]),
  (3899882922265, [(21,0x801c008006200021500010520004144001050820012802004880005202008444001110840044120010901003400120c802003010400b008002880040a021002420100902)]),
  (96865020922402, [(30,0xf002001880800608200180880060100418020805400003480000d08000341001050100034021104a0040122011048408012040804500201120008444024110808044102011020104240400c080603008800a200202810010a020202480002904)]),
  (4609055163555, [(20,0x4062001018080406010041500200520040144010050404014040014c000032800014410040d004003201000c204003008400b000102a00800a040202480010908)]),
  (84770444331812, [(18,0x4680200188000460200218020085400009408001488010121000144800811100804410004d00000b080004c040022a02000a040102420040904)]),
  (48930605081254, [(25,0x219000016200005808100601100180200851000034208005040401404000d0080413000284881001202040450010111020044201011040084240800d001003200400c020082c00080a040082480020908)]),
  (23965131644200, [(25,0x588020060104018028005200081440001508200141080050200094040014c0002122000248100212024004481001102000c240200d000203200200c200203020080c040402c00002a800202880040902)]),
  (3454499626415, [(20,0x206080101804010600840150000451000114200405010021202100444020110810044104011020403201000c04020300a000a8000228100209080202410220902)]),
  (76255681198896, [(16,0x100680001148002050404014080205010201204080480804114001044204011040403400100c800043080100c080202c00080904)]),
  (81076444471473, [(10,0x806400011480200510080128001048404012041004808100c20000aa00002a02)]),
  (92142768792628, [(3,0x98204004420080b00)]),
  (53125931218485, [(17,0x2001a008006400401820100600800341000150200034028004c00201280200480a0011042003020200c042013008010b000802808010904)]),
  (29399631044150, [(12,0x8006800041820400520100144040050800114082004a000812101004410009102000ac00002904)]),
  (108873197951929, [(9,0x9c004006021001802000c4200031021003400800c020042c00010a80)]),
  (74079689811007, [(9,0x3900000e008011410400502020120410048080111100084420020c20)]),
  (39815052528321, [(3,0x214080104440008c02)]),
  (100691910139970, [(3,0x3c001004880008b00)]),
  (100919712208968, [(3,0x10014200024c00400c08)]),
  (53628662002379, [(3,0x10018080014408200c20)]),
  (79410556994764, [(4,0x4068000051020013010800c02)]),
  (92618878992717, [(3,0x8014081004408010c02)]),
  (81744380505423, [(3,0x201a000204408020c20)]),
  (2277543853137, [(5,0x201a0002050200111082003010004902)]),
  (75491223688790, [(5,0x101a0040052008014200104440040902)]),
  (100298791144162, [(6,0x1068010014800504440008c200023010100c02)]),
  (40250775232867, [(3,0x8018200044408008d00)]),
  (108592389960938, [(3,0x801a001004410008c02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 2128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 2128] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_2128


namespace E19OutsideThreePart52_196_584_2336

private def tables : List (Nat × List (Nat × Nat)) := [
  (33308293602304, [(17,0x401c00020620080180804054004014201005040401408400500820130008048412012040803100200c100803010040a800022840100a04)]),
  (112358836218113, [(14,0x4060400098048005200081420020d0200814020014a000112202004500002c800013100004c082002811000a02)]),
  (59238823105157, [(19,0x9a00002620002184000260200814800805080201410080500804130080048800032040014500002c80000b040002c080103010100c022002810020a02)]),
  (90730668239366, [(21,0x3a00110620004181010060204018020085400021440010508002141000850100094020804a000032204004840101204000c808008c100043020200c040082841020a04)]),
  (162043927304, [(13,0x281c0001060402018040025400801440020501000930020048100212020103010008c020202840048a02)]),
  (26810352978826, [(20,0x100680040188010260210018020105100041420020504004140801050100213000024a000112100084500020c808003040008c082002a00800a102002810820a02)]),
  (88310320145549, [(21,0x100588040061010018084806011001802020520008142008050400214081004c0020128004048808012101004502020c800013100002c101003010040a808002810040a02)]),
  (77114930484110, [(14,0x4620010184002060200118040015040009404000c880021210000c810800c802003100808c080012a00080a04)]),
  (44966229551887, [(19,0x401810000e020003804000e0090015004805100005404400500804128010048401212040204500020c802003100200c103003022000c020082a00080a04)]),
  (82882587238677, [(25,0x21c00008620002984080060400218080206010101480000d080081410000d0200034021004a0040121010048104412020024501000c804003101000c080023012000c020102a00008a100402810100a02)]),
  (83047582228761, [(15,0x101810400601002150001052000414088004a008012200014808120c802003101000c082003010080a80c002840040a02)]),
  (57385613314083, [(15,0x101880014604010180801054004014801005080401408000cc000032104003200002c402003010010c020042810004a02)]),
  (5605615586084, [(7,0x11a00000d10000940800250080052200013010008a80)]),
  (41938527460389, [(12,0x40060100814400105040081404000ca002012040084808040c801103100010a800012840040a02)]),
  (40134512059046, [(13,0x5880001610002144010050100413000084a0008122040048081011404003200400c102003008010a80)]),
  (54825955918889, [(7,0x100181002052000054020884c010012020803040020a80)]),
  (12252740656559, [(13,0x21a00000e008401500004510001142004050100212201004500100c400083040002c048002840200a02)]),
  (56464471897008, [(7,0xc01a00004520008141010050202012020803100010c10)]),
  (37027260703793, [(12,0x1610000580200452000114040804c004012201004810400c100403010040c02000a840002a02)]),
  (56958396703796, [(5,0x980404050100814024004c00004c40)]),
  (383756928309, [(18,0x80061004018020205400003480000d0400054080804a0001122020048408012048004808800c100203020800c040213008080a800802840010a04)]),
  (47460463294908, [(3,0x2001a00000d010010c40)]),
  (31714257877182, [(3,0x58100024c00100c08)]),
  (26492483114432, [(3,0x10018101004880800c02)]),
  (39643275338049, [(5,0x81804000c8808012020023040200c02)]),
  (21518483011650, [(5,0x3c0010048802011400012a00200a10)]),
  (98969747825604, [(8,0x46100101804000d4000113000024808200c800803020200a02)]),
  (66233572579400, [(9,0x2001a0000460110014404005020041404040500a0012201003100440c02)]),
  (9641460839115, [(4,0x8070000092200402812000a02)]),
  (63607562320102, [(3,0x218042005040010c02)]),
  (110213645075319, [(4,0x21068002015000103200004c02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 2336]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 2336] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_2336


namespace E19OutsideThreePart52_196_584_3088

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_3088


namespace E19OutsideThreePart52_196_584_3328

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_3328


namespace E19OutsideThreePart52_196_584_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_6148


namespace E19OutsideThreePart52_196_584_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 584, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 584, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_584_7168


namespace E19OutsideThreePart52_196_592_772

private def tables : List (Nat × List (Nat × Nat)) := [
  (59648590523137, [(32,0x2051000094040014a000112200014820021120000c4204011024004240003048100410800cc800023080004c100813020004c040023008400a801002880208a08008280800894080024820009088002408008890002204880080c00215002005200401420008490),(5,0x210190004060801018100426012001480)]),
  (20567291036674, [(32,0x800602200180410054004014801005100401408080501040140200448800052020804500091120000c2408010482003400002c80000b100002c200043020040c02200248080091020024200409020022240010842008204810054001014800105080401408004490),(4,0x8068020018400046082001810)]),
  (27189837312515, [(32,0x1004a0040122002048202012028004503001120800442080110200442400890480804108008d000803200200c400803080200c100803010010c028202a02000a208002821000a0201025000089200022421000902100212004084240020481025200401423000490),(8,0xf000003a00000e20000380401054000414802025100041402)]),
  (82878286807301, [(32,0x2601028148008050802014100104880041208010480802514040044400210482004048080d00000b200002c40000b080040c040403008800a800402880200a08008248010090802024080108901002120004842010203080052080014420005088001408020490),(1,0x9a00)]),
  (81989084588038, [(32,0x100620040182010060404018081006008061420008504200140800850100214020804a0008122080048208011408004421001090000b402000c800043020200c048002a00020a2002828088009200142422000890004212000254080014800025108041408800490),(2,0xe800041900)]),
  (36892748106375, [(32,0x80060820018040406008401500100510040142000150404014084004a00101202080448080110200242400810480084048020c800043080024c082002a00080a20020280801092001024401008480022108008812080203000854000114800085100041420010502),(3,0x21c008006802001840)]),
  (27626217179912, [(28,0x20700020180400254008014400205040081404000ca008012206004821801202001450000912020044400211020044120020d000083080020c100023008400a20000a500002908004224001081240114402005084001408200490)]),
  (58515652137225, [(32,0x4060401018080086008801480002510080142028050200094040104a004012200804820041202000c500201108000c40a0010902003402000c800083040200c04008288002094020024808009080012408010890400210806080c08114800405100101408020490),(2,0x2006400101820)]),
  (35951968113550, [(32,0x40610001180400150800094040104a000032200204822001140200448210111080044080210904004108200d002003200800c100023020400a800202880400a08010280810094008024802009100802420240902002212200084280020480405400021480208490),(2,0x8006400011880)]),
  (81639158625169, [(32,0x2006040801802100508010141004050100214024004a000412088004482001110800442002110240041210010420024048080c801003100080c100083020400c02000aa0100094040024800049100082421000902004210802080c00814802045080009408800490),(4,0x20068010019002006100401820)]),
  (106258338269330, [(22,0x106040401480000d04004140480050082012800104880011120000c4400030900104108004d000023101000a2000aa808200940080240a00889002020301005400401480002502)]),
  (39914759020052, [(28,0x20062020018408006010005802001540000344004850201014042004a010012200014820011202000c5002011200104440040d000103200040c400103080002c040103008008a08020244008090802024080025201001408020490)]),
  (11689262809365, [(32,0x8700000984000860200818040086008003500040520000342002050400034081004a00401220020482040120200245000811200044421000c084023010100a20040280800294010024804089101002420010902000a12001084204015000405200081440004490)]),
  (946008558486, [(32,0x2060810018104006021001802040510000340802050088012802004880081208120450040112001041080210128003400002c808003102000c208003042000c088043012000c020022a00090a20000a240040848204204804080c00214818005104001421000502),(4,0x4007001001a004006400011840)]),
  (99625589082647, [(29,0x418800106080041808010600800942004050200052200024808009140200448000311008041080110122003400080c102003011000c020802a00002a2000424800109020202240004848400204820080c01014800405080101409000490)]),
  (71487796157080, [(32,0x40064010058804006101001820400604100180810051002014200085010021402000c880003208000c8080111402004440201048040b040100c041003008010a202002820400a02000a4400809080012408800848800210800281200120320005100009422002502)]),
  (89326911533341, [(20,0x27000801880200602010141000444200030420023010040c020082880020a024002441000902000a240200812014203200054008014802005100081420800490)]),
  (107357593738398, [(23,0x1190000462000118080806008009500002508000941040050200211100084408100c800203040100c04000b008008a80000a808800940100244000889088021200028420801500002508)]),
  (57765433522977, [(19,0x41c0040068000218800105200041440010508004140400244401011080203102000c208003020040a80080280840092010024080408120041500100510)]),
  (3026426272290, [(30,0x8006802001900800620008184080060820018080106008201500000d200003420000d008401280100488002111001044202011024004108100c401003020180c020012a00800a200202820008910020224000284210020304005400041440008490)]),
  (82605661258915, [(13,0x101820010604010180801054008014801005040002c404003081000c102003011000c020012808002848)]),
  (10587769195300, [(18,0x270000118800046020021802000d10000940800250080811101004420002c204002a00008940010248040089008021220008420082048220510)]),
  (775558269477, [(22,0x1640020181002054000414100804a000112080804808020d001003100040c200013020010a800402880080a0800825000209100802240002842880204800880c8001440100502)]),
  (70611600855590, [(18,0x86400005880400600800348080050400034022004420800c201003041000a080102500020910100224040081200415000105080041408200490)]),
  (12964733163816, [(15,0x801c000016200081840200600a0014100803080080c10000a820002a020022500100920020224008080c0101420080502)]),
  (29880769152041, [(5,0x100181002052000211021002122000540)]),
  (54305100171563, [(22,0x20700080190000161008018202006040801808001540008148002050200211020023400008c040802820002a0200824800409100102408004848020204820080c2001500004510)]),
  (101948445438638, [(9,0x801a002006082000c10002301008094001024401008120041500008510)]),
  (30841406773807, [(5,0x41a0010054000114024003020002940)]),
  (36123506785072, [(13,0xc01a0010050200814040104500200c400403080010c104002820400a020202500080910000a120040842)]),
  (66324141247923, [(7,0x584020044404011080102822000a020042240010812)]),
  (23423278425140, [(3,0x98200205040002a08)]),
  (21155441614390, [(5,0x218400205401001480800304002080c)]),
  (91438444975415, [(3,0x10014080012820008890)]),
  (67381664816057, [(3,0x1001840000c408010890)]),
  (23194485663162, [(3,0x5a000402500040890)]),
  (47700000686143, [(7,0x384080050800114108005008010c080802240008842)]),
  (109492501488594, [(3,0x8019000013100002a02)]),
  (6703681888339, [(3,0x218201003008800940)]),
  (53127365272404, [(3,0x2018201005400020940)]),
  (63244083600341, [(3,0x801c00008444004080c)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010001000000000000000000),(3,0x0)] []), .inr (ends [(32,0x101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(32,0x10101010101010101010101000000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010101000000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010100)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(9,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(32,0x1010101010101010101000000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010001000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(32,0x101010101010101010101000000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(2,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(26,0x100)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10100)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010100)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(26,0x101010100)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010100)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010100)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010100)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010100)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010100)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010100)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010100)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010100)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 772]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 772] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_772


namespace E19OutsideThreePart52_196_592_776

private def tables : List (Nat × List (Nat × Nat)) := [
  (59408066324737, [(32,0x800640010182004060400098048205200089404020500801522000248108011400084481001090000c1204010421004048004c200023040200c081002880800a040122502000920a0024120009020202240040848020204820080c0021500a005200101441000504)]),
  (2975104992258, [(32,0x1005400401480100510040140808050104014024004a00021204001480820114000444800030902004120800d00000b200002c40000b080010c080103008008a80404281080092020024408009040022240010842008204900080c04015000405040021408004490),(6,0x80680200184000460820018108006022001804)]),
  (44782023356931, [(32,0x10500801128010048802012028004503001120800441020110200442400090480804108008d000803200200c400803080200c100803020200c040043008080a808002882000a0440028080089200022411000902100212004084240020481025201001413000490),(4,0xf0000038800105200809440)]),
  (100470506394245, [(32,0x805080201410080500a001220000c810401202001450080110400841218010120203400002c80000b100002c200103010100c022002a00100a202002810100940020248014090402024080108901402120004842040203004054020014820405108401408020490),(5,0x9a0000262000098200026020081480)]),
  (73144991753350, [(32,0xe8004419001006040401804008540002148001850800214100025008003220040481000320240042408010480024108002d000023040010c080803010020a800082881000a0402028080409040102408008890004212008081210015000025200041410002502)]),
  (107259328744071, [(32,0x150404014084004a01021220000c811001202080448080110200242400210480084048100c800083100030c200093020020c042202a00100a04020280801092001024402009040402120008842002204820080c002150000452000214400105040041408080490),(8,0x87002001840800608200180404060084015001005100401420)]),
  (36422310206216, [(27,0x281c000806400201808080601000950020051000814100205010003280600481100120200244808011100083080020c100023008400a2002028100029400042440100904004224001052040014412005044001408200490)]),
  (98751041022217, [(32,0x2005080801410200502000940420050080412800104880801202000c50000310280042408010122003402000c800083042000c040082880008a04008250008092020024402009042002408040848400210802080c030150004052001014400105040401408020490),(9,0x101c000406800801900040620010181004060201018040086008009440)]),
  (31345293319309, [(32,0x40060810018080806010081480020508008141002050200092800404880009204080448044110408041200110420013100002c101003010040a802012880040a0280024820009100022408080848003204810480c00115000405200401440100504000940a000490),(4,0x4007001001a004016201001840)]),
  (35883248636814, [(32,0x25010041280000c8800032044004502001110040441200110202041210010420803400800c802003040008c081002a00080a208002812040a02080250020092008024410009040902408008848800210a000812400203004054000214810005100201410208490),(5,0x200190000462001018400046010005420)]),
  (96809666544534, [(32,0x4006201011840020608100181040060110018020405100003408020500880128000148800812040024412000d00000b202000c408003082000c108003022000c048003008008a800042880100a040012440004902010212001081200294808005102001410040490)]),
  (80283830459032, [(32,0x40162010018404006081001810100510020142000850100214020804a000032200804810003202004450020110400142402010480804048100c80040b040400c020042880040a04000a4400049022002122000842000a04800480c00094820005104001410002502),(1,0x1001900)]),
  (5238660932762, [(28,0xf000401900000e200021808000e010041500080504040140408050090012800014880801204010450004112001244408011040504408020d008003202000c040102a00060a20010280810094002822401008480012030008540)]),
  (72304326410400, [(31,0x801c0020068008019002026200801840200608004180800254000814100045010081402000c88100111040044084090420013400004c400013040004c040043008400a0410028080409400202440080902800224002084840020300085200401411000490)]),
  (110541991656225, [(30,0x40068000218804006040041500010520004144001050800414080085008021204004480800911000244081010480044108080c408003082000c042003008020a800802880200a020102500140920100240804084801020480105400401440080504)]),
  (108596680464930, [(32,0x800620008184080060820018040106008201500000d20000342001050100034021004a00801204100480820112000844408011040804408100c401003020080c020042a00800a2002028100809200022440008904001224000284202020304005404001480010510)]),
  (93119741199523, [(14,0x1060401018080105400401404000ca01000c804003081000c104003020004a0202024804009040012108002490)]),
  (10587769293604, [(26,0x27000011808008600800344000250200094020404a0002122002045000811100804410004c80000b080004c100013010002a2000225000409200102410400890080212200084210015004005200801440200490)]),
  (70611599794214, [(26,0x86401001802000d40002144080050400034040084a0002122010048100412020404440800d00c003200400c102003008080a0401025004008900102108400812400203001054010014800105040041408200490)]),
  (22625437915819, [(11,0x80181020060200814080084408008c20000a80802092080022400808121002031000510)]),
  (62511784279088, [(6,0x2050400814080104500200940400244000480c)]),
  (4162519868466, [(21,0x21900020608008180200252004014200805040009408080501100128020045002011100803100002c10000b010020a20001281020094040021090008124001440100502)]),
  (66324141247923, [(18,0x206800005900001610000580880052000094402004440020c400083020080c022002882000a02002241000890200422400808480042048002510)]),
  (65204720800820, [(10,0x2680000990002052001014040013100020a8000828088008421002048800502)]),
  (70718150870581, [(23,0x401a0002064004018101006008003500000d202001410000d02002120200245000811200204408080c202003040800c080013008080a8004028820009404002120004842001204900080c)]),
  (65135957056182, [(11,0x41900010601100144000450200051100024408800c201002a01000a020082242000812)]),
  (65050165908791, [(18,0x2006800801900001602100144040050200054040014a000051101004408080c020022a00020a02100250004090200222404008480102048002502)]),
  (67450384293049, [(3,0x8c081002500020502)]),
  (23193286092218, [(4,0x80054000412800203200002902)]),
  (46591899124287, [(8,0xe40100140880050080111100103080010c08002210801080c)]),
  (5772625547712, [(6,0x40060080094082003400800c80020280808080c)]),
  (46411437771329, [(3,0x201802008501000280c)]),
  (61817758752834, [(3,0x1018020205010004a80)]),
  (102087943309384, [(3,0x101402000a501000812)]),
  (15742465258187, [(7,0x201c0040062000414102004440200c08000a048008502)]),
  (99591736044880, [(3,0x41c002002500100812)]),
  (38011752496209, [(3,0x201a000044440080842)]),
  (5616696398426, [(3,0x214402003021000940)]),
  (109201708474994, [(3,0x818200025100020940)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x101010101010101010101010101010100000000000000000000000000000000),(10,0x0)] []), .inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x10101010001000000000000000000),(3,0x0)] []), .inr (ends [(32,0x101010101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(32,0x10101010101010101010101000000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010101000000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(9,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(32,0x1010101010101010100000000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x1000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010001000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x10101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x101010101010101000000000000000000),(3,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(32,0x101010101010101010101000000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(7,0x0)] []), .inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101000000000000000000000000),(6,0x0)] []), .inr (ends [(32,0x1010000000000000000000000000000),(8,0x0)] []), .inr (ends [(32,0x101010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101010101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010101010101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010101010101010000000000000000),(2,0x0)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x10101010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010101010000000000)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x0),(2,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x1000000000000)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x10100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(31,0x1010000000000)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(31,0x101010000000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x1010101000000000000)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(31,0x10101010000000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(31,0x1010101010000000000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 776]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 776] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_776


namespace E19OutsideThreePart52_196_592_1296

private def tables : List (Nat × List (Nat × Nat)) := [
  (64547085157378, [(29,0x201a00800610001182080060420018088006010401480100510040140808050104014020204c0002120400848082011400044481003090000b200002c40000b080090c080103008080a08004281080092020024100088900042108020812)]),
  (44395419275909, [(28,0x268000099000026200009820002604000980802052002014200805008081280800488000514080044800810902004120002c801003100002c20000b020100c020202c00100a20200281010090802024080108901002120004842)]),
  (2776247772294, [(28,0xe8000419001006040401804008520080144001850800094020804a00003220000c82000320280044201011044004240800c200043020200c040082c00020a800082881000a04020280804090801024100409020022240010848)]),
  (97994961361672, [(21,0x281c00080601080544002050100032804004821801204400480800912020044200211020083080004c080023008002b001002880080a04000a5000029080402410010890)]),
  (49719559115017, [(32,0x2006400101820040604010180800860088014800025100801420280502000940400850080033000104a004012204104810041202000c50000310280042400210128083200020c080883010008b000082880008a0400825000809202002420010890400210806080c)]),
  (72966017688458, [(29,0x401c0000468004018800026020401802010510004142001050200414040024a000112200044820003204040450002110800244100810900804122000c808003100008c088043010200a802002810800a020012500100904000a240050842)]),
  (15440728949004, [(32,0x8601002180201052000814408005080081408020500820128008048202012040044808009140002441004109002041200810420803200200c400803020240c04000ac00010a802002880080a080202809000940000a48010090800422401008484002108400812),(4,0x2068000099000086200021820)]),
  (101710082811021, [(27,0x10058804006008081480080510008142000850202014020804a000212080c04480401104200424001104800441082010120083200004c400803010060a802002880040a0220024801009080082240008842001204810480c)]),
  (32184891913105, [(30,0x40064004018202006009001440100508100140804050110014028804c01001280010482001120480044820011084004120080c801003100200c201003010400c021002c00100a040042809000940080248100090840024080028900082120010842)]),
  (41015623291667, [(31,0x4190001060400418040186008801480040508200140880050110013000014a000212200014821001140400442008110400242400210480044108002c80000b080400c080403012000b000022a00400a0802025020009201002422000904001212010080c)]),
  (38056067047701, [(32,0x8620002984000860200818040205200081440000d080003408000d00840128002048204012020024500081120404442004110202042400810420204048040c804003020088c040022c00100a200402810100a021002420010902000a120002842004204800480c)]),
  (100658015962006, [(30,0x40068010018804046100081820400602100180440060080034080105008805220220481008114000244100030480104108002c808003102000c200103022010c042003008004b000022a00010a20004242010090400124080028900102120810812)]),
  (80277465602712, [(29,0x58804006101001820400604100180808050800214040085008003300000c880003208000c80801114000444802010480204108100c808003100010a202002820040a0410028080809400202420040904001240a000842000a04800480c)]),
  (66561526545185, [(25,0x41c004006800021880400604004148001051000414200084820011202002448002110400244081010480203102000c202003008200a800802880040a04080280840092011024204009020082240040812)]),
  (29431885600802, [(27,0x2001c008006200081840800608200180401060080414040804c0040128020048104012020804480041108080440802109040041080210120403100400c080603008010a802002880080a080202480008904001224002080c)]),
  (36976048261924, [(22,0x27000011880004602001180400860082014040404a0000522002045000051200804412001090000b080008a80000a880008940010248020090801024104008900802122000842)]),
  (106693888148005, [(25,0x100590008060400814400205010005300000ca00021204001448000510220041204010120103080008c040402c00100a800402880080a0800128080029400082410200890000a122000842081204800880c)]),
  (26631134782118, [(17,0x2190000162000034800805100003420000d0100a122010048108011082803008008b004002820080a0401025000209201002240400812)]),
  (94367220537640, [(28,0x162000818402006082001480020510000542010050080053000044880021204008480900110800244110011020404120200c400803080080c084203010100b00000aa00002a08000a8081089400102408080890010204908080c)]),
  (15271917291819, [(22,0x2070000058402006080801810200602080180402050204013000014882001208000c81010120210045004011200084408008c400023010010a04000a8080609200102408004848)]),
  (106492250962736, [(26,0x3006800801880004520008144010050200814040804808041140010442040110410042401010480403200200c400023080100c080202c01000a0802025000089200202411000902000a120040842400204800480c)]),
  (10707649842225, [(19,0x58800016081001480200510001142000450200114040804c0040122010048200211402004408040c02000aa00040a048002500080904400212100080c)]),
  (4757928349107, [(20,0x170000058400016042001420000c820081204020480840110410041200090420203009000b00000a812000a02020248000890400422400808488002108010812)]),
  (21209253188660, [(17,0x9a00002620008142004050100814024004c001011204004410041048001410810101220030088009402002420080902200224000280c)]),
  (55790083054262, [(7,0x41c000204a000812200024409000a80000a420004812)]),
  (3477515048247, [(14,0x2006040005808200601100148040050200054040403080080c020022a00004a080082808400940010240800280c)]),
  (40993385913273, [(17,0x9c00400640100184010048820012080014808011140000c410100c402003008040b000102a00040a201002480400902080212002080c)]),
  (100476537837631, [(14,0xe100003810000e010201420080501040128008048802012020084420020c020102c00004a801002480008842)]),
  (61817758720066, [(10,0xf0002013000104a004012200804420010a080012408040848100210800480c)]),
  (62685922829252, [(7,0x101a0000461004012802004408002a08004210840080c)]),
  (92673373690056, [(3,0x59004005020040c02)]),
  (59653825016523, [(10,0x8070004013000404120400a200012820020a028002482000908000a04880080c)]),
  (91504648029388, [(3,0x2001a000014408008848)]),
  (21803416371533, [(4,0x20070000811401004420010812)]),
  (35546428451668, [(5,0x301c0010044801011020082108400812)]),
  (49480634281563, [(3,0x21a00002300a000940)]),
  (49801136973919, [(4,0x207000004940400204800880c)]),
  (31763970176234, [(4,0x1070008013000402820080940)]),
  (50388649943148, [(3,0x218080024c00200a80)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(32,0x0),(2,0x0)] []), .inr (ends [(32,0x0),(1,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1000000000000000000),(3,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x10000000000000000),(2,0x0)] []), .inr (ends [(30,0x100000000)] []), .inr (ends [(30,0x100000000)] []), .inr (ends [(30,0x100000000)] []), .inr (ends [(30,0x100000000)] []), .inr (ends [(31,0x10000000000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(22,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(32,0x101000000000000)] []), .inr (ends [(29,0x101000000)] []), .inr (ends [(29,0x101000000)] []), .inr (ends [(29,0x101000000)] []), .inr (ends [(29,0x101000000)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1000100000000000000000000),(4,0x0)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(32,0x10101000000000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(29,0x10101000000)] []), .inr (ends [(30,0x1010100000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(21,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101000100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000100000000000000),(1,0x0)] []), .inr (ends [(32,0x101000100000000000000),(1,0x0)] []), .inr (ends [(32,0x10100010000000000000000),(2,0x0)] []), .inr (ends [(30,0x101000100000000)] []), .inr (ends [(30,0x101000100000000)] []), .inr (ends [(30,0x101000100000000)] []), .inr (ends [(30,0x101000100000000)] []), .inr (ends [(31,0x10100010000000000)] []), .inr (ends [(26,0x1010001)] []), .inr (ends [(26,0x1010001)] []), .inr (ends [(26,0x1010001)] []), .inr (ends [(26,0x1010001)] []), .inr (ends [(26,0x1010001)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x10101010100000000)] []), .inr (ends [(30,0x10101010100000000)] []), .inr (ends [(30,0x10101010100000000)] []), .inr (ends [(30,0x10101010100000000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 1296]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 1296] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_1296


namespace E19OutsideThreePart52_196_592_2192

private def tables : List (Nat × List (Nat × Nat)) := [
  (24464209881857, [(26,0x2070020019000406080003808800520008144002050400094040014a0001122000148200052042004500021120000c420204c080013010080b001002880200a0820028100029408002482000908a002412002902)]),
  (20567282648066, [(27,0x221a00800610001182080060220018041005400401480100510040140808050104014020084c00021280008481000520208045000811202003400002c40000b080010c080103008010a0420024808009082082410020902)]),
  (62408569139715, [(27,0x3c000206020041500010520080944001050084013001044a00401220020482020120280045020011208004422001104a004408008d000a03080010c028002882010a088002812000a0201025000089200022420008904)]),
  (33228504175237, [(26,0x268000098200026020281480080508020141008050080413000204a0000320400145010011100203400002c40000b080040c040403008080b000402881000a08200281100094040024801009080102410080902)]),
  (20763520477190, [(22,0xe8000419001006080401808100601040180201050800094020804a00081220000c8108011400014442001108000b400010c080803011000a04008280a8009200102422000902)]),
  (26775133199112, [(22,0xa07001001a00080601080144004050800814100205010101220200481100120200245000091200024441000d000083100100c041002820180a040202500002920000a420002904)]),
  (31681100163337, [(24,0x407000101a002006400401820040602010180400860080094400805020009404000cc000412800104881001204000c5000031028803010400c020082880008a0400825000809202002420800902)]),
  (2485738578826, [(23,0x11a0010060802098081006010401802010520004144002050400414080024a00011220004482000320402044400211080024412000c400023022010c040402810800a020012501000904)]),
  (24449424393739, [(23,0x20019000406080021480004510001142020050400053000014a0000522000148200052040024480020d002003080400c088003010200c021002c00002a080202810400a021002500400902)]),
  (40510753556877, [(20,0x4007000201804400600808148002050802014100024c0000928004048800092041804480401108001b100400c20100b020004a20040a820040a028002480002902)]),
  (698960438158, [(25,0x5c00800640010184000460100054800015080009404000cc000032200204820003204800450200112000844401011040803400008c082003010800c020202880400a0808025002009200802420204902)]),
  (36713448318991, [(27,0x201840800602000380400160090015004805101001420400504002540440050081052800014820021204220448000511002044100811022003400800c402803022000c028002c00080a200202810084a020102481000908)]),
  (5775005365137, [(26,0x400640040182020060084014200405040101404008500a001300010482002120280044820011108004420400c400093020400c041003008400b000082820100a04001280900494040024810009084002411000902)]),
  (106383697627282, [(25,0x41a00010608004180820060104014800205080003410010501001130009048800412080804808011120000c4400151040013400008c400303010002b004102880040a08000a8082009200022420200902)]),
  (20463881003029, [(18,0x87000021840020601004180204052000034101004a0008120810048080091404044420040d002003020100a200402810100a021002420010902)]),
  (6099948995478, [(26,0x40070014019000046100081820400601100180204051000034080205008801280201488008120402045004011108003402000c408003082010c048003008004b000042880008a080402810400a020042420004902)]),
  (36406503514136, [(20,0xe80100190040061010018200805080021408000cc0000320400444800111100044408002d00000b100002c041003008010a202002820410a02000a500082904)]),
  (42107911987481, [(18,0x20070000215000105100005280200488000520400148080111084004410800c402003010400b004002880080a0801028084009201002420100902)]),
  (38497950769434, [(21,0x401900000e080041500080520020144008050402014044004a0000522000148201012020104408008c408003010080c020802820008a0401028081009400202410400902)]),
  (46392511661084, [(15,0x3840002601008142002050400814020104c0000922000148088011100083080200c048003009000b000012820010940)]),
  (4988942498593, [(15,0x1001a0000860100414800105080081410008482000312000244401011080024408080c408003082000c082083008400902)]),
  (11839699523618, [(19,0x81840800608200180880060100418020805400003410010501080120400844402411080804409000c201003020180c022002880080a084002500008904)]),
  (80962293156644, [(20,0x27000011808004601002150000250804014080025008101280001488004120202044402011040103400004c080013010040b004002810008940000a481000908)]),
  (71075591359781, [(11,0x5900400601008140400848800112080084808040c200402c00010a200042808002940)]),
  (98703343092265, [(11,0x219000205040005402080480802114040044200211040803080010c020202c00080902)]),
  (110764609243435, [(15,0x101a0000161000855000205200081408040488000320404048084011080084408100c200023010200a08000a808020920)]),
  (38872336089904, [(11,0xc01a00100502008140401045000411081004410110c200403008004a040042808010940)]),
  (26702891493938, [(14,0x80610008182002060080094804004a0100120820045000111040083100002c20000b010040a080012810800908)]),
  (31139769159091, [(11,0x58400016082001480000c8200812021004410080c024002c00002a040022410008902)]),
  (91455615964212, [(4,0x4061000814200205009001108)]),
  (109116371835446, [(20,0x106800021840010608004180801060080815004005200011408400500a001220800482200120210044100091022003080800c04000ac00400a08000a420002904)]),
  (32197292661689, [(11,0x89c004006008081480100482001114000244800031021003400800c020402c00080904)]),
  (11554628581820, [(5,0x11a0040061000051080103400100b00)]),
  (74088279752767, [(11,0x3900000e010201500400502020122010048080211080084408010c080083008040b00)]),
  (32101294410433, [(3,0x2018020023080040940)]),
  (105798223798338, [(3,0x1018020804c00002d00)]),
  (89211613092804, [(9,0x101a00000d02000340400844808011020083400020c02000ac00040a20)]),
  (54276365928648, [(9,0x1001408010501001120200444200091041003400040c020402880002902)]),
  (92240920822093, [(3,0x10018022005010010c20)]),
  (2827330075729, [(3,0x818022005020011120)]),
  (53140250178260, [(3,0x201a000205400020940)]),
  (30248131664853, [(3,0x1015002003080004940)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 2192]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 2192] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_2192


namespace E19OutsideThreePart52_196_592_2308

private def tables : List (Nat × List (Nat × Nat)) := [
  (112425148656385, [(21,0x80184004060801018108005200081440022501000528000448800052080014810021120000c42000cc802023080004c100813020008c021002a00400a200822820800a02)]),
  (93126468535298, [(24,0x80680100188080061000118208006042001808100540040148020051004014201005020601404100500802120400148082011400044480002c80000b100002c200043020040c024002820040a02)]),
  (18389451942403, [(23,0x3c00000e2000218100105400041480002510004142001050404013001044a00401220020482020120280045020011208004420200c800803040010c028202a02000a208042822000a02)]),
  (47693956649605, [(17,0x9a00002620000982000260202814800805080201410080500a001220000c8100051404004440002c80000b100002c200203008100a20)]),
  (47115342651398, [(20,0xe8004018801006080401810100602040180200854000214800185080021410002500820128002048800032048004420008c100043020020a800082880080a02)]),
  (72077120195207, [(21,0x21c00800680004184080060801018021005400401440100508000541010050200213004004a0100120201045008011200083200010c200093020800a800202880080a02)]),
  (127014308616, [(19,0x81c000406080801440040508008141002050101012204004820801204400480800514000244800091100083200020c100403008100a801002880100a02)]),
  (93700024210697, [(20,0x406080101810040602002180200252000094400025080209408000cc00041280100488004120401048080031408003200200c200083040008a800022880008a08)]),
  (102538469487505, [(20,0x100608000981020060084014200405040101404008500a0013004004a00041208008480a00112080044420011080203200408c400203040020c081003008008a08)]),
  (71152080898194, [(20,0x2060808418101005200081420000d0400414040044c0020128009048800412080804808011120000c440008c400203040080c080203008002a804002880002a02)]),
  (82058006987029, [(21,0x8188000261000218080086008003500040520000342002050400034081004a00401220120482040120200245000811200044420080c104003020100a200202820100a02)]),
  (9742106297238, [(18,0x40068000118404006021001802040510000340804050100814022004a0080122022048100811408003102000c208003042000c020022a00010a20)]),
  (53895610112664, [(21,0x58804006101001820400602040144008050800214040085008003300000c880003208000c8080111402004440100c800103100002c101003008010a202002820400a02)]),
  (82274437765401, [(17,0x801c00004602002150001050200052802004880005204001480808112000844400111080083200010c400242a01000a200402820080a02)]),
  (20635792185890, [(19,0x200188002061020018080106008003500000d200003404000d0082013001004a0080120408044800211100104420100c401003020010a802002880080a08)]),
  (91421088945315, [(8,0x4060204014401005040005300000ca000032040084480005110)]),
  (45782216559396, [(13,0x101a0000462000218021005020009404002500810128000148800031400204440004c100013020008a80)]),
  (35822488259109, [(8,0x2608008150001050400112080804810400c400103080080a08)]),
  (39794216163887, [(14,0x106800049880000e008401500004501001140202048804011100804421000c800403101000c208002a00008a08)]),
  (53715692829488, [(10,0x1006800801880020510008141010050202012020104420100c200013009000a08)]),
  (22335082007987, [(6,0x20680000944010044808011100083040020c08)]),
  (30001034470452, [(4,0x260080814020404820020a80)]),
  (38747585714870, [(12,0x1061002018204005100011408400500880128080048220012020014440002c200803020200a02)]),
  (100476546226239, [(10,0xe10001141040050220014020084c002012040044440020c400103080020c02)]),
  (111094333113025, [(8,0x206200201802008510020130008048201011400104440008c20)]),
  (81926552659145, [(3,0x818021005100801108)]),
  (82569823663434, [(9,0x818800046009001440200504100140840050108013000024820020c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 2308]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 2308] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_2308


namespace E19OutsideThreePart52_196_592_2320

private def tables : List (Nat × List (Nat × Nat)) := [
  (107236825279233, [(20,0x207000101820002601200148002051000814100225010005220800482200120480048088011400044480008c800033080200c080023008400a200822820800a04)]),
  (90936035214338, [(21,0x21a008006100011820800602200180410054004014801005100401408080501040140200848100052020804500011120000b200002c40000b080010c080103008010a04)]),
  (53191512298117, [(19,0x9a0000262000098200026020081480080508020141008050080413000204a020012200014500002c80000b080002c080103010100c020402880800a04)]),
  (1261554670344, [(16,0xa07000011808080601000950020051000814100205010003280400482080120440048080091200043080008c021002880080a04)]),
  (93253751318793, [(22,0x407000101a0004062004018200406020101804008600800950000251000094100805020009404000cc000412800104881001204000c502000c808803010400c020082880008a04)]),
  (99352283489162, [(23,0x11a00100620040182000260204038041006008041440010508008141001050200414040024a0001122000448200032048003202000c40000b080008c080043010802a800402810800a02)]),
  (110510130551949, [(21,0x1001c0040162010018404006080201804020520008142008050400093000024a0010122000248102011200013100002c20000b020400c040102a00006a20040a820040a02)]),
  (71056883307406, [(14,0x462001018400046010005420002501080122002048220011402004480800c80000b020400a800202880400a08)]),
  (71201473120402, [(18,0x1060800418082006010401480020508000341001050100113000104880041208080480900114000231000c0c04000aa01040a200102820002a02)]),
  (20463855837461, [(20,0x8700002188000861000218080206010101480000d080081410000d02000340212048204012020204481000c801003101800c082002a00100a200402810100a02)]),
  (12701716448150, [(24,0x4006201011840420608100180840060110018020405400201480000d0200814020804a000052200204810081140100b202200c408003082000c088043012000c020042a00010a200022820400a02)]),
  (1119051979416, [(21,0x58804006101001820020600840144008050800214040085008201300000c880003208000c8080111400044480100c801003008080a800042880800a080102810400a02)]),
  (80857392495393, [(15,0x41c004006800021880000e08004148002050400214020084820021140000c480002c408003082000c042003008002a02)]),
  (20635792545826, [(18,0x80062000818400106008201500000d0400414040804c0040128020048104012020804480100c404003080400c080603008010a802002880080a08)]),
  (35427227837094, [(15,0x58801006011001802000d200021440000d0800034020104c000212081004810400c403003008400a804002820080a04)]),
  (66782801467688, [(17,0x801c000016200881840100600a00148002051000054200014c00101208008481002120240045010011200803080080c04000aa00002a02)]),
  (21015998596137, [(7,0x100180402150082012040044480004c040082a00010a02)]),
  (50463235672363, [(12,0x161008018080015400081440020502040130004048084011200023100008c040802820002a02)]),
  (53715692829488, [(3,0x814400804a01000a08)]),
  (107464673240113, [(7,0x1140880050082013001004810100c20000aa00020a20)]),
  (22341522953651, [(11,0x401880001600a001500000c820020c400043020020c040203008010a80000a810010a02)]),
  (81793451073599, [(8,0xe10020180240050220014020804a000211200083200004a04)]),
  (111265460718273, [(3,0x214020804820008c20)]),
  (45093678226372, [(4,0x461000035000104820800c80)]),
  (6877677925067, [(3,0x414401004c02000c08)]),
  (44925368511823, [(3,0x54020104820010c04)]),
  (75911596978671, [(3,0x98208005400101208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 2320]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 2320] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_2320


namespace E19OutsideThreePart52_196_592_2816

private def tables : List (Nat × List (Nat × Nat)) := [
  (110775872858881, [(14,0x4060801018100026010401802020540200148002051000894040013200008c200013040004c080013010008c02)]),
  (91674413372037, [(12,0x26200009820002602028148008050802014100805008002c80000b100002c200103010080c02)]),
  (37960577721478, [(12,0x10060400418081106010041802008520002142000850400094020103080008c100043020200c04)]),
  (45688825399943, [(16,0x800610200182002060220018040406008401500100510040142000150404014080403200020c400043080080c100093020020c04)]),
  (1237938117384, [(4,0x8060108014400205040008c02)]),
  (832728942738, [(6,0x210604080180410052000814200105010008c40)]),
  (20463855837461, [(14,0x862000218400206010101480000d080081410000d0200034024003200400c400403081000c080403010100c02)]),
  (8853425750934, [(18,0x400620101184042060810018104006020009804400600820148004051000034080205008002c808803100008c208003042000c080043012000c02)]),
  (29256844904983, [(3,0x418800025080080c10)]),
  (82824201953561, [(3,0x1018100105080020c80)]),
  (83603956775713, [(3,0x10018100105080800c02)]),
  (22770331686051, [(11,0x1018800406080011810040602010180401054004014044003200002c402003010010c02)]),
  (91384700830761, [(3,0x98800205400200c10)]),
  (53715692829488, [(9,0x80188010060080814100205010100c800803100100c200043040100c08)]),
  (3563255569974, [(3,0x418080205402000c10)]),
  (44161928214972, [(6,0x8006040201808000d0200034040083200100c20)]),
  (47699988092991, [(3,0x38400805400004c02)]),
  (67302827494081, [(3,0x818080085010008c10)]),
  (1113212953540, [(6,0x461002014042003200004c204003040020c08)]),
  (81935142593737, [(3,0x58401005010200c02)]),
  (58895972316490, [(3,0x58024005022000c80)]),
  (74580016578893, [(6,0x800620100180220054002014201003200400c08)]),
  (97155603508052, [(3,0x2018800205400800c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 2816]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 2816] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_2816


namespace E19OutsideThreePart52_196_592_3074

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
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 3074]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 3074] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_3074


namespace E19OutsideThreePart52_196_592_3136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_3136


namespace E19OutsideThreePart52_196_592_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 592, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 592, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_592_6400


namespace E19OutsideThreePart52_196_770_1344

private def tables : List (Nat × List (Nat × Nat)) := [
  (28877895374080, [(32,0x3007000801a00020520040142010050404014045005008081280080488020121008048210012040424420081090000c108200c200803040200c080803008100a801002880400a100402820400a041002480008910020242008090400222400048488002108400812)]),
  (3532016386177, [(32,0x80052000814200205020009404001490001122000148400052040084481001110008442000910440042408010424004048008c800033040200c080013010028c021002880208a082002811000920002244200090820024100088900802120020842002204820080c),(4,0x80064001018200406040009804)]),
  (92061023351299, [(31,0x3c00000e2000414800105008401280100488008120840044800211108004422001104200424002105002241202010420803200200c200403040200c040043008080a808002902000a200042842000a08800281000892000224200089040102109000812)]),
  (6366387425286, [(30,0xe800441900100608040181010060204018020105082001408002500820128021049000032108004820003204020448200110840042410010502004122000c800023040010c080803012000a80200288080092001024100088900022140080842)]),
  (98533975799048, [(27,0x201c0008060100814800205080081408000ca000412104004820801204002448080911010044100410500014108020c800083040020c04002300a000a400102880080a10100282000292002024200029040202120008812)]),
  (11146165354764, [(32,0x87000081a00002640002182080050800814080205008201280080490200122008048202012048004481001110100442000910440042404810480803200008c100803020200c040042a00088a402002880080a08000a48040091000422404008504002108004812)]),
  (1963762327565, [(32,0x40162012018044006008005480020508020141000850200814020804a000092401c04480401110008442080109000441202010428004048020c801003080400c101003020400c020102a00080a400012880002a1020024820009100402420088842001204810480c),(1,0x1001c00)]),
  (44644306637710, [(29,0x1190004061001054100205020041280000c88010121002048200032042004480021110020442210110400842400810481004108800c800203080400a801402900080a20100282008092008024200048908402140008848800210a000812)]),
  (65192270172179, [(32,0x18600a001480800508002141080050200a14040014a00003240008488000520840044802011084004410009090002c1402210480203200080c20000b040400c080083008008a800022900400a08080248001091080024220009040042240004848008204810080c),(3,0x419000106100081804)]),
  (11222769227796, [(24,0xa006202001840800608200180800160080214080405011001280400488004121000148202011200104440040c802003020040c020802a00400a400042840400a0804024800809100202420002904)]),
  (109073535994391, [(32,0x1062000418200106020009804010600810148000250801014080405008005240001488000921080048100031104004420003104004424002105000241200090420203041000c020802a00100a40000a880020a1000424800109040412120100842400204820880c),(1,0x41900)]),
  (20169179386143, [(27,0x1001c0080064020018808006102001820000e022001804800600802142010050408014080014880401210400448000310804042404010500103081400c020802a00008a10020248080091002024200809040082140402842)]),
  (92430457658275, [(29,0x101a000406400101840010604010180401050800094081005010401402000ca00003204010448000510800442400410424003201000c200103040008a200022840400a08100281008092001024400109081002140020848000a10840080c)]),
  (83705292442404, [(28,0x462000118100046020011804008600802141000250200094020404a00005220040484040120800144800211102004140004c80000b080004c040083008008a801002840040920002242004090410022402088480022108020812)]),
  (19295863636517, [(32,0x400601020148002050802014088205010201402000ca0002124000248800212100084810005120800441004109028041202010420104048200c100013022000c020402a00002a400402880004a1000228100209100082410200890000a142000842080204808080c),(3,0x59000806041001808)]),
  (109526641640489, [(24,0xe400009880000e10000948000450800054020804900011220080484020120400844200211040404140004c040063009000a102022820004a04020248000891040022410008501002121000812)]),
  (89478719380779, [(18,0x207000801a00001610000548002050200054040014880003204000c4100410500084048008c800023020080a040202120002842020204840080c)]),
  (19936268911788, [(21,0x21c0000860800818100026020003408001500804128001049000812100204140002c801203010100a808202900100a1008024410009084002410200890020212000880c)]),
  (28818378590894, [(27,0x401880200610080182020060208018044005200003404000d008081210800482010111008041080810128003080008c040403008004a800012880004a10400282004091002024204009041002140002842040204840080c)]),
  (37223015267120, [(23,0x401a00200620001148000250400814040404900201220080481000911001044201010481004108100c800023080100c081002881000a080022480080910000a420080904080214000480c)]),
  (45749052712371, [(16,0x206800401880001600a00148080050800034080084a008011100083080020c08000b010100a40000a8100809200202240180848)]),
  (31119860339124, [(22,0x270000099000026200009820020504030140402050081012082003200800c080013010020a20000a820010a04010248008091020024202008900802140002848100204800280c)]),
  (89239421740343, [(8,0x200680080181000160210014804005020100c200203008008890)]),
  (42178796723129, [(25,0x9c0040064001018104006021001802200520010141000449004012080024810003110000c410008c080403010040a800102900040a200042840200a08040281001091010024201009048002140800812)]),
  (88193547897537, [(11,0x81808080600802140408049004012100023080008c100402880100a040082480020850)]),
  (63544888501188, [(5,0x118400805010020c080802880002a04)]),
  (89921047242949, [(12,0x10680080181020060200032080203080080c04000b008200a401002480400908004224200080c)]),
  (15224736456010, [(6,0x20061018014104005020002c042002900080910)]),
  (108341378057420, [(3,0x101802100214200080c)]),
  (67229175300429, [(3,0x10018020085040400c04)]),
  (32118613284947, [(5,0x2182000860084012801003200004a04)]),
  (20466358846421, [(6,0xe8000118200085040010c020802900100850)]),
  (44533233632854, [(5,0x2184000860081012200404820800a04)]),
  (105862683888087, [(3,0x5a002005040200812)]),
  (3391911775576, [(5,0x8181002060210012080803200800a04)]),
  (110072364635098, [(3,0x1018400085040004a04)]),
  (101928711754336, [(3,0x81a000025040040c04)]),
  (56743374242147, [(3,0x1018400084810008904)]),
  (55019298291980, [(3,0x218088004880080a04)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(32,0x0)] []), .inr (ends [(32,0x0),(3,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(31,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(32,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(30,0x0)] []), .inr (ends [(29,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x10000000000000000),(2,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(32,0x100000000000000),(1,0x0)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(30,0x100000000)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(22,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101000000000000000000),(3,0x0)] []), .inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(32,0x1010000000000000000),(2,0x0)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(30,0x10100000000)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inr (ends [(26,0x101)] []), .inl 0, .inl 0, .inr (ends [(20,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(32,0x1010100000000000000),(1,0x0)] []), .inr (ends [(30,0x1010100000000)] []), .inr (ends [(30,0x1010100000000)] []), .inr (ends [(30,0x1010100000000)] []), .inr (ends [(30,0x1010100000000)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(32,0x101010100000000000000),(1,0x0)] []), .inr (ends [(30,0x101010100000000)] []), .inr (ends [(30,0x101010100000000)] []), .inr (ends [(30,0x101010100000000)] []), .inr (ends [(30,0x101010100000000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(32,0x101010101000000000000)] []), .inr (ends [(32,0x101010101000000000000)] []), .inr (ends [(32,0x101010101000000000000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(30,0x10101010100000000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(31,0x101010101010000000000)] []), .inr (ends [(30,0x1010101010100000000)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inr (ends [(26,0x10101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(31,0x10101010101010000000000)] []), .inr (ends [(30,0x101010101010100000000)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(31,0x1010101010101010000000000)] []), .inr (ends [(30,0x10101010101010100000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(31,0x101010101010101010000000000)] []), .inr (ends [(30,0x1010101010101010100000000)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inr (ends [(26,0x10101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inr (ends [(26,0x1010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inr (ends [(26,0x1010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inr (ends [(26,0x101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inr (ends [(26,0x10101010101010101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 770, 1344]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 770, 1344] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_770_1344


namespace E19OutsideThreePart52_196_770_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (81654730333440, [(14,0x4064000118101005400481480100504040140410050080812800104900080d000043100200c100803020200c02)]),
  (77302201058562, [(13,0x20018408006020101804020540040142010050202014041005008100d00000b200002c400043020040c02)]),
  (111302476837379, [(14,0xe200005804010540004148020251000414021004a00008d000803200200c400803040004c080803010010c02)]),
  (90170242116742, [(12,0x1106400401810100601002148001050800094020804a00041240000b400008c100043020200c04)]),
  (54466764425863, [(13,0x20018040406008401500100510020142010050200092800104900020d000043200010c400043020020c04)]),
  (80926752649864, [(9,0x418100025400081480200510008142002050200032800083100008c02)]),
  (90437745508620, [(10,0x26400021880020602008180220054020014200203400008c100803020004c02)]),
  (53543478875022, [(11,0x20019000046200101840004601040180200150400412800803400800c800403100400c04)]),
  (57597745148303, [(17,0x401810000e020003804000e0090015004805101001420400504102540440050081012800014900020c802003100200c103003022000c02)]),
  (17887238967442, [(9,0x801900400610040148001050104014024004900004d00000b200004c10)]),
  (57492997083155, [(14,0x1064000098100806020041804008600a00148084050820014080014a000032400803100002c101003020100c04)]),
  (32813569903510, [(6,0x2060202014802004a02000d008003102000c02)]),
  (38690735397527, [(3,0x39000405021000c02)]),
  (14554329582366, [(6,0x4604001180800250410014080803400020c80)]),
  (62726577652261, [(8,0x164000418104006020201440000ca000212400083400008c04)]),
  (6754780192175, [(8,0x106202001840004540001142020050108014020013021000c04)]),
  (79560388000560, [(11,0x801880010540008141010050200814040404900008d000803100100c100403020040c02)]),
  (38267087524276, [(8,0x26200041808020508008141001050200814020013100004c04)]),
  (63020227319861, [(10,0x8006100401802000d400003410000d0102012802003040800c080203010080c02)]),
  (50337087101881, [(3,0x10018402005200008c08)]),
  (62904793041601, [(7,0x10018800206020021500000d0800214020804900002c04)]),
  (45424078830403, [(8,0x8006100041480100508000940820050082012800203010400c02)]),
  (1663003894724, [(3,0x11840000d021000c10)]),
  (65288527728072, [(8,0x1640000580200452010814404005010400d000203200400c08)]),
  (10489534920010, [(3,0x4018104005400002c04)]),
  (79467180135115, [(3,0x8014100044900004c04)]),
  (103769106918607, [(6,0x8064000034400045080002c808003040800c02)]),
  (102314888732755, [(3,0x219008005020400c80)]),
  (91641804966488, [(3,0x818401005081000c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 770, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 770, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_770_2592


namespace E19OutsideThreePart52_196_770_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 770, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 770, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_770_6208


namespace E19OutsideThreePart52_196_2060_2336

private def tables : List (Nat × List (Nat × Nat)) := [
  (10147440636419, [(26,0xf000401a00000e20002181000251000414021004c00401280100488048120808048080091408004422001104a00440880109002041202010420804048200c800803100200c100202a02000a400042842000a02)]),
  (91115090124806, [(20,0x10062010018101006008021500008520002142000850400094020804a00003240000c840003204001442000510400244088010480104048200c400042a00020a10)]),
  (44093107428104, [(21,0x281c0000161000095002005100081404000ca01001240400488100121040048208012042004440009104000c24004105000141200050420083100004a808002900080a10)]),
  (55320600154761, [(21,0x101c00040620080181020060080094800025100009420002502000330001049000412100104810003140a004440801108000c40a001090200404a000c800022a01008a40)]),
  (11006594321296, [(24,0x261000818026005201001420400504000540840050100213000084a0002121020048080411400404440041108010440840109004041400050480024108800c800403100200c104002900800a02)]),
  (106221465149717, [(25,0x21c0000862000298400206008101480000d080081410000d0200034021004880401210120482040120410048080091400044420081104020440a0010904003200400c400203040002a400022840100a02)]),
  (53346909166232, [(22,0x400620080181000152002014200085010021402000cc000032202004840003208000c80801114020041402010480204108a010122003200040c40000b040010a400022840800a02)]),
  (31130017536281, [(22,0x2007000101810008540004148001050800414080014a0080122000148100052020084440021108008441000310204041408010120483200400c400202a00080a404002840040a02)]),
  (79721046877210, [(20,0x46100041500080504020140404050090012800014880401208002444004110801044100411021004140021048002404a000c800142a00200a400102840040a02)]),
  (3734570604703, [(20,0x4007000005a0000461020018020105400801420100504080140820050100053000084880401210400480804110204042404010504004120008a800082900400a02)]),
  (62230052027169, [(13,0x1001a0001052000414400105080081410020484002120800844401010488004108200a800802840200a02)]),
  (45224558118948, [(19,0x101a00000e100021802008540000344000250400052200404840101204000c500081108080441080105010041208010120803040080a80000a840080a02)]),
  (53930098694693, [(17,0x241810020520004141002050200814040084c00021240008481000510201042404010420103200400c400083040010a800012840040a02)]),
  (36835977044646, [(9,0x5880400600a001410008482080110804044100210908004140080a40)]),
  (49350871914795, [(11,0x584000860080055000205200005220000c81040114000444400210420082a00002a02)]),
  (10588438551215, [(12,0x2620000380210054001014040084880021208008480840114010044402010488002a00200a02)]),
  (53715692827568, [(10,0x2006200081410040490020120408048080411081004410101050000b200400a02)]),
  (41425332610225, [(8,0x1600801142000450120014020804c00401240000a840002a02)]),
  (54220892583347, [(9,0x401880001600a0014800025102001420000c8208011100024108010a10)]),
  (26721826939700, [(6,0x40620008150008048110011080014108080a40)]),
  (2033024257333, [(7,0x200184040060400815002004c020012080084048200a10)]),
  (17839686245174, [(5,0x100142080048100051100084120009042)]),
  (50282708968632, [(4,0x20070000112400404440004a02)]),
  (48559974726076, [(3,0x10012400804048002a02)]),
  (98803652272191, [(4,0x80051002012200804808011110)]),
  (30340811527616, [(4,0x16200011208000c408101050)]),
  (103445528919121, [(3,0x95000204900008a02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(26,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(20,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(12,0x20000020202020000000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(7,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(12,0x20002020202000000000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(7,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(13,0x2000002020202000000000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(13,0x2000000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(12,0x20000000202020200000000)] []), .inr (ends [(11,0x200000202020200000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(7,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(8,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(10,0x20202)] []), .inr (ends [(9,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(10,0x20202)] []), .inr (ends [(9,0x2020202)] []), .inr (ends [(9,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(9,0x20202)] []), .inr (ends [(8,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x2)] []), .inr (ends [(9,0x202)] []), .inr (ends [(8,0x20202)] []), .inr (ends [(9,0x2020202)] []), .inr (ends [(8,0x202020202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 2336]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 2336] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_2336


namespace E19OutsideThreePart52_196_2060_2816

private def tables : List (Nat × List (Nat × Nat)) := [
  (56645135768576, [(15,0x401c002006200801820000e00808148040050080412400084880201210080481002112000444410011080204240041048)]),
  (38338535137286, [(18,0x10062004018204006040401802008520002142000850400094020804a00003240000c840003204200450000510800144108010480024108041012)]),
  (3460577697032, [(22,0x8070000058400406080009500020520080144002050800814024004900011208100481100120200244808011100044420009104008440800309001041400050480014108021012)]),
  (90504703813897, [(19,0x9c00040620000944020050808014102005020009404200500804128001049000412200104840041208400481000314008044200031028004240801012)]),
  (3316568610962, [(17,0x401c002106040401480000d040441404100500820128008049000412200104820201202004448001110800144100210480104108003012)]),
  (12862296203541, [(18,0x870000218800026100081802000d080081410000d02000340210048804012100044820401204100480800914042044820011100044420101090)]),
  (35956955157143, [(15,0x988000460402018020405400101480002508010140800248400052020024500003110000c4110010480084108011012)]),
  (58085207120153, [(18,0x200700020184004060400215000105200041420010502000528008049008012200014810005202008444001110800844101010500804120003012)]),
  (3677804894367, [(16,0x400700001184080060820018020105400801420000d0208014042005008021220002481020120240044800411020404240401050)]),
  (71026145049377, [(17,0x41c000086201001810010520004144001050800814100014a020012400204840021208800450002111004044200091020404122001042)]),
  (45233668719396, [(14,0x46200021802008540000344000250800094100025008101280040490000522020048404011080804410801050)]),
  (64959557929509, [(12,0x260802018100805100041410000ca00021210004482002120400145000051200104240401042)]),
  (36286221230758, [(15,0x58800206081001802100501000928008049000812200104840101140200442010110400842420010500804121001012)]),
  (14674456445737, [(18,0x2070000098800406101001810020540008144002050100054020804a000112200804840201208080481020120200844800211080084410021102)]),
  (98201357694387, [(17,0x401880010608000580280052000094408005022001404000c8201012020104480801110100441010110200241404010480024108101012)]),
  (1982815314740, [(13,0x21840002608000980202054000814100205010021240100484010120804044800030900014108101012)]),
  (64718785092537, [(8,0x860810018021004a004012020044500009120000c440003102)]),
  (64605972543932, [(14,0x8006080a018100806008801410000d0200034044004900011204100480900114008044804011020404240401042)]),
  (46027094138943, [(13,0x58200806042001480800510100140880050120014020804a0000522008048100211400084480011110)]),
  (53714085944650, [(8,0x200610000350040050410014080804a000031041004240005042)]),
  (76126238228813, [(4,0x40060088014400024810003090)]),
  (44719804089679, [(13,0x2188008061000118200015400005480001504200128000248804011101004420081102000c122001042)]),
  (94099680083025, [(6,0x206008801408000ca000111200044409001050)]),
  (102653161745236, [(6,0x80608000540420049000412100404440401102)]),
  (88082132079578, [(3,0x2018402005010081110)]),
  (44019661970146, [(3,0x118404005200101210)]),
  (62240932389219, [(3,0x801c008004880101042)]),
  (11317844392165, [(6,0x100608040180202054000814080044a00011210)]),
  (23413078985320, [(6,0xe04020140800450110012200404410801042)]),
  (53721497735276, [(3,0x218800104810101050)]),
  (37960577721478, [(3,0x32204004240009042)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 2816]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 2816] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_2816


namespace E19OutsideThreePart52_196_2060_4162

private def tables : List (Nat × List (Nat × Nat)) := [
  (72819569341571, [(14,0xf000401a00002640000388001054000414801004c00009280200488008120880044820011088004410021090)]),
  (17997607642246, [(10,0x10640080182010060400215000085200021420000ca000032100014420005104)]),
  (12207270216968, [(14,0x887000101820002540008148002050800032804004881001210008482080120400244800411100024410003090)]),
  (90182849702153, [(12,0x406200005420008504020140800848800412100104821001204000c4800031100014412001090)]),
  (53444934803733, [(11,0x21c0000264000218800105400101480000d08000340800248404012081004810011108)]),
  (55838027946008, [(7,0x1001820200604000548008050800032040044480401108)]),
  (106210517138209, [(8,0x26401001810004540004148001050800814100084820201104)]),
  (99388312525858, [(3,0x20018200104420021090)]),
  (82551738210853, [(7,0x590000260800414102004c000112080084810041090)]),
  (40567629715755, [(3,0x2018200205020003204)]),
  (80103970837296, [(4,0x2050403012040104420101090)]),
  (19984553384889, [(9,0x10181000152000114081004a0001122080048204012040044480003104)]),
  (74948253792700, [(3,0x8018104004880005108)]),
  (22931677750212, [(3,0x2001810000d400021220)]),
  (739338990927, [(3,0x818100015400009204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x2000002020000)] []), .inr (ends [(7,0x2000002020000)] []), .inr (ends [(6,0x20002020000)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(6,0x202)] []), .inr (ends [(6,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x2)] []), .inr (ends [(5,0x202)] []), .inr (ends [(5,0x20202)] []), .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inl 1],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 4162]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 4162] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_4162


namespace E19OutsideThreePart52_196_2060_4610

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_4610


namespace E19OutsideThreePart52_196_2060_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_4624


namespace E19OutsideThreePart52_196_2060_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_6160


namespace E19OutsideThreePart52_196_2060_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2060, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2060, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2060_6400


namespace E19OutsideThreePart52_196_2066_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2066, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2066, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2066_4736


namespace E19OutsideThreePart52_196_2066_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2066, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2066, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2066_6656


namespace E19OutsideThreePart52_196_2192_2308

private def tables : List (Nat × List (Nat × Nat)) := [
  (21726638912003, [(20,0xf000081808010540004148000251000414021004c004012801004880081208080480a00114080044820011082004408280c208202902000a208002822000a02)]),
  (45872887894661, [(13,0x98200026020081480080508020141008050080032040014501001110000b100002c200402881000a08)]),
  (50976518119430, [(15,0x4018081026008021500008520006142000850400094020804a00003240000c84000320400144420011080023100020a20)]),
  (3975975799560, [(18,0x2070000118080025400801440020501000328040049010012082004811001202001450000912000244400211020043082000a401002880400a08)]),
  (92600915236105, [(18,0x407000101820040602002180200252000094400025080209408000cc0004128001048400412040104808003140000c408408a4000a2880008a08)]),
  (80505191646731, [(20,0x470001018200085200011440004508080141000450100053000014a000032400014880005208001481000912080044402011080803082000a400082880002a08)]),
  (767675718542, [(13,0x1018400025010003280000c880003210020482200112000844420011020803080400a401202880400a08)]),
  (46609054543887, [(19,0x20184080060200058024005400201440400508100141000950110014020404a00005240100484002120402044804051102003100800c080042880200a02)]),
  (11017329947280, [(21,0x9840200602001180260052010014204005040005408400501002130000849000212200404840021208008481080120201045000411100044408110c404002900002a08)]),
  (9080115344273, [(12,0x40061004018202006009001280010482100114040044830011080084408400c400102900008a08)]),
  (82126642585621, [(21,0x21c00002610002180802060080035000405200003410000d0104012801004880401210120482040120202044820011100044420800c08000a900100a200202820100a02)]),
  (9197048103830, [(19,0x101c000046101081820080520000340804050100814022004a00011240001488008120402045004011108803102000c208003020100a400042880400a02)]),
  (54983327228568, [(12,0x40060802014200085020003300200484000320200445008011100103100002c202002820010a02)]),
  (81724681951513, [(11,0x215000105080041408001481000520202044800111080043100080a400402820040a02)]),
  (11008062923034, [(12,0xe0804018020105400201410080501000528000148204011020023100080a400202820040a02)]),
  (79414127014173, [(14,0x400610080180204050420014080044c01001240002481100914000444800111084003080010a200042820020a02)]),
  (1228681526433, [(15,0x4144001050800814100085008081210008482000520404044200091020203102000c080a02900200a200082820200a02)]),
  (18436768930338, [(9,0x818408006080003500000d08000340410048080411080804408040a02)]),
  (47971164539684, [(3,0x21802000d100005220)]),
  (39670782102053, [(7,0x9820020540020144000849000212100804810010a02)]),
  (107754477101734, [(3,0x818200104840021108)]),
  (65223746165032, [(11,0x801820100600808144080050420014040014c001012080084808200c404002880002a02)]),
  (38591627942447, [(7,0x801820004500802124008044204011020022820200a02)]),
  (82657018642737, [(3,0x11408000c480040a20)]),
  (19413929345586, [(5,0x2018400084c00002c080012880004a02)]),
  (6846791621302, [(6,0x8610001140840050080091021002820200a02)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2192, 2308]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2192, 2308] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2192_2308


namespace E19OutsideThreePart52_196_2192_2624

private def tables : List (Nat × List (Nat × Nat)) := [
  (11223580255234, [(15,0x1182000260220018041005400401480100510040142010050206014041005008021300000c8402011400204480800d00)]),
  (55815794338307, [(14,0xf00200190001251000414201004a004012200014810201202800450200112080044220011042004408008d00)]),
  (111712407139592, [(15,0x81c00004602020180402052008014400205080081408000ca00101220400482040120440048080091400024480009110)]),
  (79852972135310, [(11,0x200190000460100094040084840081208800450080112000844401011048004408200d00)]),
  (42039207766031, [(18,0x20640000380400160090015000805101001420400504002140440050080813000014a00401210001482008112000144400811040204408800d00)]),
  (6310012236432, [(17,0x4190020060200118022005201001440400508100540840050104012800084880021210008482080120201045000411100104410004d00)]),
  (44257912337297, [(12,0x400640040182020060084014200405040101404008500900128008048200212028004482001108)]),
  (6877855008914, [(16,0x464000418202006010401480020508000341001050100412800904880201210001481020120201044800111080054410004d00)]),
  (2871607926805, [(11,0x21c000086020081804000d040101280800484008120801048090011400204480011108)]),
  (10878308194328, [(7,0x10018204006020021402000c8100111400044480002d00)]),
  (53103070241049, [(5,0x2190001050200052040084440400d00)]),
  (35433661903133, [(15,0x81820200602080180204050420014080044c004012801004880041210002481000914000444800091100044420008d00)]),
  (57303724538657, [(14,0x107000003820008601004148001051000814100085008005280008482000520400244401011080804410009102)]),
  (844583245858, [(14,0x8046082001808800601104180208054000034100105010041280004488080120410048080211100804408010d00)]),
  (4452058667557, [(5,0x1180802051000814200084840005102)]),
  (41352686567977, [(4,0x150080112204004420021104)]),
  (56746453981743, [(14,0x2006080801804000e00840150000450800114100045009001210080482002120410045004011100804420401102)]),
  (83952262069040, [(8,0x86008011480020510008141008048100411400104420100d00)]),
  (44240656408881, [(17,0x20190000160800098040016008011480200510001140880050082013002004a0000322010048204012020084500201120080440a000d00)]),
  (49307436821042, [(6,0x80700020140240048810012100084440011104)]),
  (45960515361721, [(7,0x9c0040060200814801004840401202000c410003102)]),
  (88940277340223, [(9,0x39004005022001402001488040121002048100211080084408200d00)]),
  (33230456365122, [(3,0x10018080205040003104)]),
  (94609717041235, [(3,0x218208005020801104)]),
  (58081566640852, [(5,0x20180802050081012804004880101110)]),
  (30864487782617, [(3,0x98080805008401104)]),
  (72785965618784, [(3,0x20014400024840041108)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2192, 2624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2192, 2624] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2192_2624


namespace E19OutsideThreePart52_196_2192_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (92095383089667, [(5,0x8180801052000094400804880201210)]),
  (41344317273352, [(9,0x118080806010081480200510000942000250400092404004821801204)]),
  (5292803268873, [(9,0x1018400406080101804002510002141008050200212200104840041204)]),
  (55405147564047, [(7,0x201840800602000380400252010014201024840021204)]),
  (46751424296336, [(9,0x98400046080801480800508100141000849000212200084840021208)]),
  (73962106132642, [(3,0x1001804000d200041220)]),
  (37560191336498, [(3,0x818200025201001204)]),
  (29757149324242, [(3,0x218200405100003208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2192, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2192, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2192_4354


namespace E19OutsideThreePart52_196_2192_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (12930579444227, [(5,0x8180800251020014101004880201202)]),
  (89612843225733, [(4,0x260200058020205200003220)]),
  (62192066614158, [(5,0x200184080060820018020025040081208)]),
  (59528319838223, [(9,0x2018400086080005802080510002142040050400212201084840021202)]),
  (15673971624082, [(9,0x118400106080401480020508000341040049000412200844840201202)]),
  (17993141126038, [(8,0x46100081820400602100180208052000034080044900401202)]),
  (28607931490968, [(5,0x100180800152002014200024840003202)]),
  (75458955234084, [(3,0x11808000d100101210)]),
  (13626094656037, [(6,0x800600808148008051000814200084840011208)]),
  (21243272665384, [(5,0x80182080052000814400404820021202)]),
  (82582830471727, [(3,0x1018400045080201208)]),
  (28210022367794, [(3,0x2018400025201001208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2192, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2192, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2192_4356


namespace E19OutsideThreePart52_196_2336_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (18393777844739, [(4,0xe2020014100204820201202)]),
  (3437395224841, [(9,0x1018802006040101808040601002580200150802014080104841001204)]),
  (110065919579022, [(5,0x8180840060100054100204820003204)]),
  (44541697723280, [(13,0x9880200602008180402260098014804005081001410001502100140400848801012100024810801202)]),
  (24312143913237, [(9,0x218800086020081804040520000342002050404812084004810401202)]),
  (82864290464662, [(4,0x40060402014800014880081204)]),
  (29707409169048, [(7,0x100180810060080054800805080021404000c820003202)]),
  (40407148486937, [(5,0x10181001052000414200105020005202)]),
  (20734119555357, [(3,0x10018100405200011208)]),
  (11152202927141, [(5,0x4181002050800814040044820021202)]),
  (63774010811558, [(3,0x10018020805040021208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2336, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2336, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2336_4416


namespace E19OutsideThreePart52_196_2336_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2336, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2336, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2336_6146


namespace E19OutsideThreePart52_196_2568_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2568, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2568, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2568_4640


namespace E19OutsideThreePart52_196_2568_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2568, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2568, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2568_6148


namespace E19OutsideThreePart52_196_2592_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2592, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2592, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2592_5152


namespace E19OutsideThreePart52_196_2592_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 196, 2592, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 196, 2592, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_196_2592_6148

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 196, 584, 2128], [52, 196, 584, 2336], [52, 196, 584, 3088], [52, 196, 584, 3328], [52, 196, 584, 6148], [52, 196, 584, 7168], [52, 196, 592, 772], [52, 196, 592, 776], [52, 196, 592, 1296], [52, 196, 592, 2192], [52, 196, 592, 2308], [52, 196, 592, 2320], [52, 196, 592, 2816], [52, 196, 592, 3074], [52, 196, 592, 3136], [52, 196, 592, 6400], [52, 196, 770, 1344], [52, 196, 770, 2592], [52, 196, 770, 6208], [52, 196, 2060, 2336], [52, 196, 2060, 2816], [52, 196, 2060, 4162], [52, 196, 2060, 4610], [52, 196, 2060, 4624], [52, 196, 2060, 6160], [52, 196, 2060, 6400], [52, 196, 2066, 4736], [52, 196, 2066, 6656], [52, 196, 2192, 2308], [52, 196, 2192, 2624], [52, 196, 2192, 4354], [52, 196, 2192, 4356], [52, 196, 2336, 4416], [52, 196, 2336, 6146], [52, 196, 2568, 4640], [52, 196, 2568, 6148], [52, 196, 2592, 5152], [52, 196, 2592, 6148]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_196_584_2128.close
  · exact E19OutsideThreePart52_196_584_2336.close
  · exact E19OutsideThreePart52_196_584_3088.close
  · exact E19OutsideThreePart52_196_584_3328.close
  · exact E19OutsideThreePart52_196_584_6148.close
  · exact E19OutsideThreePart52_196_584_7168.close
  · exact E19OutsideThreePart52_196_592_772.close
  · exact E19OutsideThreePart52_196_592_776.close
  · exact E19OutsideThreePart52_196_592_1296.close
  · exact E19OutsideThreePart52_196_592_2192.close
  · exact E19OutsideThreePart52_196_592_2308.close
  · exact E19OutsideThreePart52_196_592_2320.close
  · exact E19OutsideThreePart52_196_592_2816.close
  · exact E19OutsideThreePart52_196_592_3074.close
  · exact E19OutsideThreePart52_196_592_3136.close
  · exact E19OutsideThreePart52_196_592_6400.close
  · exact E19OutsideThreePart52_196_770_1344.close
  · exact E19OutsideThreePart52_196_770_2592.close
  · exact E19OutsideThreePart52_196_770_6208.close
  · exact E19OutsideThreePart52_196_2060_2336.close
  · exact E19OutsideThreePart52_196_2060_2816.close
  · exact E19OutsideThreePart52_196_2060_4162.close
  · exact E19OutsideThreePart52_196_2060_4610.close
  · exact E19OutsideThreePart52_196_2060_4624.close
  · exact E19OutsideThreePart52_196_2060_6160.close
  · exact E19OutsideThreePart52_196_2060_6400.close
  · exact E19OutsideThreePart52_196_2066_4736.close
  · exact E19OutsideThreePart52_196_2066_6656.close
  · exact E19OutsideThreePart52_196_2192_2308.close
  · exact E19OutsideThreePart52_196_2192_2624.close
  · exact E19OutsideThreePart52_196_2192_4354.close
  · exact E19OutsideThreePart52_196_2192_4356.close
  · exact E19OutsideThreePart52_196_2336_4416.close
  · exact E19OutsideThreePart52_196_2336_6146.close
  · exact E19OutsideThreePart52_196_2568_4640.close
  · exact E19OutsideThreePart52_196_2568_6148.close
  · exact E19OutsideThreePart52_196_2592_5152.close
  · exact E19OutsideThreePart52_196_2592_6148.close

/-! Erdős 19 degree-five star branch. -/
