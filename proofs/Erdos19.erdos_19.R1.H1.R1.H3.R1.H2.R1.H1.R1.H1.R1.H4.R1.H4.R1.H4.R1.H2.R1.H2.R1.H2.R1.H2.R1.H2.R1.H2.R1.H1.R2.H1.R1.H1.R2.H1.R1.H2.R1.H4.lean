import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2240_2336_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (54851983776768, [(15,0x401c00200602008148010050804014104005008201300010490020121040048101011100404420101104000c408200c10)]),
  (54059152726531, [(15,0x3c00001601004150000251000414021004c00401280100488200114080044220011042004408200c100013020200c04)]),
  (38863502840453, [(15,0x9808200601008148008050802014100805008041300000c81000514040044400111080014408400c100013020040c04)]),
  (40692151757958, [(18,0x11060420418081006010021500008520004142000250082012802104900003220400484000320400145000411108104420008c100043020080c04)]),
  (55547015645575, [(14,0x8700200180410051004014080084c00041240400488100121000144408011082004408010c100083020010c04)]),
  (44383028124424, [(13,0x81c0008060100095002005100081404000ca0100120810048108091100024408028c108003020020c04)]),
  (98751309457673, [(13,0x9c0004060202014080104a000412400104880041210000c50080111020044100031020083042200c04)]),
  (53163847254284, [(9,0x801c00200508020124008048210011100024410004c100013020200c04)]),
  (38199525353615, [(19,0x401810000e0200038040805101001420400504002540440050080813000814900401210040481020114000144400811040024408080c103003020004c04)]),
  (61897479326097, [(13,0x418080046010101480100508100141004050200114040014a0004120808048130011084004408080c10)]),
  (17884279359634, [(17,0x84181000860208018041005200081420100504004140480050080413000104a01001240010488004120800444200051040013040080c04)]),
  (5066904082709, [(11,0x21c0080060400818040205040003408004482020120400245020011104003020008c04)]),
  (30119726023320, [(10,0x400602000548008050800214040085008003280000c8800032081004500002c10)]),
  (44135674831129, [(10,0x40604004148001050800414080014a0008122000844410011040084408400c08)]),
  (49175239475482, [(12,0x26040041500080520020141010050101014024004a0000522000148200091100404408010c08)]),
  (38757799122079, [(3,0x4018102005021001300)]),
  (20910670092834, [(3,0x414040044880009108)]),
  (9213260090275, [(3,0x118101005020003240)]),
  (30668937561125, [(6,0x10604100180808051000032800024880021208)]),
  (107926275662886, [(7,0x2001410100501000928001048800212100404500801108)]),
  (54735655900224, [(6,0x8604000944000448204012042004420201104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inl 25, .inl 25, .inr (ends [(12,0x1a001a1a1a1a1a0000000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x1a0000)] []), .inr (ends [(7,0x1a)] []), .inr (ends [(8,0x1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_2562


namespace E19OutsideThreePart52_2240_2336_2564

private def tables : List (Nat × List (Nat × Nat)) := [
  (54441817545728, [(13,0x401c0020060200814801005080401410400500820130001049010012200804840101108000c408200c10)]),
  (106842153298435, [(15,0x3c000086040081808010540000944001050800414101004c004012801004880081208080480a0011408004420801102)]),
  (91090303592709, [(12,0x1006008081480080508020141008050102014020104a0004120800145010011100044420400c10)]),
  (102263477513350, [(16,0x87000441810810602004142080050200214020804a00041240000c882001208000c8080051400104442041108002440a000c10)]),
  (54770844346633, [(15,0x9c00040602002180208050200033000104a000412400104880041210000c5008011102004420801104000c408020c10)]),
  (101314666828432, [(15,0x58080206009801480400510100142040050400054080084c00009240008488010121020048080411400104440041104)]),
  (97049116553362, [(15,0x8418108006008401480020508040141011050104014020104c00041280010488002120808048080111080014410004c10)]),
  (66733557920021, [(12,0xf0020018100086020101480000d0200034024004c0040121002048204012020024501001104)]),
  (2456079700631, [(16,0x4604000980808060081015000025080101408800501002124000148800092100014808009140000c4410011080804408080c10)]),
  (47707617124376, [(10,0x40060200054800805080021404000cc0080121004048204011400044408002c10)]),
  (22786960408858, [(7,0x2180801054004014044004a000052080104408004c10)]),
  (47970761128737, [(3,0x818100105200009102)]),
  (12114577070626, [(3,0x418020805400401280)]),
  (26814048113827, [(3,0x418102005200003240)]),
  (99751290784548, [(8,0x46040011808008540000344000148801012100804410400c10)]),
  (28675674342437, [(3,0x418100084900201104)]),
  (55149717529766, [(9,0x10018020085100009280200482004120204044408011081004410400c10)]),
  (84871444267561, [(7,0x5802020540000540204049002012081004440021104)]),
  (79455718478510, [(3,0x34400204840101108)]),
  (11241276186031, [(3,0x114404004840401102)]),
  (46201310021937, [(3,0x8014400804408400c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 25,
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inl 25, .inl 25, .inr (ends [(12,0x1a001a1a1a1a1a0000000000)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x1a001a)] []), .inr (ends [(8,0x1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a1a)] []), .inr (ends [(8,0x1a1a1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 2564]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 2564] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_2564


namespace E19OutsideThreePart52_2240_2336_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (88693836104195, [(4,0x2060200094400804880201210)]),
  (49488261710086, [(6,0x10060404018040025100003220000c840003208)]),
  (35571878075144, [(8,0x106040201804200510000942000250410012104004821801204)]),
  (1994285162761, [(3,0x1018080085040041204)]),
  (44713499037072, [(8,0x46040801808020601080148080050800212400084880101210)]),
  (27370946965528, [(6,0x20602000548008050800032402004840003204)]),
  (5102517313817, [(4,0x4060400414800105020005204)]),
  (49175239473434, [(6,0x26040021808000e0102014800014880005208)]),
  (5577476739907, [(3,0x20018082005100021204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4354


namespace E19OutsideThreePart52_2240_2336_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (10085197163011, [(6,0x20602000944001050800414101004880201202)]),
  (12481662030469, [(5,0x98081006008081480000c900003220)]),
  (49488244933766, [(6,0x10060420018080085200003220000c840003208)]),
  (2015761049865, [(3,0x218024005200041210)]),
  (22036354294670, [(3,0x1018100015080081208)]),
  (44930394884752, [(7,0x801808020600880148040050810014100404840201208)]),
  (96911687901465, [(4,0x4060400214200105020005202)]),
  (81537996596390, [(7,0x20018100406021001802000d2000214400104880041202)]),
  (21535332014120, [(3,0x8018020205100101208)]),
  (38264605082153, [(3,0x10018100205200101240)]),
  (27763345760946, [(5,0x4181002060080214400804841001208)]),
  (48435054873232, [(3,0x8018084005100021210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4356


namespace E19OutsideThreePart52_2240_2336_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (18331534371331, [(4,0x2060200414200105040201202)]),
  (12475204375173, [(8,0x8604000980810060080a14800805080201410000c810021202)]),
  (14303886322822, [(5,0x40181010060100414202005040003202)]),
  (44621157239440, [(6,0x20601008180260052000054080084880801202)]),
  (73687219837474, [(3,0x98080105010401202)]),
  (63945809503398, [(4,0x80060400034801005010041202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x1a00)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 1, .inl 25, .inr (ends [(2,0x1a00)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inl 1, .inl 1, .inl 1, .inl 1, .inl 1, .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inl 1]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4416


namespace E19OutsideThreePart52_2240_2336_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 25],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4610


namespace E19OutsideThreePart52_2240_2336_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 25,
  .inr [.inr (ends [] []), .inl 25],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4612


namespace E19OutsideThreePart52_2240_2336_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4640


namespace E19OutsideThreePart52_2240_2336_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4672


namespace E19OutsideThreePart52_2240_2336_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4736


namespace E19OutsideThreePart52_2240_2336_4864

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
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_4864


namespace E19OutsideThreePart52_2240_2336_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_6146


namespace E19OutsideThreePart52_2240_2336_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_6148


namespace E19OutsideThreePart52_2240_2336_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2336, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2336, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2336_6656


namespace E19OutsideThreePart52_2240_2564_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (107942201797123, [(13,0x81808080600804150000251000414201004a00401220020482040120280045020011208004410801102)]),
  (80816339298565, [(6,0x20520020140408050080412200104820005140)]),
  (110028778678278, [(11,0x5900100608040180208052008014400105080021402000c9000032108004820005140)]),
  (45467497509520, [(11,0x80180800460088014804005080005408080501002124000848208012020104500041104)]),
  (55835129400209, [(7,0x1001900200600801140440050082012400804822001120)]),
  (57010750206229, [(12,0x860200218020405200003408000d008401220100484001120810048080091400204481001104)]),
  (3181443751960, [(10,0x400608010180800152004014400805080021408000c9008012100044480011102)]),
  (45288294072602, [(7,0x3820008602020148010050110012800014820041102)]),
  (1527416151203, [(10,0x10608010180801054008014804005100401404000c900011210000c808005120)]),
  (85457102818084, [(12,0x2064000058200086008021500000d100009408080501000940200848801012100104808201104)]),
  (82637509284390, [(5,0x21900000d2000034200104880041202)]),
  (40994056798761, [(5,0x1142000150081012400804840021104)]),
  (20951979301163, [(9,0x8018200015401001480020502010128000148820012081004410021102)]),
  (110791799870126, [(5,0x801820000d0100092800204840005140)]),
  (81935437924657, [(3,0x58201004808021140)]),
  (76113950843956, [(5,0x982000150084012800084901001104)]),
  (40550145242442, [(3,0x5802000d400201210)]),
  (50928217205070, [(5,0x814044004900003220000c840021102)]),
  (99253837580888, [(4,0x2060800818020085402001240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 25,
  .inl 25,
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x1a001a)] []), .inr (ends [(6,0x1a1a1a)] []), .inr (ends [(6,0x1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x1a001a)] []), .inr (ends [(6,0x1a1a1a)] []), .inr (ends [(7,0x1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25, .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inr (ends [(4,0x1a00)] []), .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [],
  .inl 25,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_3088


namespace E19OutsideThreePart52_2240_2564_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (59563153304067, [(15,0x218100806008041500002510004141008050084013001004a00401220020482020120280045020011208004420801102)]),
  (49480660429061, [(10,0x4006040401802020520000340408050080413000104a000412080014501001110)]),
  (109960059191942, [(13,0x59004006040401802080520004141001050100214020104900003220000c8400032080014502001108)]),
  (40364858877069, [(10,0x8060212018021005400009280040488000921080048084011400804480401110)]),
  (6206966600336, [(16,0x1064001018102006020081802600520100144004050400054080084c00009240008488010121020048080411400104440041104)]),
  (111617654010002, [(14,0x46400041810100520040141000150104014020804a00201240010488002120808048080031100044420005104)]),
  (6092714687251, [(11,0x981008060200618020085042001408008501002122000148200112024004480011102)]),
  (68383823606037, [(16,0x40064000218080086008081410000d020201404000d0081012801004880401210004482040120200245000811208004441001104)]),
  (18029639242391, [(10,0x8060081015000405200101410040502010140400849000092100014808003120)]),
  (11633937244184, [(10,0x40602002148010051000214040085008003300000c9008012100044480011102)]),
  (62851083813146, [(8,0x86020201480100501100128000148800052080104480041102)]),
  (79787923387805, [(12,0x4640004181020060200054800405100101410800502040128040049000111200044410009102)]),
  (89486198856867, [(9,0x10180801054010014400104a0000324000448400032020014440005108)]),
  (21064858128934, [(6,0x200602000348000851008012080104808101110)]),
  (76178428887593, [(4,0x864010014400804820021104)]),
  (41510937370166, [(3,0x114080204840009102)]),
  (45343094899773, [(3,0x2018108005400081240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_3104


namespace E19OutsideThreePart52_2240_2564_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (73683296195584, [(12,0x8608080180802052000414401005080401410400500804124040048802012100044440009108)]),
  (24378781215235, [(16,0x860400818080806008801440010508004141008050084013001004a00401220020482020120280045020011208004422801102)]),
  (49480660429061, [(12,0x40060404018020205200201420000d0102014020104a0004122001048200051408004481001110)]),
  (4795704451078, [(12,0x100602044180200852000214200085042001408000c90000321080048200051400104410041102)]),
  (92405068583822, [(15,0x101810100600800542000150400814080025010003300000c880081208100480a00114080044800211108404412001102)]),
  (15003059622544, [(15,0x1018102006020081802600520100144040050810014080084c00009240008488010121020048080411400104440041104)]),
  (48042858492181, [(14,0x860200218020405200003408000d0084012201004840011208100480800914002044820011104004421001104)]),
  (106125835961238, [(15,0x108182040060410018084006008201480000d02010140402050088013002004a0001124002048204811401004480009104)]),
  (26957984045602, [(14,0x80060800218100026020101480000d0800414041104a00011220100480820114000844400091080804410201102)]),
  (90027364736163, [(11,0x101820010604100144010050100053000104a0000324000248200032020014440005108)]),
  (50272730729252, [(10,0x1608000344000850400094080204c0010121001048080051200084440201104)]),
  (90334090678822, [(6,0x206082001410000d0080092802004820101140)]),
  (23885659904559, [(10,0x20060800038020045101001410040501002124008048204011200804420401102)]),
  (108323716991281, [(4,0x160800114082004a00201102)]),
  (90407635555380, [(9,0x982000160080814100c0501040128010048401011204004421001104)]),
  (1523145270583, [(3,0x414080804a00005110)]),
  (36477227803577, [(3,0x1018100044900003102)]),
  (82884430089546, [(6,0x851010014040804a00201210000c410005102)]),
  (50928217141582, [(5,0x218200046020201404000c840101102)]),
  (75940978413149, [(4,0x1060800034040084842001140)]),
  (29737451883385, [(3,0x81440000c821001104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_3328


namespace E19OutsideThreePart52_2240_2564_4354

private def tables : List (Nat × List (Nat × Nat)) := [
  (94747525392899, [(9,0x21810020602000944001050800414100804a002012401004880081208)]),
  (50176694293904, [(9,0x118102006020801480004510200142000150200092400084880101210)]),
  (29570007969816, [(9,0x1001820400602000548002050400214040204a000032402004840101208)]),
  (20482970433953, [(3,0x818100105200021208)]),
  (70938449156258, [(5,0x2181080060200414041004a00011220)]),
  (73139344902449, [(6,0x1608000581020051000114082004a00401208)]),
  (36067688624178, [(7,0x8182001060400094100805011001280000c901001208)]),
  (23919221087798, [(3,0x118084005200005220)]),
  (33054875427666, [(6,0x8608000344040050202012800804900201210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4354]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4354] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4354


namespace E19OutsideThreePart52_2240_2564_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (15582755301891, [(8,0x86040081808002510004142001050404012200204820201202)]),
  (14689275226373, [(7,0x4018020205200801420000ca00003240000c880041208)]),
  (50187431711376, [(13,0x201820200602008180260052010014404005081201410001502000924000848801012100804820801202)]),
  (15410386579602, [(13,0x818202106040011808100520008142010050404114020804a0020124001048800112100084820201202)]),
  (70938449156642, [(7,0x11820008604004180220050204412800044880401202)]),
  (76661546601252, [(3,0x118080025008101210)]),
  (66819924693678, [(5,0x81182020060200034400024a00011208)]),
  (99203695039540, [(3,0x98020205040401280)]),
  (12997645521340, [(3,0x2001810000d020081240)]),
  (5919689717066, [(4,0x10060400058024005100081280)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4356


namespace E19OutsideThreePart52_2240_2564_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (112339711437315, [(8,0x86040081802002510004142001050404812801004880081202)]),
  (111609326503046, [(5,0x40181000150082012800104900003220)]),
  (50176699535504, [(9,0x818022005200005440800508100141000150100092400084880105210)]),
  (108611687369617, [(6,0x2604080180201050800114040804a00201240)]),
  (98005410709664, [(6,0x200608008141000450100814020014900005210)]),
  (70938407213602, [(8,0x460800218100025200041404000d0084012800044880409202)]),
  (102566707954217, [(6,0x10608008148000850400212400804840201202)]),
  (66811334759086, [(5,0x801820000d1000092800204842001202)]),
  (102502229910580, [(3,0x98200205040401280)]),
  (77073516175426, [(3,0x58100105200003240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4360


namespace E19OutsideThreePart52_2240_2564_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (102635175684357, [(8,0x1016008081480080508000540808050100452800104880041208)]),
  (50174546907792, [(9,0x8018080206009801480400510100142000150200092400084820101202)]),
  (20650765620113, [(3,0x8018020045010201240)]),
  (109614444294421, [(6,0x86020101480000d0090012804004900401220)]),
  (35754077067810, [(12,0x46082001808010600820148008051000034200805020241404000d0084412800044880401202)]),
  (10314922876067, [(7,0x10182004060208014801005010011402000c900011208)]),
  (66800589144750, [(3,0x801820000d020005240)]),
  (73139344738609, [(4,0x160808014400105008401208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4368


namespace E19OutsideThreePart52_2240_2564_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (65434651171840, [(8,0x86040821808008600802148010050410014020104900201210)]),
  (112339711437315, [(9,0x218100206021001802400520000944001050404012800204820201202)]),
  (14697825845509, [(4,0x10060080814808004900041208)]),
  (56833649914133, [(5,0x2180200152000034084004900401210)]),
  (29565677363224, [(4,0x4006020021404000c900801210)]),
  (2891338038049, [(3,0x818100025008021208)]),
  (70938449156642, [(6,0xc604200180801050100034020044a00401202)]),
  (15088895445796, [(5,0x1180800860080034400205010101210)]),
  (10518698525733, [(3,0x2018100205010021240)]),
  (56249255383590, [(5,0x200181040060084014040024a00801208)]),
  (32197963776553, [(3,0x10018100205200021240)]),
  (65596243515434, [(6,0xe04008180210050200112800204901001202)]),
  (36044041134770, [(3,0x818020805011001240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(1,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4384


namespace E19OutsideThreePart52_2240_2564_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (112339710913027, [(10,0x86040081808010508004141000250200094041024a004012200204820201202)]),
  (14674228685061, [(10,0x860804018020285200201420080504020140408050080412800104880041208)]),
  (14852303105158, [(9,0x801820100604200180880050200214020804a000032208004820003202)]),
  (45239629908624, [(8,0x2006020081802600520100142000150210014040084880101210)]),
  (21653572792597, [(5,0x2180804052000034021004840401202)]),
  (82071686111256, [(7,0x1011820001520001140800850100214022004840011202)]),
  (65045321142822, [(5,0x2001810000d2000412202004820041202)]),
  (37954972813617, [(3,0x2018020045020801280)]),
  (45098417161696, [(3,0x58200025040021202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4416


namespace E19OutsideThreePart52_2240_2564_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4610


namespace E19OutsideThreePart52_2240_2564_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4616


namespace E19OutsideThreePart52_2240_2564_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4624


namespace E19OutsideThreePart52_2240_2564_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4640


namespace E19OutsideThreePart52_2240_2564_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4672


namespace E19OutsideThreePart52_2240_2564_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4736


namespace E19OutsideThreePart52_2240_2564_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_4864


namespace E19OutsideThreePart52_2240_2564_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5122


namespace E19OutsideThreePart52_2240_2564_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5124


namespace E19OutsideThreePart52_2240_2564_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5128


namespace E19OutsideThreePart52_2240_2564_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5136


namespace E19OutsideThreePart52_2240_2564_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5152


namespace E19OutsideThreePart52_2240_2564_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5184


namespace E19OutsideThreePart52_2240_2564_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5248


namespace E19OutsideThreePart52_2240_2564_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_5376


namespace E19OutsideThreePart52_2240_2564_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_6146


namespace E19OutsideThreePart52_2240_2564_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_6152


namespace E19OutsideThreePart52_2240_2564_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_6160


namespace E19OutsideThreePart52_2240_2564_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_6176


namespace E19OutsideThreePart52_2240_2564_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_6400


namespace E19OutsideThreePart52_2240_2564_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 2564, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 2564, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_2564_7168


namespace E19OutsideThreePart52_2240_4416_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 25, .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_4610


namespace E19OutsideThreePart52_2240_4416_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 25,
  .inr [.inr (ends [] []), .inl 25, .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_4612


namespace E19OutsideThreePart52_2240_4416_4640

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_4640


namespace E19OutsideThreePart52_2240_4416_4736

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
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_4736


namespace E19OutsideThreePart52_2240_4416_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_6146


namespace E19OutsideThreePart52_2240_4416_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_6148


namespace E19OutsideThreePart52_2240_4416_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_6176


namespace E19OutsideThreePart52_2240_4416_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4416, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4416, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4416_6656


namespace E19OutsideThreePart52_2240_4736_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_5376


namespace E19OutsideThreePart52_2240_4736_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_6146


namespace E19OutsideThreePart52_2240_4736_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_6148


namespace E19OutsideThreePart52_2240_4736_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_6176


namespace E19OutsideThreePart52_2240_4736_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_6400


namespace E19OutsideThreePart52_2240_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2240, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2240, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2240_4736_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2240, 2336, 2562], [52, 2240, 2336, 2564], [52, 2240, 2336, 4354], [52, 2240, 2336, 4356], [52, 2240, 2336, 4416], [52, 2240, 2336, 4610], [52, 2240, 2336, 4612], [52, 2240, 2336, 4640], [52, 2240, 2336, 4672], [52, 2240, 2336, 4736], [52, 2240, 2336, 4864], [52, 2240, 2336, 6146], [52, 2240, 2336, 6148], [52, 2240, 2336, 6656], [52, 2240, 2564, 3088], [52, 2240, 2564, 3104], [52, 2240, 2564, 3328], [52, 2240, 2564, 4354], [52, 2240, 2564, 4356], [52, 2240, 2564, 4360], [52, 2240, 2564, 4368], [52, 2240, 2564, 4384], [52, 2240, 2564, 4416], [52, 2240, 2564, 4610], [52, 2240, 2564, 4616], [52, 2240, 2564, 4624], [52, 2240, 2564, 4640], [52, 2240, 2564, 4672], [52, 2240, 2564, 4736], [52, 2240, 2564, 4864], [52, 2240, 2564, 5122], [52, 2240, 2564, 5124], [52, 2240, 2564, 5128], [52, 2240, 2564, 5136], [52, 2240, 2564, 5152], [52, 2240, 2564, 5184], [52, 2240, 2564, 5248], [52, 2240, 2564, 5376], [52, 2240, 2564, 6146], [52, 2240, 2564, 6152], [52, 2240, 2564, 6160], [52, 2240, 2564, 6176], [52, 2240, 2564, 6400], [52, 2240, 2564, 7168], [52, 2240, 4416, 4610], [52, 2240, 4416, 4612], [52, 2240, 4416, 4640], [52, 2240, 4416, 4736], [52, 2240, 4416, 6146], [52, 2240, 4416, 6148], [52, 2240, 4416, 6176], [52, 2240, 4416, 6656], [52, 2240, 4736, 5376], [52, 2240, 4736, 6146], [52, 2240, 4736, 6148], [52, 2240, 4736, 6176], [52, 2240, 4736, 6400], [52, 2240, 4736, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2240_2336_2562.close
  · exact E19OutsideThreePart52_2240_2336_2564.close
  · exact E19OutsideThreePart52_2240_2336_4354.close
  · exact E19OutsideThreePart52_2240_2336_4356.close
  · exact E19OutsideThreePart52_2240_2336_4416.close
  · exact E19OutsideThreePart52_2240_2336_4610.close
  · exact E19OutsideThreePart52_2240_2336_4612.close
  · exact E19OutsideThreePart52_2240_2336_4640.close
  · exact E19OutsideThreePart52_2240_2336_4672.close
  · exact E19OutsideThreePart52_2240_2336_4736.close
  · exact E19OutsideThreePart52_2240_2336_4864.close
  · exact E19OutsideThreePart52_2240_2336_6146.close
  · exact E19OutsideThreePart52_2240_2336_6148.close
  · exact E19OutsideThreePart52_2240_2336_6656.close
  · exact E19OutsideThreePart52_2240_2564_3088.close
  · exact E19OutsideThreePart52_2240_2564_3104.close
  · exact E19OutsideThreePart52_2240_2564_3328.close
  · exact E19OutsideThreePart52_2240_2564_4354.close
  · exact E19OutsideThreePart52_2240_2564_4356.close
  · exact E19OutsideThreePart52_2240_2564_4360.close
  · exact E19OutsideThreePart52_2240_2564_4368.close
  · exact E19OutsideThreePart52_2240_2564_4384.close
  · exact E19OutsideThreePart52_2240_2564_4416.close
  · exact E19OutsideThreePart52_2240_2564_4610.close
  · exact E19OutsideThreePart52_2240_2564_4616.close
  · exact E19OutsideThreePart52_2240_2564_4624.close
  · exact E19OutsideThreePart52_2240_2564_4640.close
  · exact E19OutsideThreePart52_2240_2564_4672.close
  · exact E19OutsideThreePart52_2240_2564_4736.close
  · exact E19OutsideThreePart52_2240_2564_4864.close
  · exact E19OutsideThreePart52_2240_2564_5122.close
  · exact E19OutsideThreePart52_2240_2564_5124.close
  · exact E19OutsideThreePart52_2240_2564_5128.close
  · exact E19OutsideThreePart52_2240_2564_5136.close
  · exact E19OutsideThreePart52_2240_2564_5152.close
  · exact E19OutsideThreePart52_2240_2564_5184.close
  · exact E19OutsideThreePart52_2240_2564_5248.close
  · exact E19OutsideThreePart52_2240_2564_5376.close
  · exact E19OutsideThreePart52_2240_2564_6146.close
  · exact E19OutsideThreePart52_2240_2564_6152.close
  · exact E19OutsideThreePart52_2240_2564_6160.close
  · exact E19OutsideThreePart52_2240_2564_6176.close
  · exact E19OutsideThreePart52_2240_2564_6400.close
  · exact E19OutsideThreePart52_2240_2564_7168.close
  · exact E19OutsideThreePart52_2240_4416_4610.close
  · exact E19OutsideThreePart52_2240_4416_4612.close
  · exact E19OutsideThreePart52_2240_4416_4640.close
  · exact E19OutsideThreePart52_2240_4416_4736.close
  · exact E19OutsideThreePart52_2240_4416_6146.close
  · exact E19OutsideThreePart52_2240_4416_6148.close
  · exact E19OutsideThreePart52_2240_4416_6176.close
  · exact E19OutsideThreePart52_2240_4416_6656.close
  · exact E19OutsideThreePart52_2240_4736_5376.close
  · exact E19OutsideThreePart52_2240_4736_6146.close
  · exact E19OutsideThreePart52_2240_4736_6148.close
  · exact E19OutsideThreePart52_2240_4736_6176.close
  · exact E19OutsideThreePart52_2240_4736_6400.close
  · exact E19OutsideThreePart52_2240_4736_7168.close

/-! Erdős 19 degree-five star branch. -/
