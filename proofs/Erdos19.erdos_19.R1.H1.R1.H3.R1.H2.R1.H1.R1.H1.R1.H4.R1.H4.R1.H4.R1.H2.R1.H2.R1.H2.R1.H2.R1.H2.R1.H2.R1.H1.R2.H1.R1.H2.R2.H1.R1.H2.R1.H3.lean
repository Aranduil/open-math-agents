import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2306_2576_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (22762138770432, [(12,0x2006200801808100540008148010050082013000204a0004124040048100032020044440101108)]),
  (19287131052547, [(13,0x3880200510008140801050084013001004a00401220020482020120200245020011208004422001104)]),
  (91262102278789, [(11,0x988000861000098080205200201410000d0102014020104c000032040014501001110)]),
  (47426685699206, [(12,0x806200801840100601002148000250082012800104900003220000c8208011404004442001108)]),
  (38043750058631, [(15,0x9880020602200180410054004014400015040401408000d010021300400488008120840048080411400804480801104)]),
  (21209535748872, [(13,0x3880004602020180420051000114080205010021402000ca0100120810048110012020404480009110)]),
  (44069805039629, [(10,0x400610008148008050400214080024a0010122000848200092040804480401108)]),
  (30617232518033, [(13,0x58800206100081440400504004140804050120013000804a0004120808048120011208004440041108)]),
  (3046788679826, [(12,0x4006100021808001601040148010050400054040044c002012804004900011120000c440005104)]),
  (27813106981141, [(5,0x2180808050100034021004880011108)]),
  (106709960622998, [(13,0x100188000461010818084006010201480000d0200094040804a0001124000148808012020204500401110)]),
  (100193330665751, [(5,0x4188004050401014040084901001108)]),
  (1154502107800, [(10,0x10061000054800085040021408000ca00003240000c8100032021004500011120)]),
  (85435584035097, [(3,0x8018040085400005280)]),
  (10662964167072, [(9,0x98801006100009500100490000322000148100052024004480011104)]),
  (97517791370403, [(7,0x10180401054008014804004900009208000c808201104)]),
  (44534528068388, [(5,0x2180880052000094020084880201104)]),
  (20137135875110, [(6,0x806100021440000d0080412200084480101110)]),
  (74391314176296, [(6,0x20610080180402051000054084004420009104)]),
  (100180845233193, [(4,0x150081012400084480021104)]),
  (37234327393331, [(4,0x26102001402000c820201104)]),
  (83739665278004, [(3,0x218400205400101208)]),
  (12251939582916, [(3,0x11840000d400401280)]),
  (36459077352529, [(3,0x2018040025008003300)]),
  (17988058763990, [(3,0x54080204900401104)])]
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
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inr (ends [(6,0x1919)] []), .inr (ends [(8,0x1b001b)] []), .inr (ends [(6,0x1b001b)] []), .inr (ends [(6,0x1b001b)] []), .inl 26, .inr (ends [(2,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_3104


namespace E19OutsideThreePart52_2306_2576_3136

private def tables : List (Nat × List (Nat × Nat)) := [
  (54428061799045, [(14,0x2620000982000260208018040805200201420080504001140808050080413000204a008012040014501001110)]),
  (19964715148422, [(13,0x2018800206080401804008540002148000850802012800104900081220000c8200032020014502001108)]),
  (8885432950797, [(11,0x1001820010601008148008050400214080024a0010122000848200092040804480401108)]),
  (49779695004558, [(13,0x11880004601080142000150400094040015008003300000c880081208100480a0011400084440101104)]),
  (32472303775120, [(15,0x20018202006020081804010540080148004050410014040084c00021280008482080120201045000411200104440041108)]),
  (19258702219410, [(16,0x1062000418200086020005804100520008142010050400054048005008041280080490004122008048080411200044420005104)]),
  (98181845391637, [(11,0x2188000460200818040205040003408000d00840124010048800112080024501081120)]),
  (71903540939670, [(15,0x100188000160810018084006010021410000d0200814020804a00011240001488008120420048080811400014480401110)]),
  (23802886795549, [(5,0x8182020060200115001004880009204)]),
  (99025978217631, [(3,0x38080105400005202)]),
  (29345400826272, [(10,0x20262008018202006020009500010502040124000648100052024004420011104)]),
  (68462451565999, [(7,0x41880020608001140400450080212082004810401120)]),
  (73371918320304, [(5,0x40182002050202012800014880003104)]),
  (13405280838708, [(9,0x8018200205200081420040501002124004048204012024004441001104)]),
  (63533374133177, [(3,0x8014801004880003110)])]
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
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inr (ends [(6,0x191919)] []), .inr (ends [(6,0x1b1b1b)] []), .inr (ends [(8,0x1b001b)] []), .inr (ends [(6,0x1b001b)] []), .inl 26, .inr (ends [(2,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_3136


namespace E19OutsideThreePart52_2306_2576_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (29689048601221, [(12,0x2608000980820060100214400805080201410080500804130000448208012040014501001110)]),
  (20205182985350, [(13,0x818200106020441804008540002142004050102012800104900081220000c8200032022004501001110)]),
  (21209535748872, [(11,0x1180808060108014400205010021402000ca0100120810048110012020024480009110)]),
  (111155309226249, [(16,0x16100401820040602080150020050802014082005010801402000cc000412800104900041220000c5008011202004420801104)]),
  (35273712017421, [(12,0x4006101001820010601008142008050420014020024a0010122000848200092040804480401108)]),
  (75927455902606, [(13,0x101840004601200150020050800054100025010003300000c880081208100480a0011400084440101104)]),
  (90342550679695, [(15,0x201840000e080003808000e01100150008051010014100095010009402001490010120804048100092020204480005110)]),
  (108338606092944, [(11,0x984020060218014200405041001408400500802128000848208012020104500041104)]),
  (30618035727249, [(12,0x20610040182002051004014204005040101404008500820128008049020011208004440041108)]),
  (108319123556498, [(8,0x8602100144002050804014100804a002012400804808005104)]),
  (98181851158805, [(6,0x4602008180402050400034081004880009140)]),
  (1534796762006, [(5,0x100180802050080112400014880401110)]),
  (38809377323289, [(9,0x80180401050200414020014a0080122000148100052020084441001104)]),
  (99615763182620, [(3,0x218040804900009108)]),
  (52872259654815, [(5,0x1001840000d0200092040014809001120)]),
  (45839551627680, [(5,0x982002050400412080014808011104)]),
  (81709787030566, [(5,0x20184000851008014080104880101110)]),
  (73792566166057, [(3,0x54020404900021104)]),
  (61903736676657, [(8,0x26010021440004502020130000849004012200804480801108)]),
  (74535081926843, [(9,0x418200106020401440800502100122020048210012040024808003104)]),
  (40786138469440, [(3,0x81820000d008201104)]),
  (21995224311362, [(3,0x10014080044810201140)]),
  (83788459786573, [(3,0x8014080024900021110)]),
  (79384563960532, [(3,0x2018200205020101110)])]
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
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 24, .inr (ends [(6,0x19191919)] []), .inr (ends [(6,0x1b1b1b)] []), .inr (ends [(6,0x1b1b1b)] []), .inr (ends [(8,0x1b001b)] []), .inl 26, .inr (ends [(2,0x0)] []), .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_3200


namespace E19OutsideThreePart52_2306_2576_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (10875471145475, [(12,0xe20000984040060800414800025100041420010504200128080049004012200204820201202)]),
  (91296420200709, [(8,0x4602008148008050802014100805008005280000c880041202)]),
  (47426736030854, [(5,0x58400025008201280000c880003208)]),
  (91039400788615, [(8,0x26200003840800608008180810051004014084004881001202)]),
  (82541668731656, [(3,0x118082005100003280)]),
  (5556557893897, [(4,0x4061001018200805020041280)]),
  (11570688149650, [(6,0x8602040148002050804014100045009001240)]),
  (19002147852575, [(4,0x80060800414020014a00003208)]),
  (29345803469216, [(4,0x262008018200105020401240)]),
  (38608194077737, [(4,0x262000054020404900011220)]),
  (88274835735601, [(5,0x588000160800114020084900401208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4356


namespace E19OutsideThreePart52_2306_2576_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (66742603881472, [(7,0x801880200608000980402052004014200204a00049240)]),
  (107925645370502, [(6,0x1610040180400852000214200804a00085220)]),
  (100796772948264, [(4,0x162008018040205100011220)]),
  (46800121736527, [(3,0x2018200015100021280)]),
  (88538134258013, [(3,0x4018040025100011280)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 24,
  .inr [.inl 24, .inl 24, .inl 24, .inl 24, .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 26, .inl 26, .inl 26, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4360


namespace E19OutsideThreePart52_2306_2576_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (30012043566080, [(9,0x1018802006080009808020520040142040050080412404004810003202)]),
  (10656641714821, [(11,0x80188000260208018040805200201420004502100140408050088012804004820003204)]),
  (47418146106502, [(12,0x161004018040085200021420400502002140400350082012804004901005220000c820003202)]),
  (47597789649672, [(11,0x388000260800118080806010801440020501000328000249010012081004811001202)]),
  (1466005235977, [(8,0x16100401820080502004128001049000412204004812001202)]),
  (79242768631821, [(9,0x58804006101001820020520008142020050080092800404880009204)]),
  (40433846168462, [(3,0x118800025010003220)]),
  (44621155634576, [(7,0x2001820020601080148000150210014040404900021208)]),
  (3040885196946, [(5,0x2180810052000414048005008011220)]),
  (106977877072149, [(3,0x101880000d020401220)]),
  (80321681556374, [(11,0x100188040060810018084006010021440000d02008140200449000052200084820801202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4368


namespace E19OutsideThreePart52_2306_2576_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (10678124939525, [(11,0x8018800026010201480080504001140808050080412808004900041208000c810041202)]),
  (65189975694088, [(12,0xe20001180808060108014400025040081404002500800328000249010012081004811001202)]),
  (70446675609613, [(5,0x100184004060200814801004820009204)]),
  (29154282162322, [(6,0x8602008148010050400814020804900201202)]),
  (80323824341910, [(5,0x11840000d0200814020014a00005204)]),
  (32598981914909, [(4,0x2061001014108004820009204)]),
  (96852724765855, [(5,0x2184020050400034080014a00005202)]),
  (37694962181158, [(7,0x201840000d200401404000d0080092800104820041202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4384


namespace E19OutsideThreePart52_2306_2576_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (19671497058819, [(10,0xe2010018200105200041420010504040128010048800812088004810201202)]),
  (10654559769221, [(11,0x98800026080009808200601022148020050802014100045020201402000c810021202)]),
  (90333417383046, [(9,0x818201006010021480008508000d4020804a00005220000c820003202)]),
  (18948294482197, [(8,0x862000118080206010081410000d0200034021004880011208)]),
  (53933399344022, [(10,0x40062014018204006021001804080520000340800450102112800014880401202)]),
  (38809376275097, [(3,0x98080805008005280)]),
  (50687473627676, [(6,0xe02100980402050808014100804a00009220)]),
  (56816307837224, [(3,0x8018048005041001208)]),
  (112443587765679, [(4,0x1062000818200045010021208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4416


namespace E19OutsideThreePart52_2306_2576_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4610


namespace E19OutsideThreePart52_2306_2576_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4612


namespace E19OutsideThreePart52_2306_2576_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4616


namespace E19OutsideThreePart52_2306_2576_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4640


namespace E19OutsideThreePart52_2306_2576_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4672


namespace E19OutsideThreePart52_2306_2576_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4736


namespace E19OutsideThreePart52_2306_2576_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_4864


namespace E19OutsideThreePart52_2306_2576_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5122


namespace E19OutsideThreePart52_2306_2576_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5124


namespace E19OutsideThreePart52_2306_2576_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5128


namespace E19OutsideThreePart52_2306_2576_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5136


namespace E19OutsideThreePart52_2306_2576_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5152


namespace E19OutsideThreePart52_2306_2576_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5184


namespace E19OutsideThreePart52_2306_2576_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5248


namespace E19OutsideThreePart52_2306_2576_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_5376


namespace E19OutsideThreePart52_2306_2576_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_6148


namespace E19OutsideThreePart52_2306_2576_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_6152


namespace E19OutsideThreePart52_2306_2576_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_6176


namespace E19OutsideThreePart52_2306_2576_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_6208


namespace E19OutsideThreePart52_2306_2576_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_6272


namespace E19OutsideThreePart52_2306_2576_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2576, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2576, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2576_7168


namespace E19OutsideThreePart52_2306_2688_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (12524679866883, [(10,0x261010018200105200009440010508004141000249004012208004820201202)]),
  (88719439823109, [(8,0x400604008148008050800054080805008003220000c820041202)]),
  (46602102408326, [(7,0x584002060801014800035008003220000c840003208)]),
  (675731253513, [(7,0x1001840040602100148008050200412400104880041210)]),
  (62424078723982, [(7,0x980880052000054100015009001240000c880401202)]),
  (44036998410896, [(8,0x26100201820200602100142000150210014020084840011202)]),
  (72072320522786, [(5,0x418200026020003420000d008801240)]),
  (3079561960377, [(4,0x4060400814800805080011240)]),
  (74870462190528, [(3,0x218108005008101240)]),
  (71513831248976, [(3,0x818102005020041240)]),
  (76264317801174, [(3,0x58208005020081240)]),
  (29773656085466, [(3,0x1018100085100041208)]),
  (1453889164893, [(6,0x8604004180800251000812200014840081202)]),
  (45442014909920, [(3,0x818208005101001210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4356


namespace E19OutsideThreePart52_2306_2688_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4360


namespace E19OutsideThreePart52_2306_2688_4368

private def tables : List (Nat × List (Nat × Nat)) := [
  (29359208537088, [(6,0x200608010180802052004014201005009001204)]),
  (9556724812421, [(7,0x1001840200601008148008050802014024004820003204)]),
  (46602102254726, [(9,0x58400206080401804400502000d4024004900003220000c810003202)]),
  (36035799657358, [(9,0x1018400046012001480002501000540240049000032200204820401202)]),
  (11227130734735, [(11,0x3820000e0200038044005200201440400508002140440050080812200204810101202)]),
  (44036989891216, [(11,0x984080060808018086005201001420001502100140440050081012400084820011202)]),
  (6889176156306, [(3,0x8018040205080201240)]),
  (70482908520753, [(4,0x160800098042005100401208)]),
  (10078745595959, [(3,0x218040105020003240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4368]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4368] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4368


namespace E19OutsideThreePart52_2306_2688_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (9578224814341, [(9,0x1001810002601008148008050402014028004900041208000c810041202)]),
  (88615186639113, [(8,0x1006040101808080d020401402000c9000412104004810003202)]),
  (106389511463822, [(8,0x406100011804001504000940400150088012100204820401202)]),
  (90391976323215, [(9,0x3808000e010201440420504002540400149004012100204810101202)]),
  (44037041698192, [(7,0x9840200602280148000150200212400404840011202)]),
  (109799245851025, [(3,0x118041005020201240)]),
  (33002573154450, [(6,0x200604080180402050200414040804900201202)]),
  (98005660746643, [(6,0x10610002148000850420014080014820081204)]),
  (96826963350687, [(7,0x218408006010801480000d0200414020084840009204)]),
  (19398503040037, [(3,0x10018080205200201204)]),
  (27630129457207, [(3,0x20018100015010041208)]),
  (27533366137936, [(4,0x2060402014402004810003202)]),
  (20943203308506, [(4,0x4060401018040085100041208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4384


namespace E19OutsideThreePart52_2306_2688_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (21320496065027, [(7,0x1001820010520002141000848420012088004810201202)]),
  (9554627662469, [(10,0x26081001810002602080180402852002014200805040201402000c810021202)]),
  (90582525422726, [(8,0x20608004181001060204018040105080005402000c881001210)]),
  (654214473993, [(9,0x8018202006040101808200601000542008050200412200104841001204)]),
  (106404543835022, [(5,0x118040015040005402000c880081208)]),
  (73850436169871, [(6,0xe02000380440052000054041004840101202)]),
  (44037039075984, [(9,0x20018202006021001480400504000540840050100212200404840011202)]),
  (38156518514969, [(6,0x40604004142001050200414020044820005202)]),
  (35274939442353, [(6,0x1608000581008050100114022004820801202)]),
  (64002143069236, [(6,0x2601008148002050800214084004820005202)]),
  (29467841027001, [(4,0x4060400814800084880401208)]),
  (102985817069628, [(3,0x5810000d010009220)]),
  (53620997577037, [(3,0x2001804000d200201220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4416


namespace E19OutsideThreePart52_2306_2688_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4610


namespace E19OutsideThreePart52_2306_2688_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4612


namespace E19OutsideThreePart52_2306_2688_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4616


namespace E19OutsideThreePart52_2306_2688_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4624


namespace E19OutsideThreePart52_2306_2688_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4640


namespace E19OutsideThreePart52_2306_2688_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4672


namespace E19OutsideThreePart52_2306_2688_4864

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_4864


namespace E19OutsideThreePart52_2306_2688_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5122


namespace E19OutsideThreePart52_2306_2688_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5124


namespace E19OutsideThreePart52_2306_2688_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5128


namespace E19OutsideThreePart52_2306_2688_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5136


namespace E19OutsideThreePart52_2306_2688_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5152


namespace E19OutsideThreePart52_2306_2688_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5184


namespace E19OutsideThreePart52_2306_2688_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5248


namespace E19OutsideThreePart52_2306_2688_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_5376


namespace E19OutsideThreePart52_2306_2688_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_6148


namespace E19OutsideThreePart52_2306_2688_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_6152


namespace E19OutsideThreePart52_2306_2688_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_6160


namespace E19OutsideThreePart52_2306_2688_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_6176


namespace E19OutsideThreePart52_2306_2688_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_6208


namespace E19OutsideThreePart52_2306_2688_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 2688, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 2688, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_2688_7168


namespace E19OutsideThreePart52_2306_4616_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_5136


namespace E19OutsideThreePart52_2306_4616_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_5152


namespace E19OutsideThreePart52_2306_4616_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_5184


namespace E19OutsideThreePart52_2306_4616_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_5248


namespace E19OutsideThreePart52_2306_4616_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_5376


namespace E19OutsideThreePart52_2306_4616_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_6148


namespace E19OutsideThreePart52_2306_4616_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_6160


namespace E19OutsideThreePart52_2306_4616_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_6176


namespace E19OutsideThreePart52_2306_4616_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_6208


namespace E19OutsideThreePart52_2306_4616_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_6272


namespace E19OutsideThreePart52_2306_4616_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4616, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4616, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4616_7168


namespace E19OutsideThreePart52_2306_4640_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_5184


namespace E19OutsideThreePart52_2306_4640_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_5248


namespace E19OutsideThreePart52_2306_4640_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_5376


namespace E19OutsideThreePart52_2306_4640_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_6148


namespace E19OutsideThreePart52_2306_4640_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_6152


namespace E19OutsideThreePart52_2306_4640_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_6160


namespace E19OutsideThreePart52_2306_4640_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_6208


namespace E19OutsideThreePart52_2306_4640_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_6272


namespace E19OutsideThreePart52_2306_4640_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2306, 4640, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2306, 4640, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2306_4640_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2306, 2576, 3104], [52, 2306, 2576, 3136], [52, 2306, 2576, 3200], [52, 2306, 2576, 4356], [52, 2306, 2576, 4360], [52, 2306, 2576, 4368], [52, 2306, 2576, 4384], [52, 2306, 2576, 4416], [52, 2306, 2576, 4610], [52, 2306, 2576, 4612], [52, 2306, 2576, 4616], [52, 2306, 2576, 4640], [52, 2306, 2576, 4672], [52, 2306, 2576, 4736], [52, 2306, 2576, 4864], [52, 2306, 2576, 5122], [52, 2306, 2576, 5124], [52, 2306, 2576, 5128], [52, 2306, 2576, 5136], [52, 2306, 2576, 5152], [52, 2306, 2576, 5184], [52, 2306, 2576, 5248], [52, 2306, 2576, 5376], [52, 2306, 2576, 6148], [52, 2306, 2576, 6152], [52, 2306, 2576, 6176], [52, 2306, 2576, 6208], [52, 2306, 2576, 6272], [52, 2306, 2576, 7168], [52, 2306, 2688, 4356], [52, 2306, 2688, 4360], [52, 2306, 2688, 4368], [52, 2306, 2688, 4384], [52, 2306, 2688, 4416], [52, 2306, 2688, 4610], [52, 2306, 2688, 4612], [52, 2306, 2688, 4616], [52, 2306, 2688, 4624], [52, 2306, 2688, 4640], [52, 2306, 2688, 4672], [52, 2306, 2688, 4864], [52, 2306, 2688, 5122], [52, 2306, 2688, 5124], [52, 2306, 2688, 5128], [52, 2306, 2688, 5136], [52, 2306, 2688, 5152], [52, 2306, 2688, 5184], [52, 2306, 2688, 5248], [52, 2306, 2688, 5376], [52, 2306, 2688, 6148], [52, 2306, 2688, 6152], [52, 2306, 2688, 6160], [52, 2306, 2688, 6176], [52, 2306, 2688, 6208], [52, 2306, 2688, 7168], [52, 2306, 4616, 5136], [52, 2306, 4616, 5152], [52, 2306, 4616, 5184], [52, 2306, 4616, 5248], [52, 2306, 4616, 5376], [52, 2306, 4616, 6148], [52, 2306, 4616, 6160], [52, 2306, 4616, 6176], [52, 2306, 4616, 6208], [52, 2306, 4616, 6272], [52, 2306, 4616, 7168], [52, 2306, 4640, 5184], [52, 2306, 4640, 5248], [52, 2306, 4640, 5376], [52, 2306, 4640, 6148], [52, 2306, 4640, 6152], [52, 2306, 4640, 6160], [52, 2306, 4640, 6208], [52, 2306, 4640, 6272], [52, 2306, 4640, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2306_2576_3104.close
  · exact E19OutsideThreePart52_2306_2576_3136.close
  · exact E19OutsideThreePart52_2306_2576_3200.close
  · exact E19OutsideThreePart52_2306_2576_4356.close
  · exact E19OutsideThreePart52_2306_2576_4360.close
  · exact E19OutsideThreePart52_2306_2576_4368.close
  · exact E19OutsideThreePart52_2306_2576_4384.close
  · exact E19OutsideThreePart52_2306_2576_4416.close
  · exact E19OutsideThreePart52_2306_2576_4610.close
  · exact E19OutsideThreePart52_2306_2576_4612.close
  · exact E19OutsideThreePart52_2306_2576_4616.close
  · exact E19OutsideThreePart52_2306_2576_4640.close
  · exact E19OutsideThreePart52_2306_2576_4672.close
  · exact E19OutsideThreePart52_2306_2576_4736.close
  · exact E19OutsideThreePart52_2306_2576_4864.close
  · exact E19OutsideThreePart52_2306_2576_5122.close
  · exact E19OutsideThreePart52_2306_2576_5124.close
  · exact E19OutsideThreePart52_2306_2576_5128.close
  · exact E19OutsideThreePart52_2306_2576_5136.close
  · exact E19OutsideThreePart52_2306_2576_5152.close
  · exact E19OutsideThreePart52_2306_2576_5184.close
  · exact E19OutsideThreePart52_2306_2576_5248.close
  · exact E19OutsideThreePart52_2306_2576_5376.close
  · exact E19OutsideThreePart52_2306_2576_6148.close
  · exact E19OutsideThreePart52_2306_2576_6152.close
  · exact E19OutsideThreePart52_2306_2576_6176.close
  · exact E19OutsideThreePart52_2306_2576_6208.close
  · exact E19OutsideThreePart52_2306_2576_6272.close
  · exact E19OutsideThreePart52_2306_2576_7168.close
  · exact E19OutsideThreePart52_2306_2688_4356.close
  · exact E19OutsideThreePart52_2306_2688_4360.close
  · exact E19OutsideThreePart52_2306_2688_4368.close
  · exact E19OutsideThreePart52_2306_2688_4384.close
  · exact E19OutsideThreePart52_2306_2688_4416.close
  · exact E19OutsideThreePart52_2306_2688_4610.close
  · exact E19OutsideThreePart52_2306_2688_4612.close
  · exact E19OutsideThreePart52_2306_2688_4616.close
  · exact E19OutsideThreePart52_2306_2688_4624.close
  · exact E19OutsideThreePart52_2306_2688_4640.close
  · exact E19OutsideThreePart52_2306_2688_4672.close
  · exact E19OutsideThreePart52_2306_2688_4864.close
  · exact E19OutsideThreePart52_2306_2688_5122.close
  · exact E19OutsideThreePart52_2306_2688_5124.close
  · exact E19OutsideThreePart52_2306_2688_5128.close
  · exact E19OutsideThreePart52_2306_2688_5136.close
  · exact E19OutsideThreePart52_2306_2688_5152.close
  · exact E19OutsideThreePart52_2306_2688_5184.close
  · exact E19OutsideThreePart52_2306_2688_5248.close
  · exact E19OutsideThreePart52_2306_2688_5376.close
  · exact E19OutsideThreePart52_2306_2688_6148.close
  · exact E19OutsideThreePart52_2306_2688_6152.close
  · exact E19OutsideThreePart52_2306_2688_6160.close
  · exact E19OutsideThreePart52_2306_2688_6176.close
  · exact E19OutsideThreePart52_2306_2688_6208.close
  · exact E19OutsideThreePart52_2306_2688_7168.close
  · exact E19OutsideThreePart52_2306_4616_5136.close
  · exact E19OutsideThreePart52_2306_4616_5152.close
  · exact E19OutsideThreePart52_2306_4616_5184.close
  · exact E19OutsideThreePart52_2306_4616_5248.close
  · exact E19OutsideThreePart52_2306_4616_5376.close
  · exact E19OutsideThreePart52_2306_4616_6148.close
  · exact E19OutsideThreePart52_2306_4616_6160.close
  · exact E19OutsideThreePart52_2306_4616_6176.close
  · exact E19OutsideThreePart52_2306_4616_6208.close
  · exact E19OutsideThreePart52_2306_4616_6272.close
  · exact E19OutsideThreePart52_2306_4616_7168.close
  · exact E19OutsideThreePart52_2306_4640_5184.close
  · exact E19OutsideThreePart52_2306_4640_5248.close
  · exact E19OutsideThreePart52_2306_4640_5376.close
  · exact E19OutsideThreePart52_2306_4640_6148.close
  · exact E19OutsideThreePart52_2306_4640_6152.close
  · exact E19OutsideThreePart52_2306_4640_6160.close
  · exact E19OutsideThreePart52_2306_4640_6208.close
  · exact E19OutsideThreePart52_2306_4640_6272.close
  · exact E19OutsideThreePart52_2306_4640_7168.close

/-! Erdős 19 degree-five star branch. -/
