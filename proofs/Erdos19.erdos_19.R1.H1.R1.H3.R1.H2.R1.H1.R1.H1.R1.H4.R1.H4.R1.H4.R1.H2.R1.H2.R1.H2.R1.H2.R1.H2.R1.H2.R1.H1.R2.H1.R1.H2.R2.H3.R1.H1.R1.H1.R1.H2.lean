import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_770_2060_2066

private def tables : List (Nat × List (Nat × Nat)) := [
  (64160915788931, [(26,0xf000401a00000e2010018200105400041480202510004140220048800812088004502001120a00442280110400842400090500024120008d004003200200c208202a02000a40800288004094000224800408c0)]),
  (73120121106693, [(23,0x9a00001640028148008050802014080084900041220001450180111020044100810c0200424080108400841400210480084108080d00000b080804a801002900120a201202500010920)]),
  (83687575294471, [(29,0x21c0000262020018201005400401440080508040140810050100612404004881021210008481002114008044800211102004420021104010430000509000841400210440104108028d000403200020c400043080080a800022880004920)]),
  (29868173038856, [(28,0x8070000099000016100101820002540008148020051000814200205008003280400484001120860048101091200024440009108100441004109001041400050480014108020d000023200008c200012a02008a401002880002920)]),
  (1484233779339, [(28,0x470020019000406200011500008520001144020050400114080045008003240010488000521008048200052048024482001108002430080109000842100030484004110020d000803200200c200042a02040a4000425010008c0)]),
  (108338761292686, [(21,0x3a00004620110184000151001014100015020041280000c880003210020482002111084044100210900024110200d000403101000a800402900480a20002a4800048c0)]),
  (98706999486607, [(26,0x80610000382040054002014404005081001408009501000524004048401012080484810881120001444200110802044100410900024108800d000083200800c400803080020a800012900080a2001024820008c0)]),
  (90583748152720, [(27,0x98408006081001500200520200142040050400054084005010021280200488002121020048208012042104500041108002430040109004041400090420013402000c800043100002a80400290100094000124800408c0)]),
  (13931951833489, [(25,0x801a004006400101480400504010140800450100214020014a0020124008048402012081004482001108001421008105040041100a10420083200008c400083080020a800042900020a2040024800208c0)]),
  (31714060372886, [(27,0x1101c002006801001880400610108182008052001014040205008801280004490000522020048408812040204500401110000c4200110c00204240201084000c122800d000803102000c200402900040a2008025000428c0)]),
  (82189705323928, [(22,0x400e8010019000016200005480080508002141020048400032081004500011120100430000508420041406010481004110100c80000b100004c202012900810a2000124820008c0)]),
  (5238752938395, [(17,0x201c0000468020018204045100201420000d0100052800024810401120204444010110840041210010420083200004a2004025001008c0)]),
  (44223838636448, [(21,0x801c002006800801900200620080182000254000814100045010081402000c88000920440444101010c004042400110440024109000c800043101000a200042500200920)]),
  (44397347814177, [(19,0x5a0000862008014800105080081410000c8800812100014820021110040442020110408042101010480804110080c400013080200a800802880800940)]),
  (11824603876259, [(19,0x401c000406800021820110540040148010050804014080104a0080108440041100410422003401000c80000b101000c201002a00400a2000424820208c0)]),
  (36578772222756, [(19,0x101a00008540000344000250400094020404a001012101004820101204000c50200108420041400030480084110400c40000b080400a401002500002920)]),
  (83794322491942, [(11,0x5c0000162000058200085100401404010482002120400242120010500804108100a20)]),
  (47910807260199, [(18,0x27000081900200620000982000854000214100085010021402040490004120820044101010c080142100410480404108004a800202900200940)]),
  (72126327104943, [(6,0x200501040111004042102010482003200004920)]),
  (72145401062196, [(3,0x101208000c4400210c0)]),
  (48737882738871, [(10,0x16100801820400540100140200144400030440403200002a800012900400940)]),
  (29021164592057, [(8,0x40064008014800205040401280002481000310404031020008c0)]),
  (70756365701564, [(3,0x20018200084820201044)]),
  (98660016227901, [(9,0x2001900002610200150004050401014081004a000090440103080200a80)]),
  (20738297348671, [(3,0x211040104140020c40)]),
  (47314488759360, [(7,0x101840002508001141000448200050840082a00010920)]),
  (47408696380356, [(7,0x11840000d400003410000d0200211200804210800c80)]),
  (5606627652299, [(3,0x201c000044110020940)]),
  (1468930311373, [(3,0x92801004410010940)]),
  (71825591337567, [(3,0x34400024440101084)]),
  (54132502534904, [(3,0x2001c000014110002a80)]),
  (75390779937787, [(3,0x21c002004440201044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(27,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x0)] []), .inr (ends [(27,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x0)] []), .inr (ends [(27,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(21,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(26,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 2066]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 2066] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_2066


namespace E19OutsideThreePart52_770_2060_2320

open E19OutsideThreeApi (Palette admissible checked compatible covered grow skipOK testPrefix zipAll)
open E19H3SmallCases (zipAll_exists)
open E19StarOutsideLastReject (skip_false)
open E19InsideThreePalette (sound)

/- Check the last three triples of an outside-star layout. -/


namespace E19OutsideBlockedIndexedThreeTerminal

private def next (pool : List Nat) (a : Nat) : List Nat :=
  pool.filter fun b => Nat.blt a b && compatible a b

private theorem choose_next (j : Fin 3) (n : Nat) (xs pool G : List Nat)
    (h : G ∈ grow (testPrefix j) (n+1) xs pool) :
    ∃ a ∈ pool, testPrefix j (xs++[a]) = true ∧
      G ∈ grow (testPrefix j) n (xs++[a]) (next pool a) := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
  change G ∈ (if testPrefix j (xs++[a]) then
    grow (testPrefix j) n (xs++[a]) (next pool a) else []) at hm
  by_cases H : testPrefix j (xs++[a]) = true
  · exact ⟨a,ha,H,by simpa only [H,if_true] using hm⟩
  · simp [H] at hm

private abbrev FinalStep := Sum Nat Nat
private abbrev MiddleStep := Sum Nat (List FinalStep)
private abbrev StartStep := Sum Nat (List MiddleStep)

private def omitOrColor (j : Fin 3) (base xs : List Nat) (step : FinalStep) : Bool :=
  match step with
  | .inl r => if r = 0 then !E19OutsideThreeApi.check (base ++ xs)
    else skipOK j xs (r-1)
  | .inr pack => E19OutsideThreeApi.accept (base ++ xs) pack

private theorem either (j : Fin 3) (base xs : List Nat) (step : FinalStep)
    (h : omitOrColor j base xs step = true) (hcanon : testPrefix j xs = true)
    (hd : admissible (base ++ xs) = true) :
    ∃ f g c, E19OutsideThreeApi.Colors.check (base ++ xs) f g c = true := by
  cases step with
  | inl r =>
    change (if r = 0 then !E19OutsideThreeApi.check (base ++ xs)
      else skipOK j xs (r-1)) = true at h
    by_cases hz : r = 0
    · rw [if_pos hz,← E19StarOutsideAdmissibleFast.check_eq,hd] at h
      contradiction
    · rw [if_neg hz] at h
      exact (skip_false _ _ _ h hcanon).elim
  | inr pack => exact E19StarPairMaskCache.good _ pack h

private def allows (j : Fin 3) (base xs : List Nat)
    (palettes : List Palette) (a b c : Nat) (step : FinalStep) : Bool :=
  match step with
  | .inl r =>
    if 128 ≤ r then
      (palettes[r-128]?).elim false (fun p => covered [p] a b c)
    else omitOrColor j base (xs ++ [a,b,c]) step
  | .inr _ => omitOrColor j base (xs ++ [a,b,c]) step

private theorem allows_sound (j : Fin 3) (base xs : List Nat)
    (palettes : List Palette) (a b c : Nat) (step : FinalStep)
    (h : allows j base xs palettes a b c step = true) :
    covered palettes a b c = true ∨ omitOrColor j base (xs ++ [a,b,c]) step = true := by
  cases step with
  | inl r =>
    by_cases hr : 128 ≤ r
    · simp only [allows,hr,if_true] at h
      cases hp : palettes[r-128]? with
      | none => simp [hp] at h
      | some p =>
        have hs : covered [p] a b c = true := by simpa [hp] using h
        refine Or.inl (List.any_eq_true.mpr ⟨p,List.mem_of_getElem? hp,?_⟩)
        simpa [covered] using hs
    · exact Or.inr (by simpa only [allows,hr,if_false] using h)
  | inr pack => exact Or.inr h

private def last (j : Fin 3) (base xs pool : List Nat) (a b : Nat)
    (palettes : List Palette) (steps : List FinalStep) : Bool :=
  zipAll (fun c step => allows j base xs palettes a b c step) pool steps

private def middle (j : Fin 3) (base xs pool : List Nat) (a : Nat)
    (palettes : List Palette) (steps : List MiddleStep) : Bool :=
  zipAll (fun b step => match step with
    | .inl r => skipOK j (xs ++ [a,b]) r
    | .inr rows => last j base xs (next pool b) a b palettes rows) pool steps

private def accept (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (steps : List StartStep) : Bool :=
  let palettes := palettes.map E19OutsideThreeApi.expand
  checked (base ++ xs) palettes &&
    zipAll (fun a step => match step with
      | .inl r => skipOK j (xs ++ [a]) r
      | .inr rows => middle j base xs (next pool a) a palettes rows) pool steps

theorem verified (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (steps : List StartStep)
    (h : accept j base xs pool palettes steps = true)
    (G : List Nat) (hG : G ∈ grow (testPrefix j) 3 xs pool)
    (hvalid : admissible (base ++ G) = true) :
    ∃ f g c, E19OutsideThreeApi.Colors.check (base ++ G) f g c = true := by
  obtain ⟨a,ha,haCan,haG⟩ := choose_next j 2 xs pool G hG
  obtain ⟨b,hb,hbCan,hbG⟩ := choose_next j 1 (xs ++ [a]) (next pool a) G haG
  obtain ⟨c,hc,hcCan,hcG⟩ := choose_next j 0 ((xs ++ [a]) ++ [b])
    (next (next pool a) b) G hbG
  have he : G = xs ++ [a,b,c] := by
    simpa only [grow,List.mem_singleton,List.append_assoc,List.cons_append,List.nil_append] using hcG
  subst G
  unfold accept at h
  obtain ⟨hpal,hsteps⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sa,hsa⟩ := zipAll_exists _ _ _ hsteps ha
  cases sa with
  | inl r => exact (skip_false _ _ _ hsa haCan).elim
  | inr rows =>
    change middle j base xs (next pool a) a _ rows = true at hsa
    unfold middle at hsa
    obtain ⟨sb,hsb⟩ := zipAll_exists _ _ _ hsa hb
    cases sb with
    | inl r =>
      simp only [List.append_assoc,List.cons_append,List.nil_append] at hbCan
      exact (skip_false _ _ _ hsb hbCan).elim
    | inr more =>
      change last j base xs (next (next pool a) b) a b _ more = true at hsb
      unfold last at hsb
      obtain ⟨sc,hsc⟩ := zipAll_exists _ _ _ hsb hc
      rcases allows_sound j base xs _ a b c sc hsc with hcgood | hcother
      · simpa only [List.append_assoc] using sound
          (base ++ xs) _ a b c hpal hcgood
      · simp only [List.append_assoc,List.cons_append,List.nil_append] at hcCan
        exact either j base _ _ hcother hcCan hvalid

private def checkOne (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (a : Nat) (step : StartStep) : Bool :=
  match step with
  | .inl r => skipOK j (xs ++ [a]) r
  | .inr rows => middle j base xs (next pool a) a palettes rows

private abbrev TerminalPart := List Nat × List StartStep

private def checkPart (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (part : TerminalPart) : Bool :=
  zipAll (checkOne j base xs pool (palettes.map E19OutsideThreeApi.expand))
    part.1 part.2

private def checkTable (base xs : List Nat) (palettes : List Palette) : Bool :=
  checked (base ++ xs) (palettes.map E19OutsideThreeApi.expand)

private theorem zipAll_append_true {α β : Type} (f : α → β → Bool)
    (xs zs : List α) (ys ws : List β)
    (h1 : zipAll f xs ys = true) (h2 : zipAll f zs ws = true) :
    zipAll f (xs ++ zs) (ys ++ ws) = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact h2
    | cons y ys => simp [zipAll] at h1
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipAll] at h1
    | cons y ys =>
      change (f x y && zipAll f xs ys) = true at h1
      obtain ⟨hxy,ht⟩ := Bool.and_eq_true_iff.mp h1
      exact Bool.and_eq_true_iff.mpr ⟨hxy,ih ys ht⟩

private theorem checkPart_flatMap (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (parts : List TerminalPart)
    (h : ∀ part ∈ parts, checkPart j base xs pool palettes part = true) :
    checkPart j base xs pool palettes (parts.flatMap Prod.fst,parts.flatMap Prod.snd) = true := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
    have hp := h part (by simp)
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    unfold checkPart at hp ht ⊢
    rw [List.flatMap_cons,List.flatMap_cons]
    exact zipAll_append_true _ _ _ _ _ hp ht

theorem accepts_parts (j : Fin 3) (base xs pool : List Nat)
    (palettes : List Palette) (parts : List TerminalPart)
    (hm : pool = parts.flatMap Prod.fst)
    (ht : checkTable base xs palettes = true)
    (hp : ∀ part ∈ parts, checkPart j base xs pool palettes part = true) :
    accept j base xs pool palettes (parts.flatMap Prod.snd) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact ht
  · have hr := checkPart_flatMap j base xs pool palettes parts hp
    change zipAll (checkOne j base xs pool (palettes.map E19OutsideThreeApi.expand))
      (parts.flatMap Prod.fst) (parts.flatMap Prod.snd) = true at hr
    rw [← hm] at hr
    exact hr

end E19OutsideBlockedIndexedThreeTerminal

/- Verify the outside-star prefix that includes the full-color fallback. -/

open E19OutsideBlockedIndexedThreeTerminal

private def baseBlocks : List Nat := E19OutsideThreeApi.start 0
private def chosenPrefix : List Nat := [52, 770, 2060, 2320]
private def candidates : List Nat := E19OutsideThreeApi.remaining 0 chosenPrefix
private def unpackIndex : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 64 :: unpackIndex n (value >>> 6)

private def endIndexed (chunks : List (Nat × Nat)) (exceptions : List (Nat × FinalStep)) :
    List FinalStep :=
  ((chunks.flatMap fun (n,value) => unpackIndex n value).zipIdx).map fun (tag,i) =>
    if tag == 63 then (exceptions.lookup i).getD (.inl 0) else .inl (128+tag)

private def tables : List E19OutsideThreeApi.Palette := [
  (3409493397732, [(5,0x1184004050800414080024a01001204)]),
  (3457469949972, [(21,0x2001c00a0062020018408006082015802001540002140804050110012200104840005208080442004509001041400030440044048010c800103100008c200802a00800a40)]),
  (9151194599607, [(15,0x201a00020620080182040050200054044005008201280001490000922008048100111208004240003050000c108100c20)]),
  (21133800997929, [(3,0x1018404005080041208)]),
  (21134069302313, [(21,0x1001a000406100005802020540008148040450800054020804841001204004448002110800844101010c0100424000908404041401010484004049000c200043008800a20)]),
  (24227207198845, [(5,0x4144004048200211200083200002a40)]),
  (29010427173817, [(13,0x9c0020052004012801004880101210082481000912020042400190420403100200c201003008040a40)]),
  (31121402435865, [(22,0x2007002001880008540004148001050800414080014a00201240200488000521000148100811200084420021104200430100108404041400030120483200400c200082a00080a40)]),
  (31626973284763, [(19,0x201c008006200041820004510020142008050200034040034a00009220002481040112004044200050c000142410010482004048020c80000b008004a20)]),
  (32092504330691, [(17,0x98809006080801500010520040142020050400094080804a00009220040482020120440044100410840084108020c200403008400a40)]),
  (44334300867718, [(23,0x401a00002600804142000a50082012800104900003220000c8400051080014411001090080421100105020041200090424004048008c800023100010c200043009010a804002901000a20)]),
  (47658168263320, [(24,0xe80100588040060800054800805080021410008502000324020048400032081004500011120100430000508410041402010481004110a010120403200002c400013080006c022012900810a20)]),
  (47675015987346, [(23,0x401c000806800801802100520000341011050104014020104a002012400104880041208004448001110800144110010500084121001044010410a0010128003200008c408002a00002a20)]),
  (49092558527428, [(9,0x111840000d2000034080204a0001120800444802011040204210080c02)]),
  (49807997770343, [(6,0x40620010182040051000412088004410200c20)]),
  (54132502553336, [(3,0x2001c0000848210010c0)]),
  (54538199405364, [(15,0x9c00002620000982002050100032100404820201204440448004110840044102010840014108004c400803080002c02)]),
  (57420252056350, [(23,0x1401a00400620300182000460080095000025020401280100488040121010048204012044004500801090400421008104401041090010120403200400c400083080002c020022a00004a20)]),
  (58970391348827, [(7,0x2001c00008610200140420048202011400403200800a20)]),
  (62967051289380, [(25,0x6180200854000034400025080009410002500810128000148808012101004820101204000c500401108000c3000210908004210801050000c1208010121003200400c40000b080400c021002a00400a40)]),
  (66543413181846, [(4,0x46100101420000b200008a80)]),
  (66898423792534, [(26,0x40070010018804046100005820010600820148004050100814022004a0001124000148808012102204810081140000c420009104004430008109000242100030480084048200c408003082000c020062a00010a20)]),
  (70739054138330, [(15,0x40180200851010012804104821001204002448004110800444108010840204048400c800043080010c020202a00040a20)]),
  (79581719903009, [(18,0x107001001a0000862008014800105080081410008500800322000148201011080884410a0108404041202010440013080800c020802a00080a40)]),
  (81416660981344, [(15,0x83a0002060820014400084880021210010442004110400242404010840084048200c80000b080040c020022a00200a40)]),
  (81708552086153, [(20,0x407000041a0020060801018022025080009410002502080140400250080412400104840041204000c50020110820043020010908003200800c204002900008a20)]),
  (82317390955071, [(18,0x806800201880000e080003802080540001141040050220014020104900401208100481002114000844100090c00024240020c400043008200a20)]),
  (82617205660672, [(20,0x2006200801820000e0081015000205200401420100500808128001049002012104004810101108020424000508401041200410440023080140a800022900004a20)]),
  (83138992789613, [(6,0x400680000988001051000212100404482000a20)]),
  (93197707610728, [(4,0x161000114020084810040c80)]),
  (94387448659025, [(9,0x200184002060090014102205020009402000c8200111200083080100a20)]),
  (94390777828084, [(3,0x98400205040011204)]),
  (99044715370530, [(24,0x10068000818408006080041802080540000341001050104412800104880401208080448004110808044101010c0008424010108400841400810440084048008c800403100180c020042a00002a40)]),
  (111992136341704, [(13,0x11a00400508100141001050101014028004902001204020450000912002041200810421003100008a40)])]
set_option maxRecDepth 24000 in
private def part0 : TerminalPart := ([2592, 2624, 2688],[
  .inr [.inr (endIndexed [(26,0x2041042042c85482842c42c410410410410b284)] []), .inr (endIndexed [(26,0x2cc44b28b2cc28a28a2d12cb28a2ca28a28b30a)] []), .inr (endIndexed [(26,0x48c44820b20828828a2c82c820a20828a20b288)] []), .inr (endIndexed [(21,0x820410420420820a2c82c410410410b)] []), .inr (endIndexed [(17,0xc45130a31130a29144c28a28a)] []), .inr (endIndexed [(15,0xc2cc44b2cb2cc30b2cb311)] []), .inr (endIndexed [(16,0x2081041042c8108104104104)] []), .inr (endIndexed [(16,0x30b1041042cc10a2c4104104)] []), .inr (endIndexed [(15,0x1510411610b2c42842cb104)] []), .inr (endIndexed [(16,0x20410420420810a444444104)] []), .inr (endIndexed [(14,0x2041042c820410b104104)] []), .inr (endIndexed [(14,0x31510411610c68428a10c)] []), .inr (endIndexed [(14,0x20810410810c20420a104)] []), .inr (endIndexed [(15,0x820410420b2081082c42c4)] []), .inr (endIndexed [(13,0x122d12cb2cb49944b2d1)] []), .inr (endIndexed [(11,0x8204104108119204)] []), .inr (endIndexed [(11,0xc2de3112d62cb30c)] []), .inr (endIndexed [(11,0x152c410411c10b544)] []), .inr (endIndexed [(10,0x30b29a2cb2cb30a)] []), .inr (endIndexed [(10,0x21529120830820a)] []), .inr (endIndexed [(2,0x544)] []), .inr (endIndexed [(3,0x848c)] []), .inr (endIndexed [(3,0x8791)] []), .inr (endIndexed [(3,0xb78c)] []), .inr (endIndexed [(3,0x8104)] []), .inr (endIndexed [(2,0x216)] []), .inr (endIndexed [(2,0x104)] []), .inr (endIndexed [(3,0x11104)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(26,0x2492466092498061862462c62892c624b28b18a)] []), .inr (endIndexed [(26,0x410466090412860410462c60471c11c1281181)] []), .inr (endIndexed [(26,0x410451cb0412870410472c50471c11c1281281)] []), .inr (endIndexed [(21,0x10410474c70411c10472c70471c7281)] []), .inr (endIndexed [(19,0x6249246249261186189186289189)] []), .inr (endIndexed [(17,0x10410412cb2c15db04104b041)] []), .inr (endIndexed [(18,0x5cb2ca4cb28b84a28a2932ca28a)] []), .inr (endIndexed [(18,0x410410471c10531c10471c11c7)] []), .inr (endIndexed [(15,0x724a1d31c91ca1c724b1c7)] []), .inr (endIndexed [(16,0x410414ca0412810464c604a)] []), .inr (endIndexed [(16,0x64b4c71cb1e04d31cb1c71c7)] []), .inr (endIndexed [(14,0x1c724a1d81c91ca1c71c9)] []), .inr (endIndexed [(14,0x410411d31d304a1c1047)] []), .inr (endIndexed [(13,0x71e01852c7821186146)] []), .inr (endIndexed [(15,0x192cb4cb2cb2d94d34cb2d3)] []), .inr (endIndexed [(11,0x61c94c71931c91d3)] []), .inr (endIndexed [(11,0x1041049245249057)] []), .inr (endIndexed [(11,0x10410411931c104a)] []), .inr (endIndexed [(10,0x4104119324104a)] []), .inr (endIndexed [(10,0x1892874c724780a)] []), .inr (endIndexed [(2,0x6d9)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x9253)] []), .inr (endIndexed [(2,0x1ca)] []), .inr (endIndexed [(3,0x3f613)] [(2,.inr 374162308981199872)]), .inr (endIndexed [(2,0x25b)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(26,0x55145558a5d154a28a45145628a55128a29128a)] []), .inr (endIndexed [(26,0x410475930412870410474470471c11c1281281)] []), .inr (endIndexed [(26,0x4104c28c04128a04105144c04a54128a281301)] []), .inr (endIndexed [(21,0x10410474c70411c10474c70471c7281)] []), .inr (endIndexed [(17,0xc45130a31130a29144c28a28a)] []), .inr (endIndexed [(15,0x104104c5cc04c04104c041)] []), .inr (endIndexed [(16,0x31529330a30c28a29330a28a)] []), .inr (endIndexed [(16,0x410411c70412810471c11c7)] []), .inr (endIndexed [(17,0x75512874c74c72871c74531c7)] []), .inr (endIndexed [(18,0x4104105328104a28105146004a)] []), .inr (endIndexed [(16,0x5554c71d31d54d31e01c71c7)] []), .inr (endIndexed [(14,0x1d554a1d61cc1ca1c71cc)] []), .inr (endIndexed [(14,0x410411d31cc04a1c1047)] []), .inr (endIndexed [(13,0x780c1d630730c1c7307)] []), .inr (endIndexed [(13,0x154515534d1553451451)] []), .inr (endIndexed [(11,0x75514471d31d31d3)] []), .inr (endIndexed [(11,0x10410513165cc04c)] []), .inr (endIndexed [(11,0x10410411d31c104a)] []), .inr (endIndexed [(10,0x410411d330104a)] []), .inr (endIndexed [(10,0x1d52871c730730a)] []), .inr (endIndexed [(2,0x555)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x2080c)] []), .inr (endIndexed [(2,0x50a)] []), .inr (endIndexed [(2,0x613)] []), .inr (endIndexed [(3,0x1554c)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part0_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part0 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part1 : TerminalPart := ([3074, 3104, 3136],[
  .inr [.inr (endIndexed [(23,0xa2042041082085482882c82c410410410b)] []), .inr (endIndexed [(19,0xa249246249250186189186289189)] []), .inr (endIndexed [(15,0xb2cb44b2cb2d144b2cb5d1)] []), .inr (endIndexed [(16,0x1082041042d5208104104104)] []), .inr (endIndexed [(16,0x10b2c41042e028a2c4104104)] []), .inr (endIndexed [(15,0x410911310924a24424b104)] []), .inr (endIndexed [(16,0x104204204215286444444104)] []), .inr (endIndexed [(14,0x1081042c854810b104104)] []), .inr (endIndexed [(14,0x109109116109249289109)] []), .inr (endIndexed [(14,0x108108108113408288104)] []), .inr (endIndexed [(13,0x42041082c84062c42c4)] []), .inr (endIndexed [(13,0xb2cb2cb2cb55144b2d1)] []), .inr (endIndexed [(9,0x8108104208248)] []), .inr (endIndexed [(9,0x93492494c9250)] []), .inr (endIndexed [(9,0xb10b1044c42d0)] []), .inr (endIndexed [(8,0x215246209215)] []), .inr (endIndexed [(8,0x2cb68b2cb2d5)] []), .inr (endIndexed [(8,0x348248209215)] []), .inr (endIndexed [(4,0x810550)] []), .inr (endIndexed [(4,0x2c8348)] []), .inr (endIndexed [(4,0x2c9809)] []), .inr (endIndexed [(3,0xa204)] []), .inr (endIndexed [(3,0x18208)] []), .inr (endIndexed [(3,0x4109)] []), .inr (endIndexed [(4,0x109109)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(21,0xa0410445810471c10472c4044104101)] []), .inr (endIndexed [(17,0x2089189082082189082289089)] []), .inr (endIndexed [(15,0xb0410572c15d104104b041)] []), .inr (endIndexed [(16,0x28b10410b54428a104104104)] []), .inr (endIndexed [(16,0x81041101042081042081104)] []), .inr (endIndexed [(15,0xa1041162471071c424b104)] []), .inr (endIndexed [(16,0x81041601042081042442044)] []), .inr (endIndexed [(14,0x2c410b1d511310b104104)] []), .inr (endIndexed [(14,0x28710410e2471071c7109)] []), .inr (endIndexed [(14,0x2810411164c11071c1044)] []), .inr (endIndexed [(15,0x208410458b0820820842c2)] []), .inr (endIndexed [(13,0xb2d154b2d54d144b2d1)] []), .inr (endIndexed [(9,0x2104104589082)] []), .inr (endIndexed [(9,0x1041249389053)] []), .inr (endIndexed [(9,0x1041044601044)] []), .inr (endIndexed [(10,0x41041198241042)] []), .inr (endIndexed [(8,0x8a1c72c2542)] []), .inr (endIndexed [(8,0x54a1d6242082)] []), .inr (endIndexed [(3,0x2084)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(4,0x2c9793)] []), .inr (endIndexed [(3,0x18396)] []), .inr (endIndexed [(3,0x17104)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(21,0xa04104b28104a2810512cb04a2ca281)] []), .inr (endIndexed [(19,0xc45144684c44c18619118630c191)] []), .inr (endIndexed [(17,0xc0410412cb2c130c04104b041)] []), .inr (endIndexed [(18,0x28b2cc4cb28b30a28a2932ca28a)] []), .inr (endIndexed [(18,0x28b2cc4cb28b30a28a2d32ca28a)] []), .inr (endIndexed [(15,0xa2d144a2cb28a28a2cb2ca)] []), .inr (endIndexed [(16,0x28104128104a28104644604a)] []), .inr (endIndexed [(16,0x68b4d32cb2d54d32cb4cb4d5)] []), .inr (endIndexed [(14,0x29040c30a31a28a28a28c)] []), .inr (endIndexed [(14,0x28104130a30128a281050)] []), .inr (endIndexed [(13,0xc2cc18b2cc3063062c6)] []), .inr (endIndexed [(15,0x212cb44b2cb2d54d144b2d1)] []), .inr (endIndexed [(9,0x104114464d3453)] []), .inr (endIndexed [(9,0x104144b2cb04c)] []), .inr (endIndexed [(9,0x104104628104a)] []), .inr (endIndexed [(8,0x4104630104a)] []), .inr (endIndexed [(10,0x55531a32131a30a)] []), .inr (endIndexed [(8,0x44c44a31130a)] []), .inr (endIndexed [(3,0xa555)] []), .inr (endIndexed [(4,0x301041)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [(4,0x30b2cc)] []), .inr (endIndexed [(3,0xa2d3)] []), .inr (endIndexed [(3,0xc2cc)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part1_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part1 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part2 : TerminalPart := ([3200, 4114, 4162],[
  .inr [.inr (endIndexed [(21,0xa0410481c10471c10472c70471c7201)] []), .inr (endIndexed [(17,0xa45128c44c28a29144c28a28a)] []), .inr (endIndexed [(15,0xb04104b2c130c04104b041)] []), .inr (endIndexed [(16,0x28831320b20a20828820a20a)] []), .inr (endIndexed [(16,0x2810411c104a1c10471c11c7)] []), .inr (endIndexed [(17,0xa80b4474c72c72871c72cb1c7)] []), .inr (endIndexed [(18,0x28104104820104a28104844804a)] []), .inr (endIndexed [(16,0x2c84c71cb1c84c81cb1c71c7)] []), .inr (endIndexed [(14,0x2a060c5873072871c71cc)] []), .inr (endIndexed [(14,0x2810412073012871c1047)] []), .inr (endIndexed [(13,0xb80c14b1c83071c7147)] []), .inr (endIndexed [(13,0xb2d12cb2d24d144b2d1)] []), .inr (endIndexed [(9,0x1d2111c81d31d3)] []), .inr (endIndexed [(9,0x10414452cb04c)] []), .inr (endIndexed [(9,0x10410531c104a)] []), .inr (endIndexed [(8,0x4104830104a)] []), .inr (endIndexed [(8,0x2cc1c72c730a)] []), .inr (endIndexed [(10,0x80830720730720a)] []), .inr (endIndexed [(3,0xa759)] []), .inr (endIndexed [(4,0x301041)] []), .inr (endIndexed [(4,0x2c1041)] []), .inr (endIndexed [(4,0x2e02cc)] []), .inr (endIndexed [(3,0xa513)] []), .inr (endIndexed [(3,0x18213)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(13,0x12c10412cb04c0412c1)] []), .inr (endIndexed [(14,0x20a208104108208204104)] []), .inr (endIndexed [(14,0x1ca10b1131071c72cb104)] []), .inr (endIndexed [(13,0x82c81041c820b1c4104)] []), .inr (endIndexed [(13,0x72871151161071c71cc)] []), .inr (endIndexed [(13,0x12810411081011c7047)] []), .inr (endIndexed [(12,0x1cb1c41081c81c72c7)] []), .inr (endIndexed [(12,0x54b2cb2cb2d54d32d3)] []), .inr (endIndexed [(9,0x71d52071c81c7)] []), .inr (endIndexed [(9,0x10410512d32c1)] []), .inr (endIndexed [(8,0x410411c8041)] []), .inr (endIndexed [(8,0x1c72c71c71cc)] []), .inr (endIndexed [(8,0x1d52072071c8)] []), .inr (endIndexed [(4,0x301041)] []), .inr (endIndexed [(4,0x2c1041)] []), .inr (endIndexed [(3,0xa1c4)] []), .inr (endIndexed [(3,0x18208)] []), .inr (endIndexed [(3,0xb10b)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(12,0x40a24924924928940a)] []), .inr (endIndexed [(13,0x608244a08209108228a)] []), .inr (endIndexed [(12,0x30a249249249249289)] []), .inr (endIndexed [(12,0x30a41030a30c28a290)] []), .inr (endIndexed [(11,0xc08218c082086402)] []), .inr (endIndexed [(8,0x182089189242)] []), .inr (endIndexed [(8,0x409249249250)] []), .inr (endIndexed [(8,0x19041118a450)] []), .inr (endIndexed [(7,0x6089189082)] []), .inr (endIndexed [(7,0x6089249082)] []), .inr (endIndexed [(3,0x2082)] []), .inr (endIndexed [(3,0x2082)] []), .inr (endIndexed [(3,0xc249)] []), .inr (endIndexed [(2,0x289)] []), .inr (endIndexed [(2,0x309)] []), .inr (endIndexed [(3,0x11249)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part2_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part2 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part3 : TerminalPart := ([4164, 4168, 4176],[
  .inr [.inr (endIndexed [(12,0x5104105b05b041801)] []), .inr (endIndexed [(12,0x4c04104c5cc30c041)] []), .inr (endIndexed [(11,0xc2cb30b2cb30c2cb)] []), .inr (endIndexed [(9,0x10410512cb2cc)] []), .inr (endIndexed [(9,0x10410412cb05b)] []), .inr (endIndexed [(8,0x4104130c04c)] []), .inr (endIndexed [(8,0x3113116cc44c)] []), .inr (endIndexed [(3,0xc6db)] []), .inr (endIndexed [(4,0x2c1041)] []), .inr (endIndexed [(4,0x2cb2cc)] []), .inr (endIndexed [(3,0xb2db)] []), .inr (endIndexed [(3,0xb2cc)] []), .inr (endIndexed [(4,0x441041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(11,0x1510b10410b10a104)] []), .inr (endIndexed [(12,0x204204104204204104)] []), .inr (endIndexed [(12,0x30455510410c10a284)] []), .inr (endIndexed [(11,0x81081042c8108104)] []), .inr (endIndexed [(9,0x82081041044c4)] []), .inr (endIndexed [(9,0x152cb104104544)] []), .inr (endIndexed [(8,0x20829330c20a)] []), .inr (endIndexed [(8,0x20829320c20a)] []), .inr (endIndexed [(3,0x4555)] []), .inr (endIndexed [(4,0x30820c)] []), .inr (endIndexed [(4,0x2cb2cc)] []), .inr (endIndexed [(3,0x4204)] []), .inr (endIndexed [(3,0x42c4)] []), .inr (endIndexed [(4,0x11b6c4)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(12,0x1c42c41041c41cb104)] []), .inr (endIndexed [(12,0x1c41e01041071071cc)] []), .inr (endIndexed [(12,0x44041044101107044)] []), .inr (endIndexed [(11,0x70821040820822c2)] []), .inr (endIndexed [(9,0x7082104104082)] []), .inr (endIndexed [(9,0x10410532cb04c)] []), .inr (endIndexed [(8,0x410411c1042)] []), .inr (endIndexed [(8,0x1c22871c2082)] []), .inr (endIndexed [(3,0x2082)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(3,0x41c4)] []), .inr (endIndexed [(3,0x42c4)] []), .inr (endIndexed [(4,0x101041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part3_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part3 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part4 : TerminalPart := ([4228, 4240, 4288],[
  .inr [.inr (endIndexed [(12,0x1c41101131131071c4)] []), .inr (endIndexed [(11,0x71041162c710710b)] []), .inr (endIndexed [(11,0x152cb4cb2cb4d32cb)] []), .inr (endIndexed [(9,0x103494494c9253)] []), .inr (endIndexed [(9,0x710b1044c41c4)] []), .inr (endIndexed [(8,0x5552874c91ca)] []), .inr (endIndexed [(8,0x1cb2871cb1ca)] []), .inr (endIndexed [(3,0x4115)] []), .inr (endIndexed [(4,0x2cd251)] []), .inr (endIndexed [(4,0x2e0253)] []), .inr (endIndexed [(3,0x4104)] []), .inr (endIndexed [(3,0x18613)] []), .inr (endIndexed [(4,0x104244)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(12,0x54411511811a10a29a)] []), .inr (endIndexed [(12,0x4404104810110a044)] []), .inr (endIndexed [(11,0x8084108082082802)] []), .inr (endIndexed [(11,0x194514534594d1451)] []), .inr (endIndexed [(9,0x6102104204082)] []), .inr (endIndexed [(9,0x10410514d3053)] []), .inr (endIndexed [(8,0x41041201042)] []), .inr (endIndexed [(8,0x54229a642542)] []), .inr (endIndexed [(3,0x2102)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(4,0x81041)] []), .inr (endIndexed [(3,0x4104)] []), .inr (endIndexed [(3,0x18213)] []), .inr (endIndexed [(4,0x101041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(11,0x1511510468711511a)] []), .inr (endIndexed [(11,0x81081044c8108104)] []), .inr (endIndexed [(10,0x20410b1c81042c4)] []), .inr (endIndexed [(8,0x2081041131c4)] []), .inr (endIndexed [(8,0x3cb4d32cb813)] []), .inr (endIndexed [(8,0x54b104107544)] []), .inr (endIndexed [(7,0x84d34c8213)] []), .inr (endIndexed [(2,0x115)] []), .inr (endIndexed [(3,0x20215)] []), .inr (endIndexed [(3,0xb219)] []), .inr (endIndexed [(3,0xb2d3)] []), .inr (endIndexed [(2,0x104)] []), .inr (endIndexed [(3,0x4684)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part4_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part4 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part5 : TerminalPart := ([4356, 4360, 4384],[
  .inr [.inr (endIndexed [(10,0x30934930938924c)] []), .inr (endIndexed [(10,0x1c71101046041c4)] []), .inr (endIndexed [(9,0xc1d52876091ca)] []), .inr (endIndexed [(9,0x71d52871cc1ca)] []), .inr (endIndexed [(9,0x73492961c91ca)] []), .inr (endIndexed [(4,0x115115)] []), .inr (endIndexed [(5,0x1a1cd25a)] []), .inr (endIndexed [(5,0xc26024c)] []), .inr (endIndexed [(4,0x107104)] []), .inr (endIndexed [(4,0x60e396)] []), .inr (endIndexed [(4,0x104244)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(10,0x1c71081042044c4)] []), .inr (endIndexed [(10,0x410410444c4044)] []), .inr (endIndexed [(9,0x104104720c04a)] []), .inr (endIndexed [(9,0x71d52871cc30a)] []), .inr (endIndexed [(9,0x75482881cc20a)] []), .inr (endIndexed [(4,0x115115)] []), .inr (endIndexed [(5,0xc041041)] []), .inr (endIndexed [(5,0xc5e064c)] []), .inr (endIndexed [(4,0x107104)] []), .inr (endIndexed [(4,0x608213)] []), .inr (endIndexed [(4,0x104544)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(9,0x7084104221082)] []), .inr (endIndexed [(9,0xc2de30b14b30c)] []), .inr (endIndexed [(9,0x71c4104707404)] []), .inr (endIndexed [(8,0x1c23072c2302)] []), .inr (endIndexed [(8,0x1cd308302082)] []), .inr (endIndexed [(3,0x2084)] []), .inr (endIndexed [(4,0x8280c)] []), .inr (endIndexed [(4,0x8235e)] []), .inr (endIndexed [(4,0x2cb78c)] []), .inr (endIndexed [(3,0x1c216)] []), .inr (endIndexed [(3,0x4104)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part5_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part5 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part6 : TerminalPart := ([4416, 4612, 4616],[
  .inr [.inr (endIndexed [(9,0x155514554d3453)] []), .inr (endIndexed [(9,0x122cb44b2cb493)] []), .inr (endIndexed [(9,0x152cb44b2cb553)] []), .inr (endIndexed [(8,0x5554554d1553)] []), .inr (endIndexed [(8,0x5514534d1553)] []), .inr (endIndexed [(3,0x19699)] []), .inr (endIndexed [(4,0x655555)] []), .inr (endIndexed [(4,0x2cb2d1)] []), .inr (endIndexed [(4,0x2cb2d3)] []), .inr (endIndexed [(3,0xb2d3)] []), .inr (endIndexed [(3,0xb2d5)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(3,0x2102)] []), .inr (endIndexed [(4,0x80091)] []), .inr (endIndexed [(4,0x25f253)] []), .inr (endIndexed [(3,0x7004)] []), .inr (endIndexed [(3,0x8213)] []), .inr (endIndexed [(3,0x4244)] []), .inr (endIndexed [(4,0x1c4244)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(3,0x1a79a)] []), .inr (endIndexed [(4,0x41041)] []), .inr (endIndexed [(4,0x25e24c)] []), .inr (endIndexed [(3,0x90d3)] []), .inr (endIndexed [(3,0xe393)] []), .inr (endIndexed [(3,0xd24c)] []), .inr (endIndexed [(4,0x260251)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part6_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part6 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part7 : TerminalPart := ([4624, 4640, 4672],[
  .inr [.inr (endIndexed [(3,0x15115)] []), .inr (endIndexed [(4,0x41041)] []), .inr (endIndexed [(4,0x41041)] []), .inr (endIndexed [(3,0x7104)] []), .inr (endIndexed [(3,0x1c613)] []), .inr (endIndexed [(3,0x42c4)] []), .inr (endIndexed [(4,0x41041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(2,0x95)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [(3,0x1780c)] []), .inr (endIndexed [(2,0x213)] []), .inr (endIndexed [(2,0x54c)] []), .inr (endIndexed [(3,0x1041)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [(2,0x82)] []), .inr (endIndexed [(3,0x1554c)] []), .inr (endIndexed [(3,0x2099)] []), .inr (endIndexed [(3,0xb2cc)] []), .inr (endIndexed [(2,0x1d9)] []), .inr (endIndexed [(2,0x2cc)] []), .inr (endIndexed [(3,0x769a)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part7_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part7 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part8 : TerminalPart := ([4736, 5122, 5124],[
  .inr [.inr (endIndexed [(2,0x542)] []), .inr (endIndexed [(3,0x1508c)] []), .inr (endIndexed [(3,0x91)] []), .inr (endIndexed [(3,0x2024c)] []), .inr (endIndexed [(2,0xa)] []), .inr (endIndexed [(2,0x213)] []), .inr (endIndexed [(3,0x20251)] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part8_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part8 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part9 : TerminalPart := ([5128, 5136, 5152],[
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part9_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part9 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part10 : TerminalPart := ([5184, 5248, 5376],[
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])],
  .inr [.inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] []), .inr (endIndexed [] [])]])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part10_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part10 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part11 : TerminalPart := ([6146, 6176, 6208],[
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part11_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part11 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
private def part12 : TerminalPart := ([6272, 6656, 7168],[
  .inr [],
  .inr [],
  .inr []])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem part12_ok : checkPart 0 baseBlocks chosenPrefix candidates tables part12 = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem verifiedThreeTerminal :
    accept 0 baseBlocks chosenPrefix candidates tables (([part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12] : List TerminalPart).flatMap Prod.snd) = true := by
  refine accepts_parts 0 baseBlocks chosenPrefix candidates tables [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12] (by decide +kernel) (by decide +kernel) ?_
  intro part hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok
  · exact part1_ok
  · exact part2_ok
  · exact part3_ok
  · exact part4_ok
  · exact part5_ok
  · exact part6_ok
  · exact part7_ok
  · exact part8_ok
  · exact part9_ok
  · exact part10_ok
  · exact part11_ok
  · exact part12_ok

theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 chosenPrefix) := by
  refine (Classical.choose_spec (E19OutsideBoundedTree.branch_form_goal 0 3 chosenPrefix)).mpr ?_
  intro _
  apply E19OutsideBoundedCoverage.of_pairs
  intro G hG hvalid
  exact verified 0 _ _ _ _ _ verifiedThreeTerminal G hG hvalid

end E19OutsideThreePart52_770_2060_2320


namespace E19OutsideThreePart52_770_2060_2688

private def tables : List (Nat × List (Nat × Nat)) := [
  (64475272188928, [(18,0x1007000801820000e0081015000205200401420100504040140201049000112104004810009108010430008109000142100110120a03400004c10)]),
  (90712307151109, [(21,0x201c004006040281480080508020141008050202014020084900041220001450100111020044100810c0400424002105000841200210426004048080d00000b080100c02)]),
  (97110859106694, [(18,0x87000441900100608040181001050800294020104900003220000c8410011100014420005104090421100105020041200090424004048008c10)]),
  (15157926828808, [(19,0x81c0004060800095002005100081404010484001120820048101011202004440009108010414000504800141080610120083400020c200083040008c02)]),
  (97352229182350, [(18,0x80064001018401006008005480001504000322004048400812088004502001120008444210110400842400090440084048200d000403100800c02)]),
  (37134373465487, [(22,0x4007000081900000e08000380240054002014404005040025404001490040121080048201012040204480005110800442008110401042402010480024108800c400a03042000c02)]),
  (2601343322768, [(22,0x106400009840200608008180260052020014204015020801220008484080120401045020011200104440041104002430040109004041400090420404048004d000403100100c02)]),
  (40182791941521, [(22,0x407001001900002604080180204052010014100405020011404008500820124001048202012041004480041108001421008105040041100210420024048008c400203040002c02)]),
  (105776503115922, [(22,0x100700080190002060808418101005200081420110501040140208049000412200104820011120000c44001110800144100210484004111041042000c048004d000023100004c10)]),
  (70527679245844, [(23,0x2001c0080061004018200016008005500040520002140804050104012200104840005208000c50004111008044200030c0011424000305000141100030420103400040c400023080400c02)]),
  (21854274784662, [(26,0x400640001184002060810018100106008101480040508000340806050080112400014880801210000c820881204020450040110800244100110c00204240201084000c120021012080b102000c208103040002c02)]),
  (55085172472089, [(20,0x806100101810008540004142001050202012402004880005204020448002111040044108010c040042101010500804120201044000c048400d000043100200c02)]),
  (101194550352670, [(16,0x270000119008006080005810008540000940810048401012081004811001140200424008104401041090010120083080002c02)]),
  (4467986603295, [(18,0x80064000118408006008041500000d020801404400490000522000148210011200044300101090002421040105040041090010120143081000c10)]),
  (6290685887264, [(17,0x801c0020064004018400026080081440020504000920440044800111040404300101090004421040104400241080210120023400004c02)]),
  (22819778878371, [(12,0x10604200180220052004014020104820041204001448000511040043008410842003401000c20)]),
  (14537058255401, [(17,0x101840400604008148000450800814040015008201210080482001112000844101010c0100424000908404041420010440803080020c10)]),
  (89718513345711, [(11,0x2001840000e008801404200500a001240800450040111004042102010484004048008d00)]),
  (6412734046513, [(14,0x1608000581000160088014408005008401220040482002114008044801011080403400080c201003040040c02)]),
  (36961070912308, [(6,0x406100081410000c4400411080084110200c10)]),
  (41305610668853, [(10,0x10060810014100015020003404200482010120402045000811100024300800c10)]),
  (17947128303799, [(3,0x32400044480100c20)]),
  (101233453644220, [(14,0x800608080181020050400034040084820011204400450020112000144202010c002042110010480043100100c20)]),
  (63518593811005, [(6,0x80604000980204054000114200224110040c20)]),
  (105669927750596, [(3,0x35000804111000c10)]),
  (10258631311821, [(6,0x20050402012200204500401108000c240010c10)]),
  (19596224795728, [(3,0x214100014880101084)]),
  (88251786433370, [(10,0x4060080214400204840041208400481001110480042420010840043080008c10)]),
  (18580096357085, [(9,0x418100025100081220100444000310400842400030840804049000d00)]),
  (22592788895200, [(7,0x21810080600a00144000250400032040104440002c20)]),
  (14619330648679, [(7,0x401840400510020141000144220010844004110010c20)]),
  (4106570794346, [(3,0x41c004004500011084)]),
  (61663254284919, [(3,0x219001005040004c20)]),
  (6299275821856, [(4,0x20064000814400013080004c10)]),
  (97352234949518, [(3,0x20019000015100003220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(21,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(21,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(19,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 2688]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 2688] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_2688


namespace E19OutsideThreePart52_770_2060_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (2751377060101, [(15,0x9a00020520020142008050202014020084900041220001450100111020044100810c020042108010480084108401012)]),
  (17946022063238, [(19,0x401a001106400201880080520080144001050800214020804a00041240000c8800032104004440005108001441104109008042110010500024109001012)]),
  (22411847860492, [(16,0x86800041880008600888150080050808014082005010201280080490100111000244100030c040042400410840204108011012)]),
  (673455480845, [(22,0x100640120184004060812018020205200201440020508002140808050100814020024a001012200024840009204080448040110801042102010500044120201044080410a201012)]),
  (40169908841361, [(21,0x801a0040064000058800206100801802020510100142000450110014020804a0020124001048202012041004480041108001430001108402041410010440204108009012)]),
  (66816841558035, [(19,0x41900000e10004182000460088014808005082001408008501000528000848800052080204811001120400442100110400242400030500084120009012)]),
  (2908385216020, [(18,0x200620200184000560080055000085020101404400488100121000148200031400104440201108000c30004509001041400030480014110011012)]),
  (110878897376150, [(19,0x10018800046101081820010600820148004050100414022004a0001124020048408812040204500401110000c4200110c00204240201084000c120021012)]),
  (61971146777240, [(11,0x588040060800054800805080021408000c90000321010045000111201004300601048)]),
  (40412387529115, [(12,0x4680200182040051002014200805020003404004481040112020444400050c00014211001048)]),
  (36664192637468, [(16,0x806801001840000e008081480002510008142000450200814020404a00201210080482004111000844101010c00424241001044)]),
  (57386026011806, [(19,0x1001a004006203001820004600800950001051000094084004a0100122010048404012044004500005110200424008108401041401010480104109001012)]),
  (81507291338786, [(19,0x20019000406200081840800608004180208054001014800104a0004122000248204012040804480201104040430002109004042100410500024120081044)]),
  (38213285596067, [(7,0x801880100520040142010050200051204004110041042)]),
  (71198356112164, [(13,0x101a000086008021500001508000940800250081012801004820101204000c5000210908004210801012)]),
  (71028709925684, [(11,0x9820800520008140400150080032100404820101120000c4410011040804210005042)]),
  (70723820622007, [(12,0x1680080182040054010014800015010401402001490000922008048200111208004240003042)]),
  (39411888794808, [(8,0xe400005420200502001124004048402011040044300041048)]),
  (99903134548543, [(11,0x201a00000e4000038208005012001402010490040120800845000211040024300201048)]),
  (691784132674, [(3,0x414801004820201140)]),
  (101869150215108, [(7,0x21820000d40041121000444800111100804110005012)]),
  (94387448659025, [(6,0xe80000940200444800811048004122001044)]),
  (79457837749210, [(3,0x214400024482001090)]),
  (989386707677, [(5,0x40182000251000212104004480003104)]),
  (795131890402, [(3,0x4018800025008011044)]),
  (705067374700, [(3,0x9a004005400081044)]),
  (39842734213628, [(3,0x818200105100003208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_3088


namespace E19OutsideThreePart52_770_2060_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (73271356824832, [(16,0xe0081015000085080401410100500808128001049002012200804840201208400481001111004044200410c00204240005084)]),
  (4625991048324, [(19,0x118400206080401810044540020142080050220014048005009001280004488040121040048101011200404410009090000c120041044000c108005012)]),
  (35857827569677, [(18,0x10064012018400406081201802020508020141002050080092800404880009210002481020112010044200410840044120201044080410a001012)]),
  (106148322204558, [(15,0x110184020060808014200015040041280000c8801012100204822001140800448002111004044100210900024110021012)]),
  (90562273544848, [(20,0x10640000984004060400818028005080101410001502002128020048800212102004810041140800448004111001044100090c010042401010500024108101012)]),
  (109076514373778, [(20,0x20064008418102006008081420000d040005404100500820128008049000412200104820011120000c44001110800144110010c00084121001044410410a001012)]),
  (85497801816083, [(18,0x1064000038400406080061802040508002141080050200214040014a000212200014820081204400448000909020042100030500084120009012)]),
  (2749201437716, [(17,0x20190080061020018208016008005500008502010140440048800412100094820201140010444002110801142400030480014110041012)]),
  (3871065836694, [(16,0x4006801081820400604004180204050801814022004a000112400014880081204120450000910400443000810900024210021012)]),
  (64170170049176, [(16,0x40060808018100085040021402000c9000032202004840003208000c81040114000444804010c020042400050842004140201048)]),
  (40423108250011, [(18,0x468020019008006080801810404510020142008050200034040014a000092200024810401120004444010110800143000050904004120801012)]),
  (44224508145056, [(19,0x5a00200640080982040254000814400205080081410020502001140402050080032200104820011104040430010109000442104010440024108021012)]),
  (24606742479649, [(12,0x1680100181080051000414200085008005208000c48002111004044208210840404120201044)]),
  (39174751131810, [(21,0x401a0080064000818408006080041802080540000342001050100034021004a0040122010048404012081004810201120080442020110404043000410500024120081044)]),
  (40411503549347, [(15,0x101a004006100041810800600844150040051004014020104a00021220001448000511000144210010c02004212041042)]),
  (10186249503524, [(18,0x4068000118100086008021500000d10000941010050201012402004840401208000c50000512010044208210908004210801050000c120801012)]),
  (89723119865258, [(5,0x10190002050220012400404410081090)]),
  (22702554878638, [(13,0x8018200806008101500000d0100034021004a00009220001450010111004044200810900014140005042)]),
  (89718513345967, [(3,0x2014081004440101084)]),
  (799573515056, [(11,0xc01a00008600810144010050200814040044a0020121008048100411400104440003104)]),
  (81502285673907, [(6,0x20680000582080050108011100804211001050)]),
  (61927727632567, [(8,0x26080011500400502002140400149000111100044422001090)]),
  (83873088515000, [(3,0x39000105100011210)]),
  (99903134548543, [(6,0xe40001181002050100412400084500081084)]),
  (70661744727002, [(3,0x1018100085100011104)]),
  (80154223907549, [(3,0x10018200025100021210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_3200


namespace E19OutsideThreePart52_770_2060_4114

private def tables : List (Nat × List (Nat × Nat)) := [
  (90712307151109, [(17,0x201c0000268010018801006100081480080508020140840050100212400104881401208001450040112010044200810c01004210021048)]),
  (97110860678278, [(16,0x1006800441900002520000944001050800094080804a00041240000c880009204002448000510800144102090c00104210809048)]),
  (13318831131143, [(18,0x8700210182010054001014801005100201420100502006124040048801212040084500201120200442002110401043000090840404120021044)]),
  (47387361420552, [(15,0x221c00001610010182000254000814802005100081420000ca01021208200481002112000244204011040084300005048)]),
  (22589934938641, [(16,0x20068010019000086100101480100508010140800450102012800804900401220010482020120410044800411080014211001044)]),
  (109059466645650, [(17,0x401c0020064000035001005200081420000d0200414040804a010012400104880041208004448000310800144100030c00084121001044)]),
  (44139398536724, [(12,0x200620200184000154000214080405011001220001482000314000444802011080044120005044)]),
  (88806104642200, [(14,0x400620100182000152002014200085010081280000c900003208000c81040114000444804010c00804210081048)]),
  (40423125223835, [(11,0x11a0020062020018204045100201408000d01000528000248800092041004480101108)]),
  (35427744036128, [(14,0x2006800801900002620000950002051000814200205020201240000c88000920400444101010c00044210401044)]),
  (89351036437284, [(10,0x4068000419000085400003440100502010128010048200031408004210003048)]),
  (63349311671092, [(6,0x370000038200014a00201204000c500021044)]),
  (105908192743607, [(7,0x81880001610100150000149002012080804810401084)]),
  (75085692735932, [(3,0x20018200084820401044)]),
  (29534390370879, [(4,0x20061010014080804880021104)]),
  (9487910545474, [(5,0x4188010048200031040024120011044)]),
  (13908223662148, [(5,0x101880000d4000034400044820201044)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 4114]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 4114] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_4114


namespace E19OutsideThreePart52_770_2060_4164

private def tables : List (Nat × List (Nat × Nat)) := [
  (44684054502400, [(15,0x401c002006200801820000e008101500020520040142010150404014020204a0000522008048400111100404420081090)]),
  (97901984998286, [(11,0x200190000462000054100015020041280000c88010121002048220091200084440009090)]),
  (1258442991636, [(12,0x800700080188080060820058020025080021408400488000921000148202011200104440045090)]),
  (106325732889239, [(10,0x1868000098800025080101408040500800921000844800031104004420011090)]),
  (4689001318811, [(7,0x200182080060410014080014a000092201004480101108)]),
  (101982468576163, [(8,0x406800041810010540080148008050804014020014420201090)]),
  (4677894196004, [(14,0x27000101a000046040021802008540020141000250200094020404a0000522010048200051201004420021090)]),
  (36961431628596, [(3,0x98200205040041208)]),
  (46027060589119, [(13,0x3900000e080201810000e0082015000205202001420800500860128008048804012080044440009090)]),
  (75433357976516, [(5,0x2001810000d2000212201004840021120)]),
  (111414728464717, [(3,0x9a00000d200021110)]),
  (601900227919, [(3,0x54800104820011120)]),
  (70670334661594, [(3,0x8018801005008041208)]),
  (45437308602463, [(5,0x8190002060081014800024840005120)]),
  (27200590531298, [(3,0x41a004005200003120)]),
  (53480954419308, [(3,0x218804005400009208)]),
  (92433212119796, [(3,0x4019000205009001210)]),
  (10054541781012, [(3,0x39000025080041210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 4164]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 4164] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_4164


namespace E19OutsideThreePart52_770_2060_4288

private def tables : List (Nat × List (Nat × Nat)) := [
  (55527929426181, [(10,0x807000009a000086080201420080504020140808050080412204004440821104)]),
  (70722575850630, [(10,0x10068004419002006080401810010508080141000250080032100014420005104)]),
  (158935068180, [(11,0x2001c0020064008058020015400021408040501100122001048400052080104440201108)]),
  (30614548745238, [(12,0x40070010818200106008201500040508020140406050080052202804840081204000c420201104)]),
  (39805284651671, [(7,0x942004050201014020024840005208000c440003104)]),
  (82312112005272, [(16,0x1700000590040060808058100015400201420001504002540400850080032202004840003208000c8100111200014440005104)]),
  (14034845960603, [(11,0x201c0040468020018208006040201408000d01000922000248104011200044440101108)]),
  (93188460665763, [(3,0x101a001005008005120)]),
  (1390155957028, [(11,0x101a0000860080094200025040401408001488080121010048200051208004440401108)]),
  (49002947583403, [(5,0x8019002006008081408000c811001110)]),
  (36961028973364, [(10,0x270000098200026008081410020501010120808048101011200104422001104)]),
  (20965248486837, [(8,0x1006080201810008600800350000150208012102004822001104)]),
  (20738297348671, [(4,0xe4000114100804880401208)]),
  (77726559095, [(3,0x219001005040005204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 4288]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 4288] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_4288


namespace E19OutsideThreePart52_770_2060_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (10799196155014, [(8,0x100604010148001050800094020804a00041240000c880101208)]),
  (79891648748296, [(7,0x101820002600880144000250200032804004840011208)]),
  (21862092046604, [(8,0x106200021802800508080140804050081012800804900201208)]),
  (62717612907406, [(11,0x118804006102001820800604200180280052000054100015020041280000c880081208)]),
  (12328213184658, [(12,0x4610084181020060084014800205080003410100500820128040049000412200844840041208)]),
  (20650299820950, [(6,0x420608020148002050088012800044900801210)]),
  (101298996928793, [(6,0x40604002144001050200052800804900801220)]),
  (72881858960291, [(4,0x20062004014201005020005210)]),
  (71793210131236, [(5,0x21802000d1004014080014880801210)]),
  (79966298047280, [(6,0x20062000414400205040041240000c880201210)]),
  (94287689426097, [(7,0x5880080610000582000450220014020104840101208)]),
  (98522942710836, [(3,0x98200205200101208)]),
  (81557681937206, [(3,0x418804005008005220)]),
  (38330483388991, [(4,0xe0800114104005020041240)]),
  (26681279615962, [(4,0x20062001018100085100041208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_4356


namespace E19OutsideThreePart52_770_2060_4612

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_4612


namespace E19OutsideThreePart52_770_2060_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_5122


namespace E19OutsideThreePart52_770_2060_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_5124


namespace E19OutsideThreePart52_770_2060_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_5248


namespace E19OutsideThreePart52_770_2060_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_6208


namespace E19OutsideThreePart52_770_2060_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2060, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2060, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2060_7168


namespace E19OutsideThreePart52_770_2116_2320

private def tables : List (Nat × List (Nat × Nat)) := [
  (55129414966272, [(22,0x10070008018802006080809808200e008101500020520040142010050404014020204a00241240080484020120444044210010900014210008c20000b020040a801002880100a08)]),
  (50398853342342, [(22,0xe80000980200854000214800185080021410002500820128001049000032204004840003204001450200110804044102410842004120008c800063020004c020082a00024a20)]),
  (61754010252552, [(21,0x81c00004602000950002052008014400205080081408000ca010012100044821801204002448040110401042400410500044120010c208003020008c021002880400a08)]),
  (6642519890830, [(22,0x407000101a000046200101440001504004128004049000032200404840081208800448010110400842401010500204120200c800803080200c080803009000a801202880400a08)]),
  (85249885318033, [(22,0x2006800005880010602080180204050401114040085008201280080490004120808048110011200104420011104001430001108402041400410480103080024c080043008008a08)]),
  (66348676647830, [(24,0x4007001001880421608020148004050100814022004a000112402014880801210220481008114000144800031080044300081090000c120400c808003082004c088003008004a800042880008a08)]),
  (15772331154072, [(24,0xe801001880400608100180802060080054800805080021404008500800324020048400032080044500011120100430020108410041406010480403200002c08000b008080a800042880800a08)]),
  (30563056687385, [(23,0x801c008006200003802008540004148001050800414080014a0020124020048800052100014810081120200442100110420043020010904004210020c801003080400c080082a00200a08)]),
  (99044715141666, [(25,0x3c00800680200182080260200418020805400003480000d10000342001050100034021104a00041220080448024110808044101010c004042400410500023200400c080603008012a80000a880080a08)]),
  (68449568607012, [(22,0x270000118080186008021500000d10000940800250080052202004840401208040481000512010044200210c0808424002108420841404210480013200402c200022a00400a20)]),
  (21579166356915, [(20,0x206800401880000e02200150080052000094408005082001410000c82008120408044100090c000842110010500024120020c200043020080c02000aa00010a20)]),
  (77007380026679, [(17,0x801a000206200005808100600900140800950110014020804a0000922000445000810c08014240100c800403080080c02000aa00400a20)]),
  (81488484912057, [(7,0x9c00200520040124010048800031040044140040a20)]),
  (85615921644095, [(21,0x201a000806200003820000e02020150000450410014080804a000412400804880201210008450002110400243000090900104120040c200043020004a800802880840a08)]),
  (45746510472132, [(6,0xd02000340400848802010848004142000c02)]),
  (1841258202700, [(11,0x401c0080068000098081005020009240400481020114008044800210900024210800c02)]),
  (71831194288461, [(11,0x20018804006008201420200504080140802045000030c0000c2400810501003200010c02)]),
  (85365848091870, [(8,0x8006080003500400482008114000144120010840203080080c08)]),
  (79840457898093, [(15,0x1001a000806200011820002602004144080050408014080084840081208002481008110808042400090500043200040c02)]),
  (99630559513455, [(5,0x982000450401012040204140400c80)]),
  (92741578394356, [(3,0x4018202005020004c80)]),
  (31188983887221, [(3,0x54100104820081140)]),
  (18403196707324, [(3,0x81c00000c820021140)]),
  (63403277694216, [(3,0x801440000c210400a08)]),
  (1830621132040, [(4,0x4060808014400205020003084)]),
  (50381614810246, [(3,0x32080014501001090)]),
  (50398794679430, [(3,0x21404000c821001090)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 2320]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 2320] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_2320


namespace E19OutsideThreePart52_770_2116_2688

private def tables : List (Nat × List (Nat × Nat)) := [
  (46332927677440, [(19,0x401c0004064008018202006020803802100540008148010050804014101005008201240004484020120400244200810900014210280d000803040002c08)]),
  (91811866487045, [(17,0x10018101006008081480080508020141008050080212400104880041208001450080110400841400210480103400002c201003040040c08)]),
  (103707928702086, [(19,0x21c00111640040181001050800294020104900003220000c810005140400444200110801042402010844004140801048000b400008c100043020004c02)]),
  (103399543135118, [(19,0x5c00040604040180200152001014400015040101240000c8801012100204822001120008444010110400842401010500204120200d000403040800c02)]),
  (2599199312528, [(21,0x1001c00010640080180802060098014808005081001410401502100140400848801012100104502001120010444004110400243004010900404140004d000023020100c02)]),
  (18027458399126, [(25,0x101c00400640108182040060410018084006008201480000d020101404020500801124000148800032080204810481140100448000910400443000810900804210200d008003082000c108803020200c02)]),
  (30459977472281, [(16,0x206080003802008540004148001050800414080804900801220001481012111000444208010c04004210400d000083040020c02)]),
  (39651151256863, [(23,0x1001c008006402001820000e0220018020105400401410200501100124000148804012104004821001120000c4200110c0040424000908440041410010480043081000c104003021400c02)]),
  (72984652233505, [(18,0x2640008181020052000414200205040021402000c8800812100484820021110040442020110420042100810500404122000c208003020800c02)]),
  (84942122404771, [(13,0x41810002602200180210054004014201005020003240002482000511000144210010c04003080002c02)]),
  (24469103495972, [(23,0x8190000460400118080086008021500000d10000940800250080052200404840401208040481000512010044200210c0008424002108420841404210480013400002c201003040100c08)]),
  (3986980312499, [(17,0x4018204006040401808001600a00148000251010012100204810801110080441002108400241400090480023400020c200083020080c02)]),
  (38556831601461, [(14,0x10060800035004005040005408000d0100034022004900801210200482010120402044400090c02003040004c02)]),
  (62968837997117, [(4,0x450800412080024240081048)]),
  (106816057228094, [(12,0x206400201808000d100003410000d008009208040450008111008044200051040104210800c02)]),
  (1766078915524, [(3,0x34048004141000c10)]),
  (37032072742348, [(6,0x100501020112008044208010480013400004c08)]),
  (10259032916301, [(8,0x800608080144020050420012040204500401108000c240200d00)]),
  (89174292907216, [(8,0x206040021410008501000920800148102011200104420401050)]),
  (106847463285714, [(16,0x464000218202006020101440004504010140402050082012100044820201204000c482001110000c410020d000803080010c10)]),
  (15776791371091, [(10,0x86080003408000d00a001210010450080110400442400110500104120040c20)]),
  (88801542247258, [(8,0x26080021440010482001110480042400810500043080400c10)]),
  (22406912428765, [(4,0x25100081220000c412000c20)]),
  (23690134236382, [(5,0x11810000d4000112100204502001084)]),
  (91983717669858, [(3,0x1012100044500002c10)]),
  (88836499740903, [(5,0x40181008050400094048004810081048)]),
  (48638494629237, [(3,0x4014400104420002c20)]),
  (103699338943622, [(3,0x214044004440801048)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 2688]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 2688] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_2688


namespace E19OutsideThreePart52_770_2116_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (55128743877632, [(17,0x201a0020062008018202006020003802100508040141010050080812800804900201210080481004114000444401011080204240005084)]),
  (11778355691649, [(19,0x10182004060420018088006008081480000d020009404001490001122000148400052042004500021120400444000310820043010010900024210003048)]),
  (20599209996803, [(17,0x388000860402018020105200801440010508004141001050084012801004880081208800450100112080044220011042004240009048)]),
  (72228759520388, [(16,0x262000818201006040801808000d1000114100045022011402004488040121040048101011202004420041104000c300801048)]),
  (47831392987397, [(17,0x9a0002062004018020205200201420080504000340408050080412800084900041220010482000514080044810011100084140021048)]),
  (4751346904198, [(14,0x1006800041880100604004142080050200094020104900003220400484000320400145010411100104240801048)]),
  (35365731185928, [(15,0x10182002052008014400205080081408000ca010012100044821801204002448000911010044100410900104140011048)]),
  (77011230512014, [(16,0x4068000118802006080101810040510000541002050200412800404900003220020482080112000844401011040084240101050)]),
  (77000262370198, [(17,0x1001a0040062000058204006041001808400600810140402050080112402004880801210000c42000910400443000810900024210003048)]),
  (15791759169560, [(15,0x10018804006080101808020600a20142004050200214040085008801210000c81001112010043002010842004140401048)]),
  (50856845757220, [(22,0x4068000058200086008021480000d10000940800850100094020404a00021220040484040120804048100211400014480021110108442002110400843000210900084210821050)]),
  (32822748054700, [(13,0x8181000a602002180200251000034080025010041280010490004122080044800091044004240101084)]),
  (79327537926830, [(10,0x20062000818102006021001480008508000928000248801011081004210005050)]),
  (21577962425779, [(12,0x206800021880000e0200214808005080401208200444000310808044100090c00084211001050)]),
  (88707231158708, [(8,0x2050400054020404820101120000c4400210c00804210041048)]),
  (21613292673976, [(7,0x11802200520080142000449000112200804410041050)]),
  (81488484912057, [(3,0x1018100085080401240)]),
  (38698880818506, [(7,0x801a00004600900144040050408012401004440003104)]),
  (59791398187723, [(7,0x201810001600880141004048200111400044300021084)]),
  (83243943742808, [(10,0x2060400818080085100021420000d01100120800244420010c00014240003084)]),
  (88293862116327, [(5,0x41a0008050400412204004300011084)]),
  (24343921449068, [(3,0x10018080405040009220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_3328


namespace E19OutsideThreePart52_770_2116_4176

private def tables : List (Nat × List (Nat × Nat)) := [
  (39035299965189, [(11,0x9a004006200401802020520020142040050102014020104a000412200104821001120)]),
  (99927417618700, [(12,0x8680000b90000860200218022205402001420000d02020128008048202012040024410081084)]),
  (68215171046286, [(10,0x462010018200085080041280000c88008120880044810211080084410021084)]),
  (55701990574993, [(13,0x801a00400640040182000260084014200045010005280100488000920808048104011208004420011084)]),
  (44126511583252, [(11,0x2001c0040068008018808006022005802001540002140804050110012200014820201120)]),
  (39246933692951, [(12,0x1068000119000126200041820002602000942000450201014020014811001108000c410401084)]),
  (94956495706776, [(13,0x5880400608100180810060080054800085010021402000c880003208000c8100111201004420201084)]),
  (42061289540388, [(14,0x27000101a00000e0800118082005200009408002d008101280001488040120804048100051201004420801104)]),
  (21579166258611, [(6,0x206800003808001600a001480000c820201104)]),
  (29162198833727, [(10,0xf000003808200600a0014040804a0060122001048210011080084410201084)]),
  (107319195182020, [(8,0x16400003500000d20000340800848802012040084480201084)]),
  (54241198915917, [(6,0x200700080148008048804011201004410021084)]),
  (68324359821420, [(9,0x81900008620002182040054004014020204a000092200104810041084)]),
  (55650086144879, [(4,0x462000098208005400101208)]),
  (18235504612084, [(4,0x10064000814022004a01001208)]),
  (99508439487109, [(3,0x98200205200021104)]),
  (39246908592791, [(3,0x2018020405201001108)]),
  (100744003458483, [(3,0x99008005200003208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4176] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4176


namespace E19OutsideThreePart52_770_2116_4240

private def tables : List (Nat × List (Nat × Nat)) := [
  (55129414966272, [(11,0x401c002046080801808000e008101500004510040142010050080412400804810111108)]),
  (50398853342342, [(10,0x807000003a0000164000214204005020009402000c8800032040014502201108)]),
  (41826850034574, [(9,0x101c0004068000418020505100101240000c8800c12082004480101104)]),
  (48127342258191, [(14,0x1006082001808001600900150008051004014080095011001402001490200120800848100811208004420081104)]),
  (57552633662358, [(15,0x101c00400608100180800851002014200805020101404080500801124000148800212082004810021120000c420009104)]),
  (15791658506904, [(9,0x100182020060202014200085010021402000c880003208000c810011140)]),
  (42067731976996, [(7,0x101a00000d10000942000250200051201004420801104)]),
  (44069185195301, [(6,0x16400201440002d0800814042004900003208)]),
  (53438894853034, [(5,0x10190010050200054028004900401208)]),
  (19915833756601, [(8,0x4006401801802040510040124010048802012042004420003104)]),
  (10562171937732, [(5,0x81802000d400003408000d010021220)]),
  (6980186052808, [(9,0x11a000016400011820400502004140404050080112200204500201120)]),
  (1464640782669, [(4,0x40060082014200084820401104)]),
  (65664158079714, [(8,0x1206008081420400502004140400149000032200204820011140)]),
  (84296420841958, [(3,0x2018020014810801140)]),
  (82038373469039, [(3,0x58088005401001220)]),
  (41076080348286, [(3,0x11c000204820201140)]),
  (99107196771584, [(3,0x801a001005008101104)]),
  (103175352910982, [(3,0x3a000085010201108)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4240] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4240


namespace E19OutsideThreePart52_770_2116_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (19945084818432, [(11,0x8018802006080003802020520040142010050404014020204a000412400804840201204)]),
  (111971504497798, [(8,0x100604002148000850800054020804a00041240000c880003204)]),
  (29968629473557, [(4,0x86200081410000d008005220)]),
  (4707314109334, [(10,0x4006200081820100604100180208052001014042004a000112400014880801210)]),
  (30391257995545, [(3,0x38020085040801220)]),
  (99199418434208, [(6,0x20262008018200106040081440000c880009204)]),
  (86041754651428, [(7,0x1181000860080034400404a000052200404840101204)]),
  (110202867823664, [(4,0x20062000058200105100201210)]),
  (48091311459810, [(3,0x38204005100005280)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4360


namespace E19OutsideThreePart52_770_2116_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (37709069554688, [(11,0x8018802006020003802020520040141004050210014020204a000412400804840201204)]),
  (12670643218693, [(4,0x10060080814800805040041208)]),
  (112195636157326, [(5,0x1188004051000054102004840081208)]),
  (107947093527952, [(7,0x41880200602008180240051010414040084a00101210)]),
  (33383903270936, [(6,0x162010018080085010021402000c902001208)]),
  (83853834230427, [(7,0x2001810040602001144008050200034040014a00009204)]),
  (14573377735587, [(3,0x418101005200003208)]),
  (15673010473764, [(8,0x46040021802000d10008140400250081012801004820101204)]),
  (17612194976805, [(6,0x80604000580202052000054080205010801240)]),
  (62235298445354, [(5,0x80181002052000054020204901001204)]),
  (88589216076532, [(3,0x4018800025100011204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4384


namespace E19OutsideThreePart52_770_2116_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (12647004121349, [(10,0x86080401802028520020142008050402014020104a000412200084840061208)]),
  (15214439310470, [(10,0x2006080401810008520002142000850400094020804a000032204004840003204)]),
  (111660854072206, [(4,0x460200054100104a00003220)]),
  (46534562549136, [(12,0x262008018080226008801480800508100141000150210014040084a000212200404840009204)]),
  (57483936205718, [(9,0x1001820100604100180808052001114040044a000052202004840801204)]),
  (36506685807255, [(4,0xe0801014080024840005204)]),
  (33383844551320, [(11,0x5880400608100180810060082014200085010021402000c880801210000c820003204)]),
  (74371748272409, [(3,0x218800105020005204)]),
  (26464179742007, [(6,0x20060400058084005021001402000ca00201220)]),
  (29021164424121, [(3,0x1018102005200401208)]),
  (38334774166079, [(8,0xe080201810800508100140880050120014020804a00041208)]),
  (30479785990882, [(3,0x4018800405040801208)]),
  (6751708665964, [(3,0x218800405040041204)]),
  (29571044035055, [(3,0x98108005020101204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4416


namespace E19OutsideThreePart52_770_2116_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4624


namespace E19OutsideThreePart52_770_2116_4672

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_4672


namespace E19OutsideThreePart52_770_2116_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_5124


namespace E19OutsideThreePart52_770_2116_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_5136


namespace E19OutsideThreePart52_770_2116_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_6176


namespace E19OutsideThreePart52_770_2116_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2116, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2116, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2116_7168


namespace E19OutsideThreePart52_770_2120_2320

private def tables : List (Nat × List (Nat × Nat)) := [
  (57878194035712, [(20,0x200620082182000160108018020405400081480100508040141010050080812800104900201210400481010110840042400050840083200008c200502a00004a20)]),
  (48052640950787, [(20,0xf000401a00000e20004148001251000414201004a004012201004820009140400448200110880044108010900023080408c04004300a008a808002882000a04)]),
  (45444591790598, [(25,0x3a001006008021500008510004142000850400214040025008201280010490000322040048400032040014502001108040441100109008042110010500043080200c040053008010a800012881020a04)]),
  (49052958050951, [(24,0x87002001820800e01010180210054006014201005040021280010490100122040048400212080084810201120208442002110400142400210840483200002c200883010080a800202880100a04)]),
  (1144961753998, [(21,0x101a00004620001180404051000054100104a00101240000c8801012100204822001140800448010110400842401010508803200200c202003010200c021202880200a04)]),
  (48129464380175, [(27,0x1001c00000e080003804000e009001500080510100142040050410014080095011001402001490010121080048201212040204500805120800442008110410042402010502083200200c208003008020a801002880080a04)]),
  (46025748596882, [(19,0x401c0008068008018042006008401480100502004140480050080412800804900041220010482001112000144110010508003202000a80000a880008a04)]),
  (9175261405848, [(20,0x40062010018200206008005480080508002140400850082012402004840201208180450001112008044204010c008042104010500403200080a802042880040a04)]),
  (70703846209817, [(20,0x2007002001880008540004148001050800414080014a0000524020048800052100014820005204020448001110808043001010500483200400c202003010020a80)]),
  (58530548292382, [(15,0x401a00004620200182000254000094204005021001280100488040120440045008010900403200020c20000b008004a04)]),
  (82884551850273, [(20,0x107000005a00008620000382020052000414200205040021402000c880081210001482000914004044202011042804210004c208003010800c020802a00002a04)]),
  (82193463954212, [(20,0x2700200188008060100218020085400003440002502000940200148801012101004820005120800430002109080042108010500013200002c200013010008a80)]),
  (47991500180134, [(17,0x5c0000168000058800016080021804000d20002144010050100034020104900081220020448080110810842120010505003200c00c02)]),
  (22802703418409, [(17,0x81c004006801001804400600809142000150080112200804841001204004448002110800844101010c04003080004c040043008004a04)]),
  (59555123859892, [(16,0x26200009820080601008148001050201014040205008003210100481010114040044102010840103080004c04000b008010a04)]),
  (14098971496631, [(5,0x201a0020060810014088004140100c04)]),
  (83966658396735, [(15,0x3820000e00820150000450410014080804a0020122000845000211040024300040c200083010010c020012a00004a04)]),
  (27089172700100, [(10,0x1006800003408000d01040128000449000112080804210800c800103010200a20)]),
  (21312933246154, [(8,0x80680080188040050210014040204a00021140000c480004a20)]),
  (70731683709261, [(14,0x200700001180440060088014102005020011404080488200120410044220011040204300400c800143008004a20)]),
  (44945235357007, [(11,0x2188008060800034408005040041208002481001112004044100210c00043010080a20)]),
  (79519192587472, [(9,0x41c000406200011820008501010128001049002011042004210020a20)]),
  (75686856463322, [(8,0x400680000340820050100412088004300800c800043080010c02)]),
  (11352438188127, [(6,0x20600800350020052000410c00403010008a20)]),
  (13439518755042, [(3,0x41a0004050400810c0)]),
  (6158272467172, [(3,0x401a0004054000110c0)]),
  (48420553048953, [(3,0x8018804004410401050)]),
  (109439275513981, [(3,0x118200025100101280)]),
  (45390921771526, [(3,0x4018200804a01001050)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 2320]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 2320] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_2320


namespace E19OutsideThreePart52_770_2120_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (81517293018112, [(20,0x200700010190020062008018200016010801802100540008148010050204014020204a00041240400481001111004044200810c040042400050840a03400008c20)]),
  (57544050813057, [(24,0x8006400041880040608000980410060080815000205200081408022501008140200149000112200014810021120000c4200410c040042400090844004140004d000023200008c201013010008c02)]),
  (31888878604933, [(19,0x201c0000262000098201006008201480080508020141000450202014020084900801204001450100111002043000810900084140002c200103010100c02)]),
  (36648498921990, [(21,0x459001006008021500008510004142000850100094020804a00041240000c880003208001450100111080044210010900904211001050000b400010c200803010014c02)]),
  (99747473434889, [(22,0x2700080190010060800218022005080801410200502080140420050080412800104880801208200481000314008044208010c080042420010502003402000c808003012400c02)]),
  (57046463512844, [(17,0x990000860088815008005080201280000c900201208080481100111000244100030c04004240081084000c140600c800803010004c02)]),
  (3406468728845, [(20,0x4007000005880040608024180440060080814800205080081410020500820128000249001012200104810601120100444040110820042400410840403400040c20)]),
  (62717612909454, [(18,0x8006400011880004601040180204051000054100104a000032200204822001140800448002111004044100210900803402000c801003010800c02)]),
  (109687108549391, [(22,0x4007000081900000e080003804000e0090015000805101001420400504100140800850110014020404a000052400084810081140001444200110802044104010900083200200c20)]),
  (45853119402130, [(10,0x100520004140410050082012800804900011120000c4400051048003200080c04)]),
  (22008503274390, [(13,0x1001c0040060100034082004a00011240001488008114010044804011100044302000d00000b202000c02)]),
  (70600741828889, [(19,0x801c0080062000818200085400041480010508004140800149008012200014820021110004442100110420043010010840404140400d000083200880c04)]),
  (111105192639262, [(10,0x460100095000025080009410400502100122004048200811040083080002c02)]),
  (20090327143331, [(8,0x406010801480100508040140400144400051084004300002c02)]),
  (101967501296681, [(15,0x988002052000814100015008011220004448002110800844101010c000242101010500803400800c800013010010c02)]),
  (63652761378223, [(9,0x418800206080101404008482040112010044401010848004142000c20)]),
  (6206555577393, [(6,0x1620080144080050081012081003200100c20)]),
  (77073876034612, [(14,0x27000801820002600808148002050402014040205008101208040450100112040044100210c02003400002c02)]),
  (55330523320503, [(9,0x801804400520000540440050080412088004140100c800403080040c02)]),
  (98754477432898, [(14,0xf000101900010620010182001052000814040104a00401220100482002114008044800410840084142000c80)]),
  (28804894823747, [(8,0x26200401820004510000922004048200031040403010100c02)]),
  (110241770418246, [(14,0x10620000582040060101034402005040081208400c81010114002044201010c04004210004d004003080100c02)]),
  (102056045291854, [(3,0x214400104480401084)]),
  (80129067953359, [(3,0x2018208005041000d00)]),
  (75667621286874, [(8,0x406010003480008510020114000244820010842003200800c20)]),
  (36610580686432, [(8,0x206202001440400481004110400843020010501003080040c04)]),
  (100850694933218, [(4,0x1064001014100204300081084)]),
  (85399018461670, [(10,0x1608004180480051020014204004a00005204000c4800111040204140804d00)]),
  (98975587786101, [(6,0x8052004014084004500041104000c210002c20)]),
  (79965110635004, [(3,0x81c004004880011104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_2576


namespace E19OutsideThreePart52_770_2120_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (81517291509888, [(23,0x801c000406400801880004604000580420060084015000205200401440100504040140810050080812800104900005204004444010110802042400810840a03400200c800013040200c02)]),
  (107563708867075, [(17,0x3c00000e2000058040105400041480202510004141001050100414021004a00081208800450100112080044208010900023400400c04)]),
  (40134811587205, [(17,0x201c0000262008018040a0520020142008050402014080805008801240200482080120400145010011100084140080d000103010100c02)]),
  (11348951968902, [(19,0x441900100604040180401050800294020804a000412404004840003204001450100111080044210410900804211001050000b400008c100803010010c02)]),
  (56734507158151, [(21,0x21c000016040003804100540040144018050804014080024a0004124040048400212080084810201120008442082110400142400210840104140020d000083200220c04)]),
  (82163845831432, [(18,0x20700020180400254008014400405080081404000ca000412100044820801204002448000911000444204011040083400004c100403010008c02)]),
  (91681080312076, [(21,0x9900400604010180400860088815008005080201280080490008121008048202012044004440009104000c30100109002042110010500803200008c104803010004c02)]),
  (53921519887246, [(20,0x80064000118800406040011804100600810144000150400412800404900101210800450200112004044100210900404140200d008003200100c103003010800c02)]),
  (82764106017167, [(20,0xe0100038020805101001420400504100140800950110014020404a001052408004820021204020448000511080044200811040104240020c800803042000c02)]),
  (19466985820306, [(18,0x2006400003810100520040140801050104014020804a0100124008048400412080804810011120000c4400051040013401000c800013040080c04)]),
  (31164304526230, [(14,0x4007001001810002601004180208052000814020024810081140000c4200110c00804212000d000103040080c02)]),
  (39255523072663, [(19,0x3900002601020180200250810014080405008401280002484000520800a4500003110000c42000310400843000110901004210004c800203040002c02)]),
  (32284332941976, [(18,0x401620000980400152000214200085010021402000c900801210000c820003204080450020110810043002010840013400100c80000b04000cc02)]),
  (14657410173726, [(11,0x2190000460400118020025080009410400502010120840045000050500803400100c04)]),
  (74101878242465, [(13,0x41c0000862000414200085008005208002450000912004044202011040804210100c100023010800c02)]),
  (81643592240035, [(10,0x1060401018041005200401408002482000512000144210010c02003010002c02)]),
  (61661421568677, [(15,0x81c0000164000418100805100081408020501000328000848400112082004500005120000c2420010840104140020d00)]),
  (49190674859049, [(14,0x2620008148001050200854020804841001204004448002110404043000090840803400800c800803040004c04)]),
  (2080110419375, [(10,0x1062000418020045400101404400484040112010044402011080404211000c04)]),
  (65270933332275, [(9,0x8019001006200005802800520000320808044100090504003010800c02)]),
  (35380887331252, [(15,0x9c000026010009802020520008141004050100032100404820401204000c44100110800843002010842003400004c04)]),
  (64944439701557, [(9,0x3c004006040401802000d04000340402044800090c02003200800c02)]),
  (81718802387127, [(14,0x400700008188020060410015004005200041408001501100140200444800111088004140100c800803040040c02)]),
  (18521134578872, [(6,0x400620001180200449002011080804410041050)]),
  (64416616816833, [(3,0x21c0008044110010c0)]),
  (57465217560646, [(6,0x106008801410000d0101011400084481001084)]),
  (92031141628104, [(6,0x1640100140404050080091040044140008c02)]),
  (14956306150602, [(8,0x20060090014804005041001404000c4808011040204300401050)]),
  (80129605872975, [(3,0x20190080050400210c0)]),
  (44773435592162, [(3,0x2190001050100110c0)]),
  (62452381485564, [(3,0x818800405100011104)]),
  (81517341872256, [(4,0x20062008018021005100201210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_2592


namespace E19OutsideThreePart52_770_2120_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (72721600912384, [(18,0x200620080182000160108018020405400081480100510040142010050200054041005008081280010490100120400444401011080204240005084)]),
  (4950439629445, [(10,0x268000098800026080081480080508020140808050080051404004441001050)]),
  (21862091424012, [(14,0x8680002180222054020014200804a0020124008048202012044004440009104000c3010010900204211001050)]),
  (3407139807245, [(20,0x100640000588004060802018044006008081480080510008142000850200814020804a000092400404880601120100444040110810044108010900104210201050)]),
  (62717612909454, [(17,0x3a008006400011880200608001180440051008014200104a00003220000c840081208800450200112000844401011040084241001050)]),
  (76167036250895, [(18,0x406800003820000e0100038020205400801420400502002540440050081012801004842001208008481008114000144420011080204410041090)]),
  (48756490570646, [(14,0x10064010018804206081001804080520008140200148808812040204500401110000c4200110c00204240201084)]),
  (9175263552152, [(13,0x1001880400608020142000850200814022004840201208100450001112008044204010c00804210401050)]),
  (39962727520796, [(16,0x1006080009804000e008081480002510008142000450200814040205008209220080484004111000244200211040404300009090)]),
  (21805729624349, [(12,0x20608000380280050201014021004880009204002450001112000444210010c00014211001050)]),
  (79308268084386, [(17,0x200190004062020018204106008201500000d20000342001050100034020104880009208100481020112008044101010c00084240041050)]),
  (2478755072931, [(8,0x4068001018040105400401480100502000320800144810010c0)]),
  (83066350510758, [(18,0x10680002190000160800058044006008003480088510000342020050200034020084a00061210008482008112004044408011081004212001050)]),
  (75578953827369, [(11,0x1001a0000262010018040085400081480001500900121000844101010c00024210101050)]),
  (63343523734959, [(14,0x106200081820000e00840150000450800114040084880021210008482200114010044802011080404212001050)]),
  (75671622652087, [(8,0x16800801804400540002140400149000092200044482001050)]),
  (36663076109496, [(5,0x390000450100412400404840041050)]),
  (98564172880836, [(4,0xd0100812800044480005050)]),
  (32837470495945, [(5,0x101a0000164000112080024502001084)]),
  (89784971467733, [(3,0x3a0002044210010c0)]),
  (70389114407383, [(5,0x5a000106401001404004484000d0c0)]),
  (31629081910234, [(3,0x214402004810009120)]),
  (70808375071453, [(4,0x164000034040044a00081220)]),
  (109974130953110, [(3,0x401900000d0200110c0)]),
  (4951244935813, [(3,0x814800044820005140)]),
  (110329141562262, [(4,0x1060082014802004840081140)]),
  (3422172192781, [(4,0x10064002014400085020009204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_3088


namespace E19OutsideThreePart52_770_2120_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (72721601142016, [(15,0x118100016010101500020520040144010050400094081005008081280010490100120400444401011080204240005084)]),
  (13427488632065, [(19,0x200190001062001018100026010081480000d0200094040014a0000524000448810012100014810801140008448000310801043010010900024210801050)]),
  (4950439498373, [(12,0x2680000988002052008014400805040201408200501020140200849000051404004440021050)]),
  (2308682631815, [(18,0x160420018040406008421500008520040144010050200214040084a000412404084881001210008481022112020844100050900084210041050)]),
  (38060835747080, [(8,0x806010009500020520080144040048200091200024440401104)]),
  (62717612909070, [(15,0x20019000046200011804001504004128004049000032200204822001140800448002111004044101010c00404240101050)]),
  (67370943228687, [(19,0x401810000e0100038024005400201440400504100140800950110014020404a001052401004842001208008481008114000144420011080204410041090)]),
  (110329141726102, [(13,0x1001880400604100180401060082014800025010081402001488088120402045000031080044300201084)]),
  (14692146897560, [(16,0x400620000980408054002014400085010021402000c9000032202004840003208000c81060114000444804010c00014240201084)]),
  (12703888617757, [(19,0x801a00202640004981020060108018020025400009440042504200140804050084012200024810009140004448000911000444210010c00014210009050)]),
  (40895499078814, [(3,0x814044004880005110)]),
  (99235778284451, [(7,0x3a001005200201404001448000511000144210010c0)]),
  (79233609177765, [(10,0x164000418100805100041410020501002121000448200051208004210041050)]),
  (49191748469801, [(14,0x806800009880400604008148000150080112200804840041208004448002110800844101010c01004240101050)]),
  (105715009290926, [(11,0x1001a0010062001015004005200003410002482000514040044200810901004210005050)]),
  (63343659722159, [(10,0x1062000038028005100021220008482010120410044804011100804420101084)]),
  (38643124835379, [(10,0x2006400401880001600a001480002510000320802048102011040024300009050)]),
  (50769751482804, [(7,0x58020205200081410000c84000311040044100210c0)]),
  (66875529629879, [(7,0x5a00400520100140800850100092200014442001090)]),
  (63051355503800, [(4,0x40062008014080044900201104)]),
  (72128112310468, [(3,0x1018800015040201204)]),
  (57285286584517, [(5,0x219000015100041402000ca00021120)]),
  (39426516404424, [(10,0x800680000590040050201014020804a020012408004810009104000c240011050)]),
  (41554635433290, [(7,0x201a00004640040141040050082012100804820801104)]),
  (88934350687439, [(6,0x100640000344000248104011100084300801090)]),
  (49830245375184, [(3,0x940808044101010c0)]),
  (45815238532053, [(3,0x3a002005100021090)]),
  (48981069172832, [(3,0x81a008005100041104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_3104


namespace E19OutsideThreePart52_770_2120_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (63922825300992, [(9,0x8058802006080801802101504040140810050080412400014880201210)]),
  (93048766857477, [(7,0x580202052002014200805040003220000c840003208)]),
  (21862091424012, [(7,0x1001810008600a00142004050083012800804900201208)]),
  (62718283977614, [(6,0x4620200182080060080054100104a00081208)]),
  (56925557730063, [(9,0x21880000e080003802080510100142040850080052400484842001208)]),
  (10678945763474, [(6,0x210604040148000450090012400104880041208)]),
  (22299567262614, [(8,0x420608004180208052000814022004a000112402004840801208)]),
  (96911686318361, [(5,0x10181001050200052800014900801220)]),
  (70369366284834, [(4,0x80060800418022005020441280)]),
  (28180127990724, [(3,0x8018800805100401220)]),
  (55131478494430, [(3,0x418100015100201208)]),
  (48981067961952, [(6,0x160800218100806009001440000ca00021220)]),
  (32621520763366, [(3,0x58100085100003220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_4356


namespace E19OutsideThreePart52_770_2120_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_4624


namespace E19OutsideThreePart52_770_2120_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_5122


namespace E19OutsideThreePart52_770_2120_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_5248


namespace E19OutsideThreePart52_770_2120_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_6176


namespace E19OutsideThreePart52_770_2120_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2120, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2120, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2120_7168


namespace E19OutsideThreePart52_770_2192_2624

private def tables : List (Nat × List (Nat × Nat)) := [
  (36609163662592, [(19,0x401c0004064000814801005080401410400500808128008048802012100024821001204008448001111000244200410c00103400200c200803020200c02)]),
  (64373583784451, [(16,0xf002001900020602004150001251000414201004880081208800450100112020044420011088004410008d000203080010c02)]),
  (10536681544836, [(17,0x2001c0002060800418040206008111500000d10200141080050080112201004841001208400481010112001044100030c00023080002c08)]),
  (80816741814917, [(15,0x982000260208018040a052002014200805040201402800488080120400145010011100203400002c200103010100c02)]),
  (52905610922631, [(20,0x10070008019000406008401500100510020142010050404014080084a010012204004840021208008481080112000844200031040083400010c200083020220c04)]),
  (32616947407624, [(14,0x8060100095002005100081404000ca01001220400482040120404044800091101004410020d008003020008c02)]),
  (19388241215756, [(18,0x206080021808020600808150080050808014100804a020812200804820201204800448100111000244100030c00203400200c084803010004c02)]),
  (62167857095566, [(14,0x460104018020405040041280000c880003210020482200114000844401011040803400002c083003010800c02)]),
  (39318362796047, [(20,0x206402001808000e0100058024005400201440400508100141000950110014020014a00401210041482010120402044800051108004420200c202003022000c02)]),
  (50428890942096, [(20,0x20060200818040046008801480400510100142040150210014040084a000212100084820801140800448004111001044100090c00013400002c200023020100c02)]),
  (44017527860113, [(15,0x1001900100608080180204050401114040804a00401220080482001120401044200050c01003400004c081003010010c02)]),
  (106876010121362, [(16,0x4640004182001060208018042006008401480800500820128001048800412100104820005204004442000510400134000c0c04)]),
  (79564290329494, [(18,0x400700108182040060200098040805200101440020500880128000248100811401004480401110000c4200110c00803402200c080043010200c02)]),
  (10824528847512, [(12,0x870010018204006020005480008501002140220048400032081004502000d00000b020002c02)]),
  (107975547238681, [(11,0x8182000854000414080014a00801220001481010111040044108010c01003400880c04)]),
  (4486816924965, [(3,0x118080084840008c04)]),
  (110538706298406, [(5,0x1001802000d2000034020024a00101140)]),
  (56746049217967, [(11,0x801820000e0080114040084881001210200481200114010044402011082003080002c04)]),
  (83812430889776, [(3,0x4014080804880040c02)]),
  (65024913651123, [(3,0x10012100024300020c04)]),
  (33127377152066, [(3,0x10018080205010401220)]),
  (80481941230915, [(4,0xe4020018200025020010c02)]),
  (29288262933444, [(5,0x101804000d0204012200804810800c02)]),
  (49841004724557, [(7,0x200190020050202012208004810401140000c300004c04)]),
  (106499452511571, [(6,0x86080003408000d0080091402004410040d00)]),
  (101924550855380, [(3,0x2018201005400100c02)]),
  (94712640462956, [(3,0x218201005021001210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 2624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 2624] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_2624


namespace E19OutsideThreePart52_770_2192_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (22144066133248, [(13,0x41840040540008148010050404014020204a000412400804880201208400481001111004044200410c0)]),
  (1332785326209, [(13,0x5a008006400081480020504008140800250100052400044880005210001481080114000844808010c0)]),
  (1651904615045, [(10,0x268000218400026020081480080504080140408050080212400014501001110)]),
  (107016707646086, [(18,0xe800041900200610040180810060080215000085200021410010501000940201049000032204004842001208000c81000511080044202010c0)]),
  (32014822855303, [(20,0x86800021900008602002180404060084015000085200401440008502000340410050080212800104901001220400484002120800848102011202084420021104)]),
  (41410391192840, [(15,0x118080806010009500020520080144002050200032804004900101220400482180120400244800091100044420401104)]),
  (70583518806922, [(15,0x11a000086400009808100601040180201052000414100105020009280004488001121000448200211400084420003104)]),
  (32307452510476, [(8,0x868000218080086008201280080482100111000244100030c0)]),
  (35204992541069, [(13,0x4019004006100201804400600808148001050100814020024a0010122000248400092040044500201120)]),
  (72868501366799, [(12,0x8006020003804001600900141000950110014020404a0000524080048200811200014440081104)]),
  (105952569920406, [(9,0x100180840060100814022004a000052200204500401110000c4200110c0)]),
  (13023552103064, [(13,0x3a004006020009804080540010140800850100214022004840003208100450001112000444404010c0)]),
  (38709352335774, [(6,0x4640020180240050200814041004820005110)]),
  (100335289912227, [(4,0x800600840140800144810010c0)]),
  (48447283600677, [(6,0x1640001180808051000112080804810801140)]),
  (101417745482281, [(5,0x5402004488100121000844101010c0)]),
  (33098271034282, [(7,0x201840001520000541002050210012200404440081104)]),
  (91380665689519, [(3,0x38028005100401110)]),
  (1776641950258, [(6,0x8061000094100404a010012081004480021104)]),
  (38643076666419, [(3,0x8019000025100081204)]),
  (48570770166196, [(6,0x406100081410001500800321040044100210c0)]),
  (58347772663861, [(6,0x80061000054080804a0100121002044100090c0)]),
  (92006866295350, [(3,0x2001a000085100005110)]),
  (63027236312503, [(3,0x80180480050400810c0)]),
  (27705653626179, [(3,0x20019002005100201280)]),
  (73268728044484, [(4,0x4461000034080804810011120)]),
  (32248818680141, [(3,0x1018022005022001204)]),
  (51008466658643, [(3,0x401a00000d008801104)]),
  (27161986294136, [(3,0x2001a000025100801104)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_3104


namespace E19OutsideThreePart52_770_2192_4356

private def tables : List (Nat × List (Nat × Nat)) := [
  (89750231974149, [(7,0x580202052002014200805040003220000c840003208)]),
  (40810966188679, [(9,0x38400406008401440080d08040140201049008012204004840803208)]),
  (80926735862536, [(3,0x98022005100003280)]),
  (19388241215756, [(7,0x21808800508080141004050083012800804902001220)]),
  (62168528163726, [(11,0x20018408006080009808800600a00948000251000094100104a00003220000c840081208)]),
  (55276306933775, [(8,0x806102001808001600820144040050800214020404a00401210)]),
  (73312443665808, [(8,0x26100011802200520100141000150200212400084880021210)]),
  (17922995587990, [(6,0x420608100180808052000814022004a00011240)]),
  (73687228225698, [(4,0x80060810018022005020041280)]),
  (75665113664292, [(3,0x11808000d100005220)]),
  (22926818220328, [(4,0x20060820014020014840005208)]),
  (6739098085442, [(3,0x1018200205040201240)]),
  (29279672976324, [(5,0x10184008060800034080804a00401210)]),
  (94988931769683, [(3,0x21820000d020009240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 4356]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 4356] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_4356


namespace E19OutsideThreePart52_770_2192_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_4616


namespace E19OutsideThreePart52_770_2192_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_4624


namespace E19OutsideThreePart52_770_2192_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_5128


namespace E19OutsideThreePart52_770_2192_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_5136


namespace E19OutsideThreePart52_770_2192_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_6176


namespace E19OutsideThreePart52_770_2192_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2192, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2192, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2192_7168


namespace E19OutsideThreePart52_770_2368_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (63819741797376, [(12,0x20620001181020060208018020405400401420100504040140201049002012104004810200c10)]),
  (108663219431939, [(11,0x3880001601004148020251000414200105040401280020482000cc080023010010c02)]),
  (38485528941189, [(14,0x2620000980820060104018020205200201440080508020141008050088012802004810400c100103010100c02)]),
  (52886283569799, [(14,0x8006010101802100540040144008050804014080024a0004124040048400212080084810020c800043020060c04)]),
  (3067574508168, [(14,0x80601008150002052008014400205020081404020500900124001048400112082004810400c808003020008c02)]),
  (99300796836105, [(16,0x2062008018100406020101802200508080141020050208014040104a000412400104842000c802003040800c08a003012000c02)]),
  (59245487390988, [(11,0x218080086008081500200508020128008048202012040803200008c100803010004c02)]),
  (56651239631247, [(19,0x418801006040003808000e0100058024005400201440400508100141000150110014020404a0020524010048420012080404810200c103003022000c02)]),
  (22213614782610, [(17,0x38102006010801802100540040148010051004814201005040041404800500820128040049000412084003200004c100203010010c02)]),
  (30064784262038, [(7,0x1001810400602020148020048400092048003040004c08)]),
  (29844885865112, [(10,0x40060210018020015200021440008501000324020048400032080403200002c10)]),
  (83236535613721, [(3,0x38020105201000c08)]),
  (45360361300772, [(11,0x20018800046040011808008540000940800250080212800084840004c800013010002c02)]),
  (47300667872297, [(8,0x26200401810000e01004140804049010012042003200200c10)]),
  (68242907551797, [(3,0x401802000d010800c08)]),
  (85841968391479, [(3,0x414080014a00200c10)]),
  (72176128695236, [(3,0x34080044841000c10)]),
  (12207525508426, [(3,0x10014800804840002c04)]),
  (103391209041231, [(5,0x2018108005040009204000b200010c04)]),
  (67389412906320, [(3,0x818020085020002c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_2592


namespace E19OutsideThreePart52_770_2368_3074

private def tables : List (Nat × List (Nat × Nat)) := [
  (55301205267456, [(12,0x200620080182020060201015004005100401420100504008128001049000212200804841001204)]),
  (29532741970435, [(7,0x3880400608004148000251000414200105040081208)]),
  (64873808007813, [(9,0x98800026080009808000e0100814800805080201410000d010021240)]),
  (12448463596678, [(10,0x11060400418081006010201480010508020128001049000032204004840003204)]),
  (20900298103560, [(8,0xe200201804000d20080144002050100412100044821001204)]),
  (108096889858313, [(11,0x8018100406021001804100508080141020050208014040104a000412400104880041210)]),
  (109427797764239, [(14,0x106200801820000e02000380440054002014402005081001410001501010128000149004012108004820101204)]),
  (111968661965328, [(6,0x40604008180401054000054080084902001220)]),
  (55575283804561, [(9,0x401820004601010148004051001014080804a002012401004880201204)]),
  (110329133089686, [(12,0x400620000582040060400815000805200081440020502080128000449000052202004840801204)]),
  (100826527963799, [(3,0x118108005010005220)]),
  (12493125739160, [(3,0x10018800025010003220)]),
  (10620685058464, [(3,0x218100045010101280)]),
  (90872453663398, [(3,0x58101005010201240)]),
  (66092300903855, [(5,0x100181010054000814200045010021208)]),
  (85886531427257, [(3,0x1018102005200401208)]),
  (71711470465762, [(3,0x1018104005100801208)])]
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
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 3074]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 3074] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_3074


namespace E19OutsideThreePart52_770_2368_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_4616


namespace E19OutsideThreePart52_770_2368_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_5122


namespace E19OutsideThreePart52_770_2368_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_5152


namespace E19OutsideThreePart52_770_2368_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_6160


namespace E19OutsideThreePart52_770_2368_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2368, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2368, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2368_7168


namespace E19OutsideThreePart52_770_2592_3076

private def tables : List (Nat × List (Nat × Nat)) := [
  (70808210506882, [(5,0x20018408006020081500000d040201280)]),
  (77320695597571, [(5,0x2181001054000094400105008401280)]),
  (76769893821574, [(7,0x441900200610040181003050800094020804a00041240)]),
  (38592565299847, [(7,0x101802100540004144008050804014080024a00041240)]),
  (74088894365964, [(9,0x99000106200021808008600808150020050810014100804a00201240)]),
  (54101602095250, [(7,0x801900400610000381010052000414080804a01001240)]),
  (2900200050708, [(3,0x8018800085020003240)]),
  (58498062227737, [(5,0x1180801052000034020014a00201240)]),
  (93188464331683, [(3,0x98084005100041280)]),
  (96865338926511, [(3,0x9880000d00a001240)]),
  (13749348774603, [(3,0x2018028005200011240)]),
  (32851275918543, [(3,0x201900000d100021280)]),
  (12255081220591, [(3,0x98108005400011240)])]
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
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 3076]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 3076] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_3076


namespace E19OutsideThreePart52_770_2592_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_4736


namespace E19OutsideThreePart52_770_2592_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_5128


namespace E19OutsideThreePart52_770_2592_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_5152


namespace E19OutsideThreePart52_770_2592_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_5376


namespace E19OutsideThreePart52_770_2592_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_6160


namespace E19OutsideThreePart52_770_2592_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 2592, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 2592, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_2592_7168


namespace E19OutsideThreePart52_770_3080_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 3080, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 3080, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_3080_5248


namespace E19OutsideThreePart52_770_3080_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 3080, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 3080, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_3080_6176


namespace E19OutsideThreePart52_770_3080_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 3080, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 3080, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_3080_6656


namespace E19OutsideThreePart52_770_3136_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 3136, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 3136, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_3136_6160


namespace E19OutsideThreePart52_770_3136_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 770, 3136, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 770, 3136, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_770_3136_6656

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 770, 2060, 2066], [52, 770, 2060, 2320], [52, 770, 2060, 2688], [52, 770, 2060, 3088], [52, 770, 2060, 3200], [52, 770, 2060, 4114], [52, 770, 2060, 4164], [52, 770, 2060, 4288], [52, 770, 2060, 4356], [52, 770, 2060, 4612], [52, 770, 2060, 5122], [52, 770, 2060, 5124], [52, 770, 2060, 5248], [52, 770, 2060, 6208], [52, 770, 2060, 7168], [52, 770, 2116, 2320], [52, 770, 2116, 2688], [52, 770, 2116, 3328], [52, 770, 2116, 4176], [52, 770, 2116, 4240], [52, 770, 2116, 4360], [52, 770, 2116, 4384], [52, 770, 2116, 4416], [52, 770, 2116, 4624], [52, 770, 2116, 4672], [52, 770, 2116, 5124], [52, 770, 2116, 5136], [52, 770, 2116, 6176], [52, 770, 2116, 7168], [52, 770, 2120, 2320], [52, 770, 2120, 2576], [52, 770, 2120, 2592], [52, 770, 2120, 3088], [52, 770, 2120, 3104], [52, 770, 2120, 4356], [52, 770, 2120, 4624], [52, 770, 2120, 5122], [52, 770, 2120, 5248], [52, 770, 2120, 6176], [52, 770, 2120, 7168], [52, 770, 2192, 2624], [52, 770, 2192, 3104], [52, 770, 2192, 4356], [52, 770, 2192, 4616], [52, 770, 2192, 4624], [52, 770, 2192, 5128], [52, 770, 2192, 5136], [52, 770, 2192, 6176], [52, 770, 2192, 7168], [52, 770, 2368, 2592], [52, 770, 2368, 3074], [52, 770, 2368, 4616], [52, 770, 2368, 5122], [52, 770, 2368, 5152], [52, 770, 2368, 6160], [52, 770, 2368, 7168], [52, 770, 2592, 3076], [52, 770, 2592, 4736], [52, 770, 2592, 5128], [52, 770, 2592, 5152], [52, 770, 2592, 5376], [52, 770, 2592, 6160], [52, 770, 2592, 7168], [52, 770, 3080, 5248], [52, 770, 3080, 6176], [52, 770, 3080, 6656], [52, 770, 3136, 6160], [52, 770, 3136, 6656]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_770_2060_2066.close
  · exact E19OutsideThreePart52_770_2060_2320.close
  · exact E19OutsideThreePart52_770_2060_2688.close
  · exact E19OutsideThreePart52_770_2060_3088.close
  · exact E19OutsideThreePart52_770_2060_3200.close
  · exact E19OutsideThreePart52_770_2060_4114.close
  · exact E19OutsideThreePart52_770_2060_4164.close
  · exact E19OutsideThreePart52_770_2060_4288.close
  · exact E19OutsideThreePart52_770_2060_4356.close
  · exact E19OutsideThreePart52_770_2060_4612.close
  · exact E19OutsideThreePart52_770_2060_5122.close
  · exact E19OutsideThreePart52_770_2060_5124.close
  · exact E19OutsideThreePart52_770_2060_5248.close
  · exact E19OutsideThreePart52_770_2060_6208.close
  · exact E19OutsideThreePart52_770_2060_7168.close
  · exact E19OutsideThreePart52_770_2116_2320.close
  · exact E19OutsideThreePart52_770_2116_2688.close
  · exact E19OutsideThreePart52_770_2116_3328.close
  · exact E19OutsideThreePart52_770_2116_4176.close
  · exact E19OutsideThreePart52_770_2116_4240.close
  · exact E19OutsideThreePart52_770_2116_4360.close
  · exact E19OutsideThreePart52_770_2116_4384.close
  · exact E19OutsideThreePart52_770_2116_4416.close
  · exact E19OutsideThreePart52_770_2116_4624.close
  · exact E19OutsideThreePart52_770_2116_4672.close
  · exact E19OutsideThreePart52_770_2116_5124.close
  · exact E19OutsideThreePart52_770_2116_5136.close
  · exact E19OutsideThreePart52_770_2116_6176.close
  · exact E19OutsideThreePart52_770_2116_7168.close
  · exact E19OutsideThreePart52_770_2120_2320.close
  · exact E19OutsideThreePart52_770_2120_2576.close
  · exact E19OutsideThreePart52_770_2120_2592.close
  · exact E19OutsideThreePart52_770_2120_3088.close
  · exact E19OutsideThreePart52_770_2120_3104.close
  · exact E19OutsideThreePart52_770_2120_4356.close
  · exact E19OutsideThreePart52_770_2120_4624.close
  · exact E19OutsideThreePart52_770_2120_5122.close
  · exact E19OutsideThreePart52_770_2120_5248.close
  · exact E19OutsideThreePart52_770_2120_6176.close
  · exact E19OutsideThreePart52_770_2120_7168.close
  · exact E19OutsideThreePart52_770_2192_2624.close
  · exact E19OutsideThreePart52_770_2192_3104.close
  · exact E19OutsideThreePart52_770_2192_4356.close
  · exact E19OutsideThreePart52_770_2192_4616.close
  · exact E19OutsideThreePart52_770_2192_4624.close
  · exact E19OutsideThreePart52_770_2192_5128.close
  · exact E19OutsideThreePart52_770_2192_5136.close
  · exact E19OutsideThreePart52_770_2192_6176.close
  · exact E19OutsideThreePart52_770_2192_7168.close
  · exact E19OutsideThreePart52_770_2368_2592.close
  · exact E19OutsideThreePart52_770_2368_3074.close
  · exact E19OutsideThreePart52_770_2368_4616.close
  · exact E19OutsideThreePart52_770_2368_5122.close
  · exact E19OutsideThreePart52_770_2368_5152.close
  · exact E19OutsideThreePart52_770_2368_6160.close
  · exact E19OutsideThreePart52_770_2368_7168.close
  · exact E19OutsideThreePart52_770_2592_3076.close
  · exact E19OutsideThreePart52_770_2592_4736.close
  · exact E19OutsideThreePart52_770_2592_5128.close
  · exact E19OutsideThreePart52_770_2592_5152.close
  · exact E19OutsideThreePart52_770_2592_5376.close
  · exact E19OutsideThreePart52_770_2592_6160.close
  · exact E19OutsideThreePart52_770_2592_7168.close
  · exact E19OutsideThreePart52_770_3080_5248.close
  · exact E19OutsideThreePart52_770_3080_6176.close
  · exact E19OutsideThreePart52_770_3080_6656.close
  · exact E19OutsideThreePart52_770_3136_6160.close
  · exact E19OutsideThreePart52_770_3136_6656.close

/-! Erdős 19 degree-five star branch. -/
