import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H1_R1_H3_R1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_772_1312_2066

private def tables : List (Nat × List (Nat × Nat)) := [
  (23242906672128, [(29,0x401c002006200801808200601008148010050400094084005008081280400490100122008048400411400044441101108000c408081090001421004105040041100410428003010100a801002882100a0802024220008c01002210400848)]),
  (17814795461377, [(30,0x207000121900800520008144002050400094040014a020012400044880005210001482080114040044400211082004301001090002421080105020041208010420013200020c400813020004c041082880220a0808024208008840802120040844)]),
  (100616598196739, [(29,0x3c00000e200003820010520000944002050200414021004a0040122002048202012028004502001108a00440880109000442100090500024120080c800803012080a808002902000a20800282004094000624200408c00402210100848)]),
  (89737208454, [(30,0x10068000419000206080401808008520002141001050100094020804a0004124040048400032082004502001108080424020108440041408010480024108008c800023100010c080a03010020a80008288008094000424200088c04002211000844)]),
  (23752152189704, [(25,0x281c00004602020180420051000114080205010003280400490080122040048418012086004808005140200444002110220042100410500043202000a401002880400a0802025000049084002300100884)]),
  (9553160382729, [(31,0x101c0020064004018200406020801410200502080140420050080412800104900041220010484080120820048080031408004440201108000c4088010c080042400050480014112000c800103022000c045002900020a2000825000409080082210040848)]),
  (17675186716811, [(29,0x2001900040620010180400852000114400025020081402000c900005210080482020110880044080090c00084241001084000c141001044000c108200c808003011000a80c002901000a20400a82100094040024210008c04002120050844)]),
  (12238982873356, [(28,0x2068000099000086200021820100602004148008049002012200804840601208080480900111000444080030c0400424008108402041400810480204108400c800803100200c080103010088a403002880080a0810025010008c0)]),
  (45267672486414, [(29,0x3a008006400011880040610001180400150401014080405008003220000c840101208040480a001140008444008110880044080090444004108800c800403100002c080012a00100a401002880400a0808024200028840422122000844)]),
  (81673786767761, [(26,0x2006800801900001620080182000460101014800405040101408004501020128008049000212028004420005090001421008105040041100a10420013020002a800042900100a2000828210009080082120040844)]),
  (29159039744277, [(28,0x8620000984000860200818040405200081410000d020201404000d00800522080048400812081004808009140400444001110842044081010900804211000c804003100800c084023010800a800402880004a080012420080884)]),
  (27865836489622, [(23,0x1001c0020068004019004006201081820400602008140200449000052202004808081140008444000310801044080110c000242100030480803102000c080022a000409080802120200844)]),
  (103542463535383, [(24,0x107000041820010602000980404050200052200024840005202000c440201102008430001109080041100210420203100080c080023010200a800202900002a2002028220008c00202210080848)]),
  (79524736803480, [(28,0xe8010019000016201001820400602000548000850400214080805008003280000c90020122004048200032021004500011102100430080105008041204010448003100004a40004288200094002024220028c0000a210002844)]),
  (112339234017561, [(7,0x980401050200211102004300020c800202a00002940)]),
  (74859310002589, [(24,0x20068008019002006080801808200601110144004050420014081004880011110400430000909000142110010484004108008c800023020002c040102900002a20000a4200028c01002210100848)]),
  (88249242561695, [(23,0x1001c008006402001820000e022001804004510040141020050104012100014808401110004430100105040041200110421003101000c08002aa00400a4000825000208c0000a210400844)]),
  (89827431168801, [(7,0x1001a0000244082010440013022000c040102300002884)]),
  (40171503930148, [(3,0x210441002a00008940)]),
  (112425108053029, [(11,0x10018040205200201440020501008140220049000051022004120200c400013020004844)]),
  (86107866940070, [(16,0x162002018400085100401404000d008021280080490010111008043002010484003200008a2048028200409408002302000884)]),
  (45089056046119, [(5,0x101840000d0400412080402820200940)]),
  (92711805617324, [(6,0x1501000910240043000090440202821000940)]),
  (30011130721715, [(10,0x2068004018800025100201404200444000310804044080090c00083020100940)]),
  (72303674692159, [(7,0x41840400502040128040044208011020023020020c04)]),
  (61960189236425, [(3,0x58400044a00020908)]),
  (26621366272845, [(3,0x818402005040003280)]),
  (65559724174672, [(5,0x818040404a00401048000b100002a08)]),
  (75955483257047, [(3,0x5a000025100100844)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x1000000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(27,0x100)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1000000)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x10000)] []), .inr (ends [(27,0x100)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(29,0x1000000)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x10000)] []), .inr (ends [(29,0x1000000)] []), .inr (ends [(28,0x10000)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inr (ends [(26,0x1)] []), .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2066]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2066] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2066


namespace E19OutsideThreePart52_772_1312_2120

private def tables : List (Nat × List (Nat × Nat)) := [
  (80417578423296, [(23,0x801c00208608080580402052004014104005008081280400490100122008048400411400044440101108000c4090810900014210020c800813040100a8000128800809100202408008890)]),
  (70591353596673, [(28,0x40640004188000260120014800205101001410002501000528080049000112200014840005208200450100111000844200410c04004240009084200414000cc800133040004c040023008440a20008280a0009020022240800884)]),
  (30254301194755, [(23,0x3c001006800003880000e080041480002510004141002050204012801004880481208080480a001108a0044088010900044210080c801003010080a8040028080409105002408040890)]),
  (44737532307721, [(29,0x101c00200640100180400860088014102005020801404200500804128001048800412102004820801202000c502001110080442000310220043020010908004143000c800083042000c044082881000a1040028088009102002408020884)]),
  (65015566696716, [(22,0x206800009900008620002182040060400218020105200201280800488020120800444080030c002042110810500803200008c100903010004c022002880080a100202808004902)]),
  (18879393419790, [(26,0x4068020019000046200011804040600810144000950401014080405008101240000c880101208040480a001140008444008110880044080410902003200100c020012a00400a2004028080029100802408004890)]),
  (66329405401871, [(25,0x1001c00000e080003804000e008025404400500810128000149004012108004820081140001444200110800244080410900083200010c048003008020a801002882000a1001024410009020082240010884)]),
  (26818621294738, [(23,0x401c0020060800418102006010101480100504040140801050120014020804a0020124000848202012020104422000c800013040400a200102840002a0201024402009020022240080884)]),
  (2790087754005, [(26,0x87000021880001608008180400860081014800205040201404100488240121010048204012020024500011108020440810109004042120010500023010100a200022840100a0210024400109020102240080884)]),
  (76244281265046, [(25,0x1001c00400620108182040060410418020805200009404020500880128020449000052200204820081140008444000310801044080110c002042402010840103040010c048003008010a800022880008a10)]),
  (68358066149655, [(23,0x41c0000168000418800106080009804010600810148000148800092100014820005202000c501001108080440801109010042100210500203040008c040802a00004910400240a000890)]),
  (92620125786136, [(20,0x1620100182000152000214040085008801210080482080111000444084010c00804210100c80000b042000c048003008010a02000a4400049028002240020884)]),
  (6786117734553, [(21,0x9a000026200009820040604004148001050200052402004880021110004442000310220043010010840404140020c802003010200c020202a00080a021402408020890)]),
  (66612975939869, [(25,0x9c0020068008019000206080041810200601080180240051001014108005020201404400490001110840043000050840024140080c800023040240c020082880020a020202440200902000a240010884)]),
  (6050083543586, [(26,0x90068020019008006080041802000d20000341001050100034020104a000412201004808081140008444004110808044081010c00084140400c801003010180c020012a00010a1001028080089100202240400884)]),
  (35498463616163, [(11,0x401c00000e8000418100406010201404000c80800511000144210010c00103040800c04)]),
  (294522061861, [(22,0x1640020181040060100814800805100081408000ca0002124000848800112080084808801140001440800309080042100410508003008010a800402880004a108082408010884)]),
  (68515672532134, [(20,0x10680002190000162010018020085100401404000d0080412800104900041220008482004120204044400210908004140400c100103010800c02010240a000884)]),
  (18865859532840, [(15,0x58802046080801802020510200140810050081012080084808003110001442100110200242100030501003040010a10)]),
  (86093064799273, [(16,0x2620100181002051000414080804840041208001480800510244043000090840803040004c040402a00040a200022440010902)]),
  (5352361001646, [(3,0x10018100014500004a02)]),
  (27540676550063, [(5,0x41820000e00a0014404004840009090)]),
  (73929485516977, [(17,0x5900001604000580420051000114088005008401220010484040120800845010010c04004210008c801003040040c02000aa00002a10)]),
  (56399409788339, [(3,0x94400083010010a10)]),
  (19881447171638, [(12,0x1068000418200106008081440004502008140202048400051400043010010a800042408020890)]),
  (70756282258377, [(3,0x1018100085100011280)]),
  (88898461029578, [(6,0x80680001190040050210014020204210002c04)]),
  (28884343135189, [(3,0x3c004004302000a80)]),
  (63637635040105, [(3,0x4019000044901000a10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x1010101000000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(27,0x101010100)] []), .inr (ends [(27,0x101010100)] []), .inr (ends [(28,0x10101010000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x10101010000)] []), .inr (ends [(27,0x101010100)] []), .inr (ends [(28,0x10101010000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x10101010000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(28,0x10101010000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x10101010000)] []), .inr (ends [(29,0x1010101000000)] []), .inr (ends [(28,0x10101010000)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inr (ends [(26,0x1010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2120]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2120] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2120


namespace E19OutsideThreePart52_772_1312_2128

private def tables : List (Nat × List (Nat × Nat)) := [
  (36443555861504, [(20,0x300700000980802052004014104005008081280400490100122008048400411400044441001108000c4080810900014210100a8004028800809080202408400884)]),
  (52999184231169, [(27,0x10190001062000098048005201001410002501000528080049000112200014840005208200450002110810044080410c0002421000cc800813020004c040023008400a801102880208a0800828082409088002408800884)]),
  (47846482520579, [(26,0xf000003880000e08004148000251000814081004a00401240100488040121002048202012028004502001108a0044088010900044210080c80004300a080a808002882000a0844028080089084002408100884)]),
  (17909497733766, [(25,0x3a00011640040188010060804018081006008021480008504004140400250082012800104901001210000c80800514080044210010900804210010c080803010004c020082a00024a200042421000884)]),
  (32548248357640, [(21,0x81c0008060108014400045020081404000ca0100124020048810012106004821801202001450000911000844088010848003020008c028002880400a080012420100884)]),
  (97514090440969, [(29,0x101c0020064004018200406020021802200504080140820050108014020104a0004124001048800412102004820801202000c502001110080442000310220043020010908003200040c088003010400c0200828800409082002408020884)]),
  (62862006014478, [(25,0x3a008006400011880004601000541004050201014040405008003220000c840101208040480a001140008444008110880044080410902003200002c080012a00400a2010028202009080802408002884)]),
  (90751018172693, [(27,0x21c00008620002180802060100218020405200003440020504000340808050104012201004840481208100480800914000444200811020404211000c804003020008c04000a880002a0804028080029080042408080884)]),
  (80642394098582, [(22,0x400700020188042060810018084006008201480020500801124000148808012100204820021110000c4200110c00024212200c080043010800c020022a00010a200042420200902)]),
  (59561973291287, [(20,0x1070000418800106080009804010600810148004051001014080014880005202000c44100110800442404010840023010200a800082820020a020402421000902)]),
  (4659195564056, [(18,0x1620100182040060200214040085008801210100450080111010043000050900804210100c808003012000c022002820010a020202420020884)]),
  (6786100945177, [(20,0x2007000009a000026010041480010510000528008049000052020084440011108000c4082010c080042410010840083200800c040202820080a020802420100902)]),
  (4490568446237, [(23,0x801a002006400881820200602080180420060090014400405042001408400490040122000444200050c000142400050840203200040c020082880080a0800828081009084002408010884)]),
  (6050083608610, [(18,0x8006802001900800608200180841060080414041104a00401202008444020110205043000210901003020080c020012a00080a080102808020884)]),
  (79478928727203, [(3,0x41410000c8090010c0)]),
  (84151969041188, [(24,0x4640200188000460800118080086008003440008504000940800250081012800404840401208020450002111080043000210908004210004c808003010008a8080028202009080082408100884)]),
  (294522061861, [(8,0x1640100180402052002014400084808004c088003008010a80)]),
  (49274219176614, [(11,0x2190010060100034020084a0020124000848800212080404440008a204002820200a02)]),
  (45089059875751, [(8,0x85100021402040490004120801044200030908003020004a02)]),
  (18865856387112, [(6,0x200608008144080050101012080104240400c08)]),
  (5352363688622, [(4,0xd0200092021004300004a20)]),
  (73910158165041, [(9,0x401a000016400801440004502200140210048088011024004300400c08)]),
  (65120340882867, [(4,0x2068000094400043020008902)]),
  (28129931632182, [(3,0x4180440050080810c0)]),
  (102497812302562, [(3,0x41a004005020008c04)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(29,0x101010101000000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(27,0x10101010100)] []), .inr (ends [(27,0x10101010100)] []), .inr (ends [(28,0x1010101010000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x1010101010000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(28,0x1010101010000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x1010101010000)] []), .inr (ends [(29,0x101010101000000)] []), .inr (ends [(28,0x1010101010000)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inr (ends [(26,0x101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2128] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2128


namespace E19OutsideThreePart52_772_1312_2240

private def tables : List (Nat × List (Nat × Nat)) := [
  (47846482520579, [(21,0x3c00000e080081808002510004141002050204012801004880081208080480a0011408004420801102024300a080a200042842000a0842028080809100022421000902)]),
  (89733997190, [(23,0x401a0001164004018081006008021480018504004140400250082012800104901001210000c8080051408004420008c100043020200c040013008024a2000828400409100042422000902)]),
  (102916981000968, [(19,0x281c0008060108014400045020081404000ca00801220400484180120860048080051400024440010c108003020008c021002880080a101002820004908)]),
  (100199913095436, [(19,0x81a0000264000218200046008041480080490020122018048210011100044408008c100803020240c040013008800a200202840080a080202808004902)]),
  (10083304591886, [(25,0x101c0004068020019000406020011804040600810144000150401014080405008101240000c880101208040480a00114000844400811088004408100c080403008500a0804028080029100802420200902)]),
  (109556833077394, [(24,0x200700001190020060808418102006010401480000d04004140480050082412800804900041220010482220120200444220011020013040010c02000a880010a10000a8080409100022420200902)]),
  (1477514955670, [(23,0x1001c004206081001810400602100180208052000814022004a000112400014880801210020482048114000844400031088003042200c080843010800c020042880200a100042420200902)]),
  (112338556557591, [(20,0x107000041820010602000980401060081014400405020005220002484000520200a450000311040044202011020203040008c04000a880080a100082809000902)]),
  (110212311830552, [(17,0x21c0040060810018080015200021404008500800324020048404011402004440011102000b040800a0800428080029100202420004902)]),
  (41970491416857, [(19,0x9a000406040009804000e00804148001050200052800804900005220001480802111000444200031022003010300a080202808002910100a420500902)]),
  (6050083248674, [(21,0x2001a008006402001820800602004180201050100034021104a004012201004840401202020450002111009044202011021003020080c020212820040a020022440004902)]),
  (105867204123811, [(8,0x40608010180420052000112100014420800c040012808040910)]),
  (50854750233766, [(22,0x8640200181040060080034800085100401404000d0080612200084840821208010480810114004044408011081003040800c042003008008a204002822000a020082440020908)]),
  (36292965280679, [(14,0x2601000341001050200214021004a001012400104820100c108003020400c020012880004a100012808040910)]),
  (18865858877480, [(17,0x59000016020801804200600a0014800205102001410800501010120800848090011404004408400c100203020080a200402440080902)]),
  (86092798853673, [(19,0x21900400604100144001050210014040804a00101240004488020121008048080051020883040200c080043008040a200022820010a020022440010902)]),
  (110318973682220, [(12,0x86040021804000d02000540400150080812100024408010c100023020080c04000a441000908)]),
  (75721107589806, [(3,0x34400024a00008c04)]),
  (62725046557231, [(14,0x10640004182020060100038028005100011404008490100121008048202011084003020002c040042820200902)]),
  (47521879098417, [(5,0x590020051000114080803010002a10)]),
  (64000919379005, [(6,0xe08020141001048200051020043020008c04)]),
  (83048600409536, [(11,0x1001a00400604000944008044200031020103020800c0202028080809100022420010902)]),
  (107791658307016, [(3,0x58024005100201280)]),
  (97144561325257, [(5,0x10181000851000112800084500008a02)]),
  (106455881534794, [(6,0x460084014104005020041220000b010080910)]),
  (85361000811855, [(4,0x15040010c040012821000a02)]),
  (93609752931408, [(4,0x206800009408000d008042c10)]),
  (10326345520608, [(7,0x81a0080851000214080104440020c10000b010040c02)]),
  (67313440213730, [(6,0x10680000382010060410014080014900021140)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(29,0x101010101010101000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(29,0x101010101010101000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(28,0x1010101010101010000)] []), .inr (ends [(29,0x101010101010101000000)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inr (ends [(26,0x101010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2240]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2240] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2240


namespace E19OutsideThreePart52_772_1312_2562

private def tables : List (Nat × List (Nat × Nat)) := [
  (35407115660033, [(14,0x4064000098048005200081440002501000528020049000112200014840005208003320000cc100813020004c04)]),
  (109412691237379, [(12,0xe200003820010520000944002050200414021004a004012200204821080c800803040200c04)]),
  (35503831548550, [(14,0x1064004018801206080021480010504004140400250082012802104900003210000c820008c100043020080c04)]),
  (56219447984396, [(11,0x99000086200021820010520004128008049002012200804820004c800803100004c08)]),
  (46431063364494, [(11,0x20019000046200101840004601000541002050200032200204820800c800403100400c04)]),
  (57544049666191, [(15,0x3820000e02000380440050400254044005008101280001490010122010048420012080083200100c402003020004c04)]),
  (81398908893585, [(8,0x2006400801820004601010141004050202012800804900080c10)]),
  (21595140016274, [(13,0x381000860208018041005200041404800500820128008049000c12200104822000c800013040080c04)]),
  (56086109036563, [(12,0x1064000418400026040021480008504200140800148800052080083200002c101003020100c04)]),
  (64362739106069, [(14,0x8620000984000460200818040405200003408080501040122010048400812084003201000c404003021008c04)]),
  (41969812379927, [(6,0x10608004180804050201014020024840080c10)]),
  (26748178793112, [(12,0x400640000588010061000054800085010021402000ca0000324008048800032088003100004c10)]),
  (52966127591705, [(6,0x4060400414080014a002012400403200800c04)]),
  (39674940535069, [(12,0x20064008018200106040801808400510200140804050090012401004880400c800023100008c10)]),
  (50030548359714, [(9,0x200190002061000034021004a004012100043200100c400043040400c08)]),
  (9110184549283, [(10,0x1060401018041005200401408080501004128000448400092080023100040c10)]),
  (75731218616998, [(3,0x58800085100041210)]),
  (8976971174823, [(9,0x9900040610000982020060200214400105020021402000c840200c04)]),
  (45494656636968, [(5,0x381002051004014020404820080c08)]),
  (33180110390313, [(3,0x98800105020101240)]),
  (57542465880620, [(7,0x801840008604000340800150100412800104900008c08)]),
  (3541338498097, [(3,0x418102005100401280)]),
  (72797079504445, [(3,0x38200405100010c08)]),
  (53202885346509, [(3,0x58080205100003280)]),
  (6688107158482, [(4,0x20461000114100104a00020c04)]),
  (108049180335061, [(3,0x218101004a00010c40)]),
  (24572087521885, [(3,0x218100025101000c08)]),
  (19122414592096, [(3,0x218108005100002c04)]),
  (49721254169570, [(3,0x818804005100004c08)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2562]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2562] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2562


namespace E19OutsideThreePart52_772_1312_2568

private def tables : List (Nat × List (Nat × Nat)) := [
  (62825392378880, [(10,0x20060808058040205200401410400500808128040049010012200804840004c10)]),
  (70590279788801, [(15,0x101900002601040180202052000814404005040081408020500800528020049000112200014840004c800013040004c04)]),
  (109419133676035, [(11,0x3880000e080041480002510004141001050204012801004880080c801003010010c02)]),
  (85324803345160, [(11,0x584008060108014400045020081404000ca0100124020048810012100053040008c02)]),
  (18349253251721, [(10,0x20064000218020025200801410200502000940220048808412100103100060c10)]),
  (56219447984396, [(12,0x264000218800086080101804010520020124008048810012100803100008c100103010004c02)]),
  (80452044575246, [(9,0x20019000046200101840002601000541004050080032202003200100c40)]),
  (64081650923793, [(10,0x20064004018200086008101410004501100128008049000092100203040090c02)]),
  (56178442480787, [(14,0x10640004184001060800098100086008021480008504200140800850100052800014880400c400403010020c02)]),
  (64362738909461, [(14,0x8620000984000160800818040086008101480000d0202014040204a004012201004841004c804003101000c04)]),
  (23467723164566, [(15,0x10018804046101081820010600820148000250100814022004a0001124000148800212100803100040c100043012000c02)]),
  (92787595956248, [(4,0x46400005480000c902000c40)]),
  (68358768910617, [(6,0x20608000980401050200052800804900020c80)]),
  (22815273494687, [(3,0x20018042005008020c40)]),
  (58826641381922, [(6,0x800640200182001050100034020104a00010c80)]),
  (102050777244326, [(7,0x101900001620002144080050402012400104840800c02)]),
  (24520147698729, [(12,0x4061010018100205200041408400501008140204049000112202003200200c100403010010c02)]),
  (3342931794090, [(3,0x8018100044a01000c80)]),
  (57542465880620, [(7,0x2181000150100054020104a00041240000b200100c02)]),
  (84517200954030, [(7,0x8018800016100801804000d0400034080014900100c02)]),
  (27540674127279, [(3,0x418208005101001210)]),
  (47603317020083, [(4,0x40060400094401003200020c04)]),
  (99373610632501, [(6,0x1006080101804000d0202012800203100800c10)]),
  (37458600601142, [(3,0x418200205102000c10)]),
  (9151032333623, [(3,0x818800105020200c10)]),
  (75188637745596, [(5,0x200181020050400034084004900010c40)]),
  (22340949008581, [(4,0x2006040005440000c880002c02)]),
  (70736954893513, [(3,0x1018100085100011280)]),
  (10623149454027, [(3,0x10018040044900080c40)]),
  (49772424171735, [(3,0x20018800025100200c10)]),
  (76288151884762, [(3,0x1018101005009000c40)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2568]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2568] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2568


namespace E19OutsideThreePart52_772_1312_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (80417578423296, [(11,0x10190020060800098082006010081480400500808128040049010012200403200100c08)]),
  (30254296476163, [(9,0x2001900000e200003820002510004141002050204012801004880080c80)]),
  (29483639259397, [(9,0x8018802006080009804080520020141000450200412802003200100c02)]),
  (35498211082886, [(15,0x4190010062004018201006020009802010504200140800850100214020804a000412400204882000c800043020200c04)]),
  (58936524278536, [(10,0x460202018042005100011408020501000328040049008012201043200008c02)]),
  (56219447984396, [(13,0x99000086200021820100602002180201052000032400804880400c800803100200c080903010004c02)]),
  (47987713753234, [(9,0x40141001050104014020804a002012400204882000c800023100080c04)]),
  (20382273995029, [(13,0x2188000860200818040086008101480020504000340808050101012801004881000c804003100100c02)]),
  (23467723066262, [(16,0x10064010018804046101081820400602020148000250100814020804a000112400014880400c800803102000c080043012000c02)]),
  (41418823702807, [(4,0x1060801014088003200080c40)]),
  (32438362675234, [(9,0x20019000206102001820000d0400412800104880100c401003020180c02)]),
  (84460544052004, [(6,0x464000214100025022000c400013010020c02)]),
  (9090615084069, [(8,0x4006021001804080510004141000849000212200803100100c02)]),
  (8994151048103, [(13,0x9900040610000982000260100214400085040041408200500a00128004049004012200103200440c02)]),
  (94891039360041, [(5,0x988002050400414080404900008c40)]),
  (106705511458223, [(8,0x10640004188001060800438028005100021220000b010080c02)]),
  (3438334772273, [(8,0x16400005880001600880144000450204012200023200400c08)]),
  (30011130721715, [(3,0x58200025100020c08)]),
  (90199472527560, [(6,0x46011001410040500a0012401003102000c08)]),
  (9694969224522, [(9,0x8018400026020011802400510100141040050200812808003200002c04)]),
  (74855032111319, [(4,0x160100094400044a00800c08)]),
  (85214469036390, [(3,0x58022005041001240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_2576


namespace E19OutsideThreePart52_772_1312_3076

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 3076]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 3076] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_3076


namespace E19OutsideThreePart52_772_1312_3200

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_3200


namespace E19OutsideThreePart52_772_1312_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_6152


namespace E19OutsideThreePart52_772_1312_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_6208


namespace E19OutsideThreePart52_772_1312_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 1312, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 1312, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_1312_6656


namespace E19OutsideThreePart52_772_2116_2306

private def tables : List (Nat × List (Nat × Nat)) := [
  (46025417437699, [(24,0xf000003a00000e20100182000860400414802025100041410010501040128010048800812080804808009140800448200110820042400890484003200008c200023022088a808002882000a08)]),
  (50363151426694, [(24,0xe8000818201006040021500008520002142000850420014080804a00041240000c8810012108004820003202001450200110801042402410842004122000c800043022020a8000128800a0a10)]),
  (61685307542280, [(22,0xa070000095002005100081404000ca0080122040048418012086004808005140002448080911020042100410500044120008c800023080008c108003020400a200202840400a08)]),
  (48115395189646, [(20,0x4620000550000150400094040015008041280000c880081208800450200112000844400210900204120200c800803081000c100023020004a801202880400a08)]),
  (48183168446607, [(24,0xe0800038084005401201440400508100141040950110014020404a0000524010048420012080404808201140020448000511080044202010480083200200c102003020020a800042882000a10)]),
  (11396228715920, [(25,0x1001c008006080801808010540080148040051010014100015020021280002490002122004048408012022004502001120010444004110800243004010900404140040c800423020002a800022880002a08)]),
  (99514946668945, [(23,0x801a00100608000981004052005014204005040011404040500820128008049004012200104820401120010442000508402041410010481203040400c080402a00100a201002840408a08)]),
  (55405927352466, [(20,0x8068008418101005200003410010501200140208049000412200084820201202000c44001110804043001010844004122000c800013040200c08000a880010a10)]),
  (53465366418964, [(23,0x1001a002006200005500000d1000214080405011001240400488004121000148210112020804500201120010444000509000242100030480103201000c10200b020200a800042840400a08)]),
  (29693759955221, [(20,0xf000401a0000862000218080405200081410000d0200034020014880401210100480800914000144810011080404211000c804003080100a200022840004a08)]),
  (13572118533014, [(22,0x407000801a0040062010818200805200101404020500801124000148808012100204820081140000c4200110c00204242000c208003042000c080042a00080a200022840008a08)]),
  (15757391042584, [(19,0x1001820400602000548008050800214040085008003240040482001114000444804010c000142402010842004140100c80000b040040a800042880040a08)]),
  (30552319273241, [(20,0x2107000009a00018540004148001050800414080014a002012400014808081120008444080110820043010010840804140020c801003080400c080102a00040a08)]),
  (55322034110880, [(9,0x418080025400011404000c88000520240044801010c00404240010a10)]),
  (82880254786337, [(15,0x821880400604004142000850080812100084820005202008444010110808042101010488003082000c080802880200a10)]),
  (2253332159010, [(12,0x1062020018200026020003480000d080401202008444000910804043000410500042840080a08)]),
  (63811003927332, [(23,0x20018800046040011808008540000344000250200094020404a0002122004048404012082004440401108800430002109080042108010500013202002c201003040008a801002842000a08)]),
  (111781312052263, [(11,0x982020060200214404005080101240000c8401010c00014210400c200012880100a08)]),
  (31510223750185, [(12,0x262010018100045080041408040490100120200844801010500103080200c102002880100a08)]),
  (39622419553711, [(3,0x98800045080401140)]),
  (59552959603764, [(3,0x814100084300040c20)]),
  (47629778556215, [(6,0x200604000580800850110014020044500100c20)]),
  (45459203000760, [(7,0x11a00004604080142020050200051204004300020c10)]),
  (27659759107136, [(4,0x40062000114101004900800c20)]),
  (10527812199364, [(4,0x2062000034048004140020c08)]),
  (54288459188557, [(3,0x2018202005020010c10)]),
  (54261094988110, [(3,0x218200404440401084)]),
  (97318934287696, [(3,0x81a000085400002c10)]),
  (59658038514650, [(5,0x1001a0000851004014028004240400c10)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inr (ends [(26,0x10101)] []), .inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 2306]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 2306] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_2306


namespace E19OutsideThreePart52_772_2116_2568

private def tables : List (Nat × List (Nat × Nat)) := [
  (73339058848001, [(21,0x10190010060080814800205100081420020d0200814020014a008012400044880005210100480880114000844800031082004301001090000c120002c802003080004c10)]),
  (50966776263171, [(20,0xf00000388000860400415000105200049440010500840128010048802012028004482001108a00440880109000442100090480023400200c200803040010c02)]),
  (74563227500805, [(17,0x8018801006008281480080508020141001048810012101104808005140400444040110200841400210480203400002c201003040040c02)]),
  (20548276490889, [(20,0x40700080190000860080094400025080801410200502080140420050088012200104840801202000c500201108000c4088010c08004240800d004003200020c10)]),
  (83211720448910, [(15,0x2001900004620000541000250100032208004500021110800442200110200842400810480803402000c804003040800c02)]),
  (38003112925457, [(19,0x101c00400640040182000260408018020405200101420400504011140400850082012800804900401120800442000508402041410010480203040010c02)]),
  (12101573910805, [(16,0xf0000218800205040003408000d0081812801004880401210120480800914000144800111080404211000c800403080100c02)]),
  (22368211536790, [(21,0x101c004006201081820410600820148004050100814022004a000112400014880021210020450000310801044080110c002042400030488003402000c200103042000c02)]),
  (39401393197719, [(16,0x26200201802040540010942080050100092100014808009140000c44100110800442404010840084140004c800023080080c10)]),
  (50941763131416, [(20,0x46400005880400608080181000152002014200085010021402000c9020012200044500011120100430000509008042108010501804120100c800013080002c10)]),
  (74406082844953, [(18,0x2007000081820000e0080215000105200041420010502000528002048801012100014808081120008444001110820043010010841003400020c80)]),
  (54978350684706, [(24,0xf00200190080460800418020805400003440000d080041404000d00844128000448804012101004808201120008444024110808044081010c00104140010d001003200400c201003040100c02)]),
  (40996822328483, [(15,0x401c00040620010182001060400415000085080003240004484000320200144400051084004301000c804003080002c02)]),
  (109440737534756, [(19,0x9c0002064000118100086008021500000d1000094080025008101280048488010121020044420210c000842108210500084120004c80000b080200c10)]),
  (6098150006184, [(15,0x11820200600808144000150820014108025010041280008480800309000242100030500204120008d000023200008c02)]),
  (22886415959081, [(13,0x10018100045080101240180484001112000844081010c000242101010500404120200d002003200200c10)]),
  (71130634295979, [(17,0x4019002006080011810001540008140801049000052200044840101202100450040112000844080410508004120008d000043200008c02)]),
  (54228898612396, [(17,0x40190000862020018200086008005500000d020041280010490004120200244090010c000242401010840043400010c200043040100c02)]),
  (107255269238191, [(13,0x9880000e00801150000450201014040045008401140100444040110200242120010500804120008d00)]),
  (53038823509169, [(6,0x1620000581020051008012800104840021140)]),
  (68312943101493, [(18,0x2064004018200086008003480000d0400034080804a008012400044880801202002450008111002044200811020024300800c800083080004c02)]),
  (12273473557815, [(4,0x20060400054041004408002d00)]),
  (63999378078905, [(3,0x11240000c440400d00)]),
  (36319355845056, [(9,0x1190040062000314100044900081120000c40a0010840404120100d00)]),
  (14611496318282, [(3,0x401410000c4800810c0)]),
  (12272416799435, [(5,0x1124010044400210840403040800c02)]),
  (80649374052686, [(3,0x218200404440801048)]),
  (11272691232079, [(5,0x201880000d1000054028004900401110)]),
  (3009802734039, [(8,0x2006040801410400501000924010048080051100014300400d00)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 2568]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 2568] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_2568


namespace E19OutsideThreePart52_772_2116_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (55869010961153, [(22,0x406400101820100600808150080052000814400225010005280800490001122000148204012020084480003108200430100109000242100030480033200008c200813020008c02)]),
  (33374590218755, [(18,0xf000003880010540004148001251000414021004a0040122002048202012028004482001108a00440880109000442100090480023400200c20)]),
  (30583166615813, [(19,0x8018801006008201480080508020141000450200412200104820441202001450100111010044080810c002042400210500084120002c200103020040c02)]),
  (36593427754118, [(20,0x116400021420800502002140400850082012800104900081220000c820003202001450200110841042402010844004140801048000b402000c800043020004c02)]),
  (98063846254857, [(22,0x407000401820040602002180220050808014102005020801404200500804128001049000412202004820801202000c500201108000c4088010c08004240800d008003200400c02)]),
  (64631222360977, [(18,0x16200401820200600840142040050401114040804a0020124001048220011208004442001108008440800508402041410010480013020010c02)]),
  (20897666933013, [(19,0x3c0000862000218080405200081410000d0200034020404a000052201204820401202002450000512000444201010844003201100c202003020100c02)]),
  (22368211438486, [(25,0x101c0010064010018804206081001808400600820148004050100814020804a0001124000148800812080204500401110000c4200411020044300081090000c122000d001003202000c208003022000c02)]),
  (56813880219929, [(18,0x200700200188000460200038020085400041420010502000528008049008012200014808201140008444001110808043010010841003400020c80)]),
  (21310354756385, [(11,0x21880000e080009500010501002140200448080a11102004212000c200803020800c02)]),
  (28590071978018, [(22,0xf00200190080060820018084106008201500000d100003410010501044128011048804012020804480021110090442020110204043000210900104141000c201003020080c02)]),
  (85801236482852, [(16,0x27000081900004602002180200854000034400025020009402000c900801110008430002109000842100030500013200002c20)]),
  (68531139674668, [(17,0x9808080600800550000251000034080015010005402010490040112010244090010c000242401010842004140010d00000b200010c20)]),
  (70525782723633, [(15,0x5880001608080144000450800114088005008101208100480820114020044090010c04004210100d001003020040c02)]),
  (28830038379449, [(3,0x8014801004900009120)]),
  (94150272493634, [(11,0x3c000406400101880040608004148010048202011204004420021050000b402000c80)]),
  (74258592424133, [(16,0x410620084182020060200418020015100005410000ca02001220000c820011140800448004111008044080090840104120400d00)]),
  (90199472527560, [(14,0x40070000118204005041001408040500a001240004480840112000444202010c00204140400d000043200100c20)]),
  (14677128656202, [(3,0x39002005042000c80)]),
  (98275919835470, [(4,0x460200814800205082001050)]),
  (1249030845776, [(5,0x101880000d0080092080804440401050)]),
  (107983224379992, [(3,0x214102004120002c80)]),
  (32678824463074, [(11,0x4190010062010015004005080101410001490080120802043000810840104140801048)]),
  (760406974693, [(3,0x8018200205020005110)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(19,0x0)] []), .inr (ends [(18,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inr (ends [(16,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(17,0x0)] []), .inr (ends [(16,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_2576


namespace E19OutsideThreePart52_772_2116_3074

private def tables : List (Nat × List (Nat × Nat)) := [
  (29532741972483, [(20,0xe80000388040060800218100105400041480002510004142001050404012801004880081208080480a0011408004482001108a0044088010900044210009048)]),
  (13512274881670, [(17,0x3a000106400081820100604020148001050820014080804a00041240000c881001210800482000320200145020011084104240801048)]),
  (92007813520270, [(13,0x2001900004620001181000460200054100025010003220020482200114000844420011020084240081048)]),
  (109768704501903, [(17,0x3820000e0210015000805100801420009501010128000149004012108004820201140020448000511080044200811020104240201048)]),
  (55534481557905, [(18,0x20068010019001006080009810040520010142040050400114040804a002012401004880041208100448200110800844080050840204141001048)]),
  (29017648285842, [(15,0x818202106040401480000d04000540408049000412200084820201202020448000311000444201010c00404211001048)]),
  (44690764746260, [(19,0x1001a002006200005500000d100401420008502010140440049010012200104840005208004480800314008044800411100804420201102000c300005090)]),
  (29694833697045, [(12,0x40064000218080405200081410000d020005220100484040120200245000051200044420101084)]),
  (109973535263638, [(16,0x20068000818204006041001808080520000340804050108012800044900005220200480840112001044080110c00204240009084)]),
  (86125850007576, [(12,0x400640000588004060200054800805080009404000c90001112000142402010842004140401048)]),
  (91676349899553, [(12,0x400680000990000862020214400185080041404020484002120800844400091020804210101048)]),
  (54978350684706, [(20,0x810680200190004062020418208006020201500000d200003440000d0800414041104a004412201004840441202080448002111008044202011020404300041050)]),
  (5811510715555, [(6,0x106040101808008508000324000144410010c0)]),
  (23689933397416, [(4,0x80050100212020024210003050)]),
  (30961491346473, [(8,0x26200041408004488000520200444800211020024210101050)]),
  (29799394839338, [(6,0x40640000544000150404014088004900801090)]),
  (18354076163243, [(7,0x401900200608080181000154000814080104300041050)]),
  (90422016887737, [(6,0x40604008150000250204012800044900003110)]),
  (72342727691451, [(8,0x10602200150010051000094100084a010012080024210401050)]),
  (106880598836029, [(3,0x414082004a00201050)]),
  (89095913839680, [(8,0x4006800201900400602000942000850400031020044302001084)]),
  (54508008868804, [(4,0x860800035000014840201084)]),
  (45492349485389, [(3,0x20018802005040081240)]),
  (45464867746126, [(3,0x118080404440401084)]),
  (27755523320155, [(3,0x21a008005020201050)]),
  (49340898614753, [(3,0x115000804900101084)]),
  (65114417482466, [(3,0x4018802004820041050)]),
  (762520805605, [(7,0x801820040602008141002050200112400014440003084)]),
  (88328221854695, [(3,0x40190001048210010c0)]),
  (44962748141677, [(3,0x1019002005040009280)]),
  (82029719173615, [(3,0x200150004048200810c0)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 3074]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 3074] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_3074


namespace E19OutsideThreePart52_772_2116_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (57327834240000, [(15,0x218202006020003802100508040141040050080812804004901001220080484004114000444400091080204240005084)]),
  (19630699590147, [(15,0x3a00000e200021810080600804148001051000414021004a00401220020482020120280044228011022004240009048)]),
  (4716181859462, [(18,0x10620044181001060202014800105082001408008500820128001049000032204004842001208000c80800514001044420411084104240801048)]),
  (35297028475656, [(14,0x406080801440020501000328020048810012106004821801202001450000912000244408010840104140011048)]),
  (92095826744206, [(13,0x1188000150400814080025010041280000c880081208800450200112000844420011020084240081048)]),
  (81922811007889, [(21,0x801a00400608000981040060208018020205100101410004501100128008049004012200104821001140c004480009110c00442002110200242400050840204141001048)]),
  (110329208572822, [(20,0x4006200005820400604100180840060082014800405010081402004490000522020048400812080204500005120000c42004110200443000810900024210003048)]),
  (92006150015511, [(16,0x12620004182000460400498080126008101480042508200140400149000052200024840009140000c4410011080024210021050)]),
  (109215596288024, [(10,0x162001018081005100201420008500800324000444800811020014240401048)]),
  (83202175867161, [(16,0x26800011808000e008041480010508004140820050100052800804900801220001480808112000844400111082004301001084)]),
  (50925565233956, [(22,0x4068000058200086008021480000d10002141000250200094020404a0002122004048404012080104808021140001448002111010844200210c000842400210842084140401048)]),
  (32869992727084, [(15,0x20018200086040009808002510000340800150100412800104900081210010480880114010044804091020024240101084)]),
  (105784133817006, [(11,0x9a0010062008018084005200021420000d00800928000145001011100204240005050)]),
  (109458185856049, [(18,0x162000058200016040005802200510001142000450200094041004a000412101004820401202008450020111020044090010c04004210021048)]),
  (21613483996595, [(13,0x81a0000862000038080085202001420000d020003208040480840112004044080090c04004140401048)]),
  (3649313445175, [(3,0x4018024005022001090)]),
  (99151544631871, [(13,0x401a00000e080003808000e0080114108005012001402080488040120208044800111100024300009084)]),
  (71880628552013, [(7,0x20018802005040801408020490020122004044080030c0)]),
  (45396248934734, [(3,0x814024004900101110)]),
  (98030810977878, [(7,0x58800105040101208001480808114000444210010c0)]),
  (24343921449068, [(3,0x218800405040009202)]),
  (53450408824941, [(3,0x98080105100401202)]),
  (26739135226875, [(4,0x86020005440000ca00101210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_3328


namespace E19OutsideThreePart52_772_2116_4228

private def tables : List (Nat × List (Nat × Nat)) := [
  (10834623345155, [(12,0xf000003a0000860400415000025100051402100488001121002048202012028004420801102)]),
  (92121053806853, [(14,0xf000009a00020640040180208050802014100205008043220020484004120801048080051404004440003102)]),
  (76734191905926, [(14,0xe8000059001006040041420800502002140201049000032204004840101208000c8080051400404442001108)]),
  (6709726153480, [(12,0x207000401a0004060800095002005101001210600482180120200145000091200024440021102)]),
  (59100171381001, [(13,0x101c00200640010180800860080094400805020041240010488004121040048080031404004420003102)]),
  (11854664217489, [(14,0x2006801001900100608000981020460084114200405040011408084490004120880044800111108004420021102)]),
  (64878132044053, [(12,0x860202014200205040003408000d008005220100484008120818048080091400014480011108)]),
  (21877951961623, [(15,0x41a000106080041808010600a4014400405080101410040502200140210048800052020084500801120000c440401108)]),
  (77330042198040, [(11,0x5c00001608000581040060200054200015040029402000c9000092100404820011120)]),
  (96946071214361, [(9,0x801c000406040011808008540020124020048800052020204480021110)]),
  (90162739550754, [(10,0x80060820018080106008201500000d08010122010048402011200104420201102)]),
  (41820771371812, [(3,0x11810000d100201120)]),
  (70944584899109, [(8,0x26081001808000e00808150001050400212400044820005102)]),
  (45129743767848, [(4,0x40064008018020205100101208)]),
  (54514719755204, [(3,0x201820000d020005210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4228]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4228] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4228


namespace E19OutsideThreePart52_772_2116_4288

private def tables : List (Nat × List (Nat × Nat)) := [
  (52927773938688, [(12,0x100700002182020060200415001005080401410400500900122008048401011200044440009108)]),
  (29532741448195, [(16,0xf000003a0000264000218100105400041420010504000940800250100414021004880081208080480a0011208004420801102)]),
  (1739537887492, [(7,0x81900020608001150008050820014024004841001208)]),
  (70789958912006, [(7,0x590010060804018080105082001408000c840801202)]),
  (68357576055822, [(10,0x40060800418020015040009404000c88008120880044800211104004422001102)]),
  (52817869644053, [(11,0x99000086020003500000d020109404000d00840122010248404012081004808011108)]),
  (31164329429910, [(12,0x4070000818204006021001802080508020140804050100052202804840081208000c420201102)]),
  (86126135220248, [(5,0x100180808050800214040044480005102)]),
  (91998268889369, [(9,0x9a000046020003802010508004140808050080052020204480021110)]),
  (63774443706914, [(17,0x3c0080068020018208006020041802080540000342001050100034021104880401210020482040120202044800211100104420201102)]),
  (41820771371812, [(3,0x38200025020801110)]),
  (106215938472362, [(4,0x10050200812100404480021102)]),
  (99768067689649, [(3,0x58200045020021102)]),
  (53127336695095, [(3,0x10014080024880005110)]),
  (98600405996501, [(3,0x38080085040081102)]),
  (103508731906156, [(3,0x218200405040009202)]),
  (67185731161201, [(3,0x20018080205040021202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4288]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4288] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4288


namespace E19OutsideThreePart52_772_2116_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (107488550597123, [(10,0xe200021810010520000944002050800414021004a000812401004880401202)]),
  (68357576055822, [(5,0x1188000150400094040204900003220)]),
  (108311039658897, [(9,0x4018200026040801802010508010141000450102012800804900401220)]),
  (29693751566613, [(5,0x2188002050400034021004840401202)]),
  (4776033586070, [(12,0x400620108182040060410018020805200101404020500880128000449000052202004840401202)]),
  (100630472299031, [(7,0x41880000e08004180204050801014100024840005202)]),
  (30425617733913, [(3,0x218800105080201240)]),
  (29774996428317, [(3,0x8018200405102001210)]),
  (72570494786082, [(7,0x200182001060080034401004a004012201004840009202)]),
  (14607737969827, [(3,0x1018800025100011210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4360


namespace E19OutsideThreePart52_772_2116_4384

private def tables : List (Nat × List (Nat × Nat)) := [
  (98424018448899, [(10,0xe2000218100105200009440010504004140401050084012800204820201202)]),
  (112338041166862, [(7,0x11880040602010180200150400094042004840081208)]),
  (108611687472017, [(7,0x9810100600810141000450104014020804a00201240)]),
  (53157172060437, [(7,0x218800096020005480000d0200034021004840401202)]),
  (91834379276823, [(7,0x9808010600810141004050220014040024840005202)]),
  (33345248565272, [(6,0x1620100180800152000214040085008003240)]),
  (56813896800537, [(8,0x86200011808000e00804148000850400414080014a00201240)]),
  (29775040991517, [(4,0x1060400814808005021001240)]),
  (3715971234593, [(3,0x98022005200021208)]),
  (72570536729122, [(9,0x20018080106008003480000d100041404000d0084412801004840401202)]),
  (15741729950500, [(6,0x46040021802000d1000094080404a00401208)]),
  (102854098458920, [(3,0x58800205100011210)]),
  (31510240527401, [(3,0x98800085040101240)]),
  (53576778586154, [(3,0x8018101005021001202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4384]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4384] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4384


namespace E19OutsideThreePart52_772_2116_4616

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4616


namespace E19OutsideThreePart52_772_2116_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_4736


namespace E19OutsideThreePart52_772_2116_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_5128


namespace E19OutsideThreePart52_772_2116_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_5248


namespace E19OutsideThreePart52_772_2116_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_6152


namespace E19OutsideThreePart52_772_2116_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_6272


namespace E19OutsideThreePart52_772_2116_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2116, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2116, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2116_7168


namespace E19OutsideThreePart52_772_2192_2306

private def tables : List (Nat × List (Nat × Nat)) := [
  (106970761669766, [(19,0x3a0002060800418080105082001408008500820128001049000032204004842001208000c80880114000144400411080103080010c080a03010040a40)]),
  (13951466776841, [(19,0x101c00200608010180820060102014080104a0004124001048800412100804820003140100448080111020044208010c08843011000a400082880010a08)]),
  (44816860308366, [(18,0xe800101840004601000550000250100054020104a00003220000c84008120880045020011200084440200c20082b020800c041202880400a08)]),
  (46533901004815, [(25,0x2018400016082005808000e01100150008051010014204005040025404400500810128000149004012108004820101202080450008112000144420011082003100200c202803020004c040012900480a20)]),
  (11945044448656, [(22,0x261020018202006020081804200520200142040050400054080084a0000924080048800212100084820801202010450004112001044200090c00043100108c080022880002a08)]),
  (79173981546897, [(16,0x2006801001820400602001180404052001014204005040011404080490040122001048230011200104420004c080142900100a20)]),
  (29143926093845, [(20,0x87000401a0000261000218080206010101480000d0400052208004840081208100480800512080044410011080204300400c402003021008c040402880004a08)]),
  (5531939586966, [(20,0x4007001001a000046100005820400602100180408052000814020044900801220200480808114010044400110c00803102000c200013020010c040042880008a08)]),
  (2563251380888, [(15,0x40184040060800054800805080021408000c900101208100450001112000444404010c00013080100c040012900010a20)]),
  (63960722379417, [(16,0x107000009a0000260800098080085400201240200488000520200444208010c01003080400c082003010080a401002880600a08)]),
  (79461202897183, [(15,0x2001820800601004150010050408014082005008005220100484100112001044400031080044301000c400103080020a40)]),
  (79397103418145, [(20,0x4006800801480010508008141001050100214028004900021208001480a001140000c48000911004044220010c00203102000c082003010200a400102880020a08)]),
  (12097397561378, [(13,0x41a0080060800098080805400003410010501040122010048400211100404300100c404003080040c04)]),
  (81409632408356, [(4,0x460200034400084880801110)]),
  (39602058435877, [(11,0x118084006010081500020520020144000848400112080014480400c400103082000a08)]),
  (72913752728230, [(15,0x401804000d200021440000d008081220010484002120804044400211080804302000c208003022000c041002901000a08)]),
  (99132562062375, [(3,0x1018400204420040c20)]),
  (44573503723816, [(11,0x81840200608008144080050420014040084a000212024004420200c20000a900002a08)]),
  (92793326109228, [(3,0x5408000b080080a08)]),
  (80526614236209, [(6,0x16800005820200510001140808044410010c0)]),
  (35812051065526, [(6,0x10680008150000450220012080084300400c40)]),
  (45435050267959, [(3,0x201a004005020011120)]),
  (58008771072986, [(3,0x98200085100010c04)]),
  (92059547997664, [(6,0x20680200144000148800411080103020040c04)]),
  (29572059993069, [(3,0x21a000105100080c20)]),
  (73709428024751, [(3,0x21a000045100081120)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 2306]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 2306] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_2306


namespace E19OutsideThreePart52_772_2192_2312

private def tables : List (Nat × List (Nat × Nat)) := [
  (27771564731526, [(17,0x3a001006010041420800502002140201049000032204004842001208000c8088011400014442040c208003008040a408002882020a02)]),
  (10558016850696, [(17,0x81c00400680020180400254008014400205011803280200488100121060048218012020024480009110008440800ac028002900402a20)]),
  (90917280721161, [(15,0x101c00100608002180208050200412400104880041208000c500401120000c4088010c00043010400c025002900020a20)]),
  (72937212454927, [(21,0x1001c00000e01000580240054002014404005081001410400502002540440050081012800014900401210800482008112000144400811020103102000c021202880080a02)]),
  (35193516411793, [(16,0x2006800401820200600840142004050401114040804a00201240100488024120802045004011204004408010c020102900004a02)]),
  (22407696238738, [(22,0x1007000041a0001060808018048006008401480000d0404014080105012001402400490004122001048400212080804808011120000c442000c408003080040c04000a880002a02)]),
  (81920483964949, [(15,0x21c0000261000058200086008101480000d0400052201004840081208100480800512080044400810c04023010100a20)]),
  (26787732720534, [(19,0x1001c004006100005820410600820148002050088812800044900005220020450000512010044400411020044300200c408003082000c020102880400a02)]),
  (55339809514136, [(22,0xe80100182000152002014200085020003280000c9000032200404820003202100450001112000444400111021004300002c40001b080102c04000b008004a400042880010a02)]),
  (81552908443929, [(17,0x9a000806100009804008540004148001050800414080014a00201240200488000520202044808010c02003010200c020202900080a02)]),
  (53072990644383, [(21,0x5a008006082001804080600804150010050408014082005008021220100484100120240044800411100044301000c400103080004c041003008020a400022880400a02)]),
  (49160533326625, [(20,0x40168000038200086010801480010508008141001050100214020014822001140000c480009110002440a0010c0020b100004c200083008200a400802880002a02)]),
  (100058285480482, [(21,0x2001a0080060800418020805400003480000d080041404000d0084012801104880401210110482040120200844402011020404300004c401003080400c040403008008a02)]),
  (28901393849507, [(13,0x401c0001060801018048006008041500200520004128000448400032024004500002c404003080800c04)]),
  (73156852763428, [(12,0x86008021500000d1000094020404a0002122004048404012082004440041102100b080400a40)]),
  (39602058435877, [(13,0x1001804020540008148008051000414100205010801240008484002120220045000051200103080080a40)]),
  (108029346553894, [(16,0x1006011001802008510200141010050100412200104840041208010480810114002044802010c02003010100c021002900100a20)]),
  (90336469039271, [(14,0x406101001820008540100142000850100214020404900401220000c8404012020204480040c205003008200a02)]),
  (13924617099560, [(19,0x8184000460808018028005402001480020510000542080050420014040014a0000521000848200212024004408200c200403008002a400402880002a02)]),
  (100798792041001, [(3,0x414080014408010a02)]),
  (77177923046315, [(5,0x584002050200211020103010008c02)]),
  (98217953657388, [(3,0x2018020015400041240)]),
  (49190532811057, [(6,0x20051020014022004a004012200084500002a02)]),
  (6674992929462, [(12,0x861010014200045021001404400500800321080048200211400014440800c202003010100a20)]),
  (44539977611708, [(4,0x468008014101004409000c04)]),
  (35773336890703, [(6,0x80608000344010044400811020043011000a02)]),
  (22693402481242, [(3,0x214404004a00010c04)]),
  (74467361953248, [(5,0x81a008005100009410000ca00040c04)]),
  (57194244480293, [(3,0x21a000805100040c20)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inr (ends [(26,0x1010101010101)] []), .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 2312]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 2312] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_2312


namespace E19OutsideThreePart52_772_2192_2592

private def tables : List (Nat × List (Nat × Nat)) := [
  (45233474769920, [(16,0x10070001019002006020801804020520040142010050410014020204a01001240080484001111000244200410c00a03400010c40)]),
  (106498623023619, [(17,0x3c0002060200038040105400041480202510004142001050408012802004840081208080480a00114080044228011020423400010c02)]),
  (63568111223045, [(12,0x861000098040a052002014200805040041208010480800514040044404011020203400040c04)]),
  (106970761823366, [(17,0x21c000106400801840010508200140800850082012800104900003210000c82080114000144800051108004420002d000043020200c04)]),
  (80926908877576, [(18,0x20700020180400254008014400405080081404000ca010012404004841801208600480800514000244800091100084409020d000103010008c02)]),
  (40339745843465, [(14,0x2700080190004060202014080104a000412400104840201208000c500401120000c4088010c00203100010c04)]),
  (53505579213710, [(14,0x800640010184000460204018020025010003210100480a00114080044800211100803400002c083003010800c02)]),
  (55345026410511, [(22,0x806102001808000e0100058024005400201440400508100141000950110014020404a000052401004842001208080450000511080044200811020803400800c401803022000c02)]),
  (50994201413778, [(18,0x40061008018041005200081420100504004140480050082012804004900201210008482020120200444800031100044420004d000023100080c04)]),
  (64362741727509, [(20,0x8700000984000860200818040086008003500000d200003420000d0400034081004840481208100480800914002044800111080204300800c084023012000c02)]),
  (26581574290326, [(12,0x10064000098044006008201480020500808128010044400110c08003400200c408003020080c02)]),
  (37197867655832, [(17,0x1001808002601000548008050800214100085020003280000c900101208000c80840114000444800111021004300002d00000b100002c02)]),
  (55051423203610, [(11,0x41900000e01020148008050404014044004a0000520801044800411020023100010c08)]),
  (35272595452189, [(17,0x8019002006020801802040510010141080050204012804004900401208000c80801112000444210010c01003400008c401003020040c02)]),
  (48812624198817, [(13,0x10180801050100214020204840021208000c48000911004044200091028004300002c408003020020c02)]),
  (10465309988898, [(9,0x20019002006011001802080540004140410048080211100204300100c40)]),
  (109165742677155, [(3,0x51104004300800c04)]),
  (101744155085604, [(13,0x819000046020021802000d1000094080025008101280008484040120820044404011080203010002c02)]),
  (30805965413669, [(11,0x59000205200201440020508008140420049000212080084808004c080103010100c02)]),
  (57905031878952, [(3,0x8018028005200200c40)]),
  (105666180942762, [(12,0x806400201840010601008142002050200814044004808101110008440a0010c00023400010c08)]),
  (59654466443435, [(3,0x8019000104300100c04)]),
  (74569595290796, [(8,0x86008005500001508000540400150080412404004300080c04)]),
  (3351418643887, [(4,0x1060080114808004900401110)]),
  (49190532811057, [(3,0x200140210048210010c0)]),
  (63634912621106, [(3,0x219000025040400c04)]),
  (38369778246708, [(3,0x98020205080003110)]),
  (47868924997685, [(3,0x54080204440080c40)]),
  (35196460209232, [(3,0x201900000d008041240)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(17,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(15,0x0)] []), .inr (ends [(13,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 2592]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 2592] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_2592


namespace E19OutsideThreePart52_772_2192_3080

private def tables : List (Nat × List (Nat × Nat)) := [
  (33304690623622, [(15,0x3a000106400009802080520004142000250082012800104900003220000c84000320800248088011400014442001108)]),
  (14423107621511, [(19,0x219000086100021820008601010180210054004014400805080401404100500804124040048810012104004820101202008450082112002844200210c0)]),
  (737610916878, [(11,0x10184020060800098042005080009404000c88000321002048220011400084440101102)]),
  (72937212454927, [(16,0x20060800038040016009001500200508040141000950110014020404a00005240800482020114002044800051108004420081102)]),
  (110918384240786, [(11,0x41a000106080005804000d04000540408049000412200804808011120000c440011108)]),
  (90716576987157, [(16,0x400640000984000160800818040086009001500040520000341000148804012101204820401202001448200111000444200810c0)]),
  (105576084474774, [(15,0x4019000046101081820400601020148000150800814022204a000112400014880081140100448040111001044080110c0)]),
  (4158471164312, [(7,0x10019004006080401440008501000320200444404010c0)]),
  (17680410325533, [(11,0x401a00200640080182020060108018020405100401280100482001112000444210010c0)]),
  (97053455755423, [(10,0x1680200180401054004014102005008401210400480900112001044400110c0)]),
  (105785415973665, [(8,0x1680080148001050800814100105010005208000c480009102)]),
  (82466141739042, [(12,0x80068020019004006008101480000d0408414040104a00041220100484002111008044081010c0)]),
  (13783224929060, [(7,0x20180400860080034400404a000212200404820801110)]),
  (13213779369253, [(10,0x40060104018020805100041410200490002121000448200212022004500005102)]),
  (80526689438769, [(8,0x168000058202005100003420100480802114008044410010c0)]),
  (107847242554038, [(6,0x10680004184002054010014048004a00021140)]),
  (50719563065410, [(5,0x101900020d0400032401004880201140)]),
  (38015594499012, [(7,0x111840000d01040128000148404012080104420011102)]),
  (30485167252681, [(4,0x161000034100804a00081102)]),
  (35877273308495, [(6,0x8060800034400024a0004120802044080030c0)]),
  (14551928621538, [(3,0x41a000405040011140)]),
  (47599256875380, [(3,0x3a002005102001102)]),
  (90495047149583, [(3,0x2014402004880081102)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 3080]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 3080] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_3080


namespace E19OutsideThreePart52_772_2192_4288

private def tables : List (Nat × List (Nat × Nat)) := [
  (98009881383680, [(15,0x401c000106800081900200608080180820060100415001005080401410080488020121008048202012020044440009108)]),
  (6824779323652, [(12,0x2700008182001060100818020445400201420800500801122040248410012080404480009110)]),
  (77285291534342, [(11,0x3a0001064004018201006020009802010508080141000250080032100014442801108)]),
  (93116303976713, [(11,0x101c0002060801018080016008005420080502004122001048402012081004480003102)]),
  (55566648705301, [(13,0x101a0000264000218080086008003410000d020109404040500840122010248404012081004808011108)]),
  (26787732720534, [(9,0x81820400602100180208050202014040014880401110000c420041102)]),
  (42176106601111, [(8,0x106800049804040502000522000248400052022004480003110)]),
  (80078821285912, [(11,0x3a0040060810018080805080021404008500800321004048200111200044440005102)]),
  (90349001446553, [(8,0x26080009808800601004140808050080052020204480011108)]),
  (96845251850525, [(9,0x401a002006020801804200600810141080050204012080044480005102)]),
  (105785382484769, [(8,0x8601080180201050800814100105010801220000c480009102)]),
  (64873955334690, [(5,0x200182001050104012020204480021110)]),
  (67813443207721, [(3,0x98040804840005102)]),
  (70928256678332, [(3,0x10018202005040401102)]),
  (58863391000776, [(3,0x2014100044808401120)]),
  (31928042688740, [(3,0x9c001004808801120)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 4288]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 4288] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_4288


namespace E19OutsideThreePart52_772_2192_4360

private def tables : List (Nat × List (Nat × Nat)) := [
  (106936376765574, [(9,0x58401006010021480010508002540201049000032204004840003202)]),
  (62310262105102, [(7,0x200184082060820014800025010081280000c880003210)]),
  (108087199639567, [(11,0x201840000e0100058020805101001420020504002140440050081012800014900801220)]),
  (105562260556689, [(7,0x401820200600804142004050400114040104a00201240)]),
  (29143926093845, [(8,0x261000818040086008101480000d0400052208004840401202)]),
  (399453653910, [(7,0x1081820400600820148002050088012800044900401202)]),
  (103379282139671, [(7,0x43820010600810142004050100034020024840005202)]),
  (90348984590617, [(3,0x98040045100005202)]),
  (26476503479837, [(6,0x200608080180420060081014401004a02001210)]),
  (73670006773794, [(3,0x2001820000d040009202)]),
  (55152096753831, [(3,0x418400085010401202)]),
  (101885496989992, [(3,0x8018200205100021202)])]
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 4360]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 4360] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_4360


namespace E19OutsideThreePart52_772_2192_4624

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_4624


namespace E19OutsideThreePart52_772_2192_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_4640


namespace E19OutsideThreePart52_772_2192_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_5124


namespace E19OutsideThreePart52_772_2192_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_5136


namespace E19OutsideThreePart52_772_2192_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_5184


namespace E19OutsideThreePart52_772_2192_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_6152


namespace E19OutsideThreePart52_772_2192_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2192, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2192, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2192_6400


namespace E19OutsideThreePart52_772_2306_2568

private def tables : List (Nat × List (Nat × Nat)) := [
  (109005149180928, [(15,0x401c002006080805804100540008148010050804014101005008081280010490100122008048400111100024420004c10)]),
  (42002977464577, [(18,0x260100814800205100081420020d0200814020014a00801240004488000521000148088011400084480003108000b200200c400013040004c04)]),
  (110890159989251, [(19,0x3c00000e2000098404006080003804010540004148020251000414080105008401280100488020120200245020011204003200208c200803040208c04)]),
  (74028504058117, [(13,0x80188000260100814802005080201402010488100121001048080051400014480005110000b080040c04)]),
  (79827249411336, [(15,0x81c00000e20020180400254008014400205080081408000ca0100121000848080091202024440008c800023080008c10)]),
  (88717997418761, [(15,0x9c00200540080141020050100412800104900041220010484000314020044808011100804422000c800083042000c04)]),
  (63105368530957, [(20,0x1620100184040060802418040205400081480020508020141000850200814040024a00011240002484001114008044804011088083200004c400103080002c10)]),
  (82200255652750, [(17,0x118800406100019804001540000541000250100054020104a00003220800450200112000844420011080803200008c400803080800c04)]),
  (50397224085647, [(18,0xe0800038040805101001420400504100140800950100052401004840101202080450008112000144420011080083200800c400203040004c04)]),
  (950867760528, [(5,0x984001054010014102004808100c40)]),
  (63263229903125, [(12,0x8700002188000261000034200205040003408020490040121012048090011081003101008c04)]),
  (18519920853910, [(10,0x40062000118404006080081402004490002121020048080031080803102000c20)]),
  (41600422222487, [(9,0x118100405400101480042508010140400148800052020024500004c80)]),
  (65060234017049, [(9,0x2018400105200041420010502020124002048800052020084440400c20)]),
  (80539902101663, [(8,0x8006080801404200500801124000848804011100203201000c40)]),
  (3438879506848, [(4,0x262004018400045010005202)]),
  (11103049374883, [(13,0x101880004604044150020052004014040104a0000320200144800051104003200002c404003080800c04)]),
  (99233254495270, [(10,0x162002018400085102001410010488004120204044401011080023080400c10)]),
  (19434931585961, [(15,0x1001810020540008148000450800414080205008101240004488020120204045000211200084420800c800903080100c04)]),
  (30839209010607, [(3,0x418808004900401110)]),
  (108656837267639, [(4,0x20060410054040014900011108)]),
  (3170760341948, [(8,0x806040003420000d00810128040049010011400014420010c40)]),
  (82882757056846, [(4,0x8006040081408000c880002c40)]),
  (91543875720154, [(8,0x406040021440000d0210212800024480200c800043080010c04)]),
  (36060716412126, [(4,0x1060404014400024808081108)]),
  (84920373882464, [(3,0x98108005100005220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 2568]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 2568] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_2568


namespace E19OutsideThreePart52_772_2306_2576

private def tables : List (Nat × List (Nat × Nat)) := [
  (82616870114304, [(16,0x20070008018202026020801804100540008148010050804014020204a00041240400488000320200444400091080023082000c04)]),
  (30048444221701, [(15,0x801880002601020148020050800114080805008041220010482004120200145000051200014440002c200013020040c04)]),
  (38242753881222, [(15,0x81820008540002148000850820014080804a000412400204880003208000c8088011408004422000c800043020280c04)]),
  (49053897634439, [(20,0x87000009880800608008180880060104014401005080005410100501002128040048800a1208040480804114008044800a11080483200010c200093020020c04)]),
  (57837016845064, [(16,0x8070000038800046020201804002540080144002050100032802004881801208600480800514000244800091100023200018c20)]),
  (88717997418761, [(15,0x9c001006080101808200540080140820050108014020104a00041240010488000314020044802011088003202000c04)]),
  (1521040443405, [(20,0x1620100184040060800418040205400081480020508020141002050100092800044900101220004450060112010044404011088003200004c400103080400c08)]),
  (108656307974287, [(21,0x201840000e080003808000e0110015000805101001420400504000540440050081012800014900009202080450008112000144420011080083200800c402803020004c04)]),
  (15782597725584, [(16,0x26100801808020601080148080050810014100015020021280002490200122000848208012020104500010c40000b080100c08)]),
  (85221295499665, [(4,0x162001014020804900041108)]),
  (44410010181778, [(10,0x860204014800105010401402020488002120808048080111208003200008c40)]),
  (19282764988693, [(18,0x862000218080206010003500040520000342002050400034080404a00401220020482040120200245000811204004421000c801003100100c04)]),
  (18416841544598, [(13,0x100188040461010018200805200081402004490000522002048204011101003200200c408003080010c04)]),
  (57913391855897, [(6,0x80062000414080014a002012400084440020c80)]),
  (107552896299548, [(6,0x400610008148000251002012200014808041110)]),
  (22816078768415, [(5,0x2001820000d020801402000c821000c40)]),
  (64375450278184, [(3,0x58808005010200c40)]),
  (54619295286313, [(3,0x414080404900021120)]),
  (699349996880, [(4,0x10061000034020024820011120)]),
  (57533563928923, [(3,0x20014080024440010c40)]),
  (106258766572766, [(5,0x40184080050200811204003200080c04)]),
  (72232781865068, [(3,0x818401005020003110)]),
  (1706790326381, [(3,0x418400025400081208)]),
  (47400947367537, [(3,0x1018400025010801208)]),
  (110697418165621, [(3,0x118201005020005110)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inl 0, .inr (ends [(12,0x0)] []), .inr (ends [(14,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(12,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(11,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(11,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(10,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(10,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 2576]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 2576] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_2576


namespace E19OutsideThreePart52_772_2306_3076

private def tables : List (Nat × List (Nat × Nat)) := [
  (73435657024646, [(15,0x3a0002060804018100305082001408008500820128001049000032204004842001208000c8088011404004442001108)]),
  (88717997418761, [(13,0x200181004060220014100104a0004124001048800412102004820801202000c5008011202004440201108)]),
  (90996348672910, [(11,0x11880040610000550000150400054020104a0000322002048220011408004480021110)]),
  (11969346371727, [(15,0x3a00000e080003808400540020144040050810014104005008101280001490040121004048082011400204480005110)]),
  (15791456654736, [(15,0x21a000026100101810200602004150010052020014204005040021280002490002122020048088011400104440005108)]),
  (85221295499665, [(14,0x20068000818400026042001500040520008144004050801014020804a0020124010048800412081004480041108)]),
  (2909322888724, [(13,0x8018808006100005820001540004141000850210012200104840011202000c5002011200804440201108)]),
  (19282764988693, [(13,0x401a0000862000818400086020101480000d080003408100484008120810048080091400204481001108)]),
  (33363319145366, [(13,0x1001880400610000582040060202014800205008011240001488080121002048208012020204500003108)]),
  (89788508223769, [(6,0x4060400414080014a002012400014808081120)]),
  (93119456820001, [(8,0x86201001810800510004142002050420012400014808101108)]),
  (48176786164516, [(8,0x86200005820008540000344004048404012080014480401108)]),
  (10708036191273, [(3,0x98800405100011220)]),
  (47980074386096, [(4,0x160800114808004820041110)]),
  (64676503754039, [(3,0x38404005020005280)]),
  (22802051783609, [(6,0x200620008150080050200112400024480003110)]),
  (23315969246781, [(3,0x418080405100801220)]),
  (72189983036480, [(3,0x818200085040011208)]),
  (74079669537101, [(3,0x20018802005080021110)]),
  (90995414916071, [(4,0x40051008012200104820401110)]),
  (90996354440078, [(3,0x118800015100021110)])]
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
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 3076]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 3076] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_3076


namespace E19OutsideThreePart52_772_2306_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (36011642983045, [(10,0x262000098200026020081480080508020141000150202014020014a00401202)]),
  (91577598880902, [(11,0x41880110604004180801050820014080015008201280000c8810012108004820003202)]),
  (10008261036808, [(11,0x388008060100094800025080009410020501000328020048810012102004820801202)]),
  (757025253641, [(7,0x101808001508080141020050100052800104880041210)]),
  (108588534719374, [(5,0x118040015008041280000c880081208)]),
  (73128873275535, [(3,0x38080015010101202)]),
  (50966968798608, [(8,0x1602008980420052000054080024a000212200404840009202)]),
  (79920845374358, [(10,0x4206081001810400601020148000450100814022004a000052202004840801202)]),
  (80078821285912, [(5,0x100182000152000214040085008101208)]),
  (1448087243556, [(3,0x218100205010401208)]),
  (65265140779694, [(4,0x20060800054080024a00081210)]),
  (90366786454962, [(3,0x818100805200021208)]),
  (33300526445259, [(3,0x4018202005040101208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_4416


namespace E19OutsideThreePart52_772_2306_4624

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_4624


namespace E19OutsideThreePart52_772_2306_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_4736


namespace E19OutsideThreePart52_772_2306_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_5128


namespace E19OutsideThreePart52_772_2306_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_5184


namespace E19OutsideThreePart52_772_2306_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_5376


namespace E19OutsideThreePart52_772_2306_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_6148


namespace E19OutsideThreePart52_772_2306_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_6176


namespace E19OutsideThreePart52_772_2306_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2306, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2306, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2306_6656


namespace E19OutsideThreePart52_772_2562_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (109797090798083, [(11,0x388040060800038040105400041480002510004142008050084012801004880081208)]),
  (24520019516548, [(6,0x4610008182004054002014200105010009280)]),
  (20110416970886, [(11,0x419000806200081820080520004142080050202012800104900003220000c840003208)]),
  (41988753238281, [(11,0x58401006080101808200508080140820050108014020104a000412400104880041210)]),
  (12217801113868, [(11,0x99000086200021820100602002180400254020014200804a002012408004880201208)]),
  (2975562732301, [(10,0x1006400005880080601020144000850202014020024a000092400024880009210)]),
  (74023839180943, [(10,0xe080003808000e010081500200508000540440050080052401004842001208)]),
  (57759274678673, [(8,0x4006400005880004601010148000450102012800804900041208)]),
  (10325158174866, [(9,0x419000106200021808100520040140410050082012400304880021208)]),
  (36397735690259, [(5,0x384020052001014200084880005208)]),
  (110878897572758, [(6,0x4610000980408052000414022004840081208)]),
  (55241238354583, [(3,0x10018080405200009210)]),
  (10755540931224, [(10,0x40064010018801006101001820040602040144008050800214042004840003208)]),
  (13798257300260, [(3,0x21808000d100101280)]),
  (76280948376102, [(3,0x4018040085100041210)]),
  (72370881659945, [(3,0x98800085400401210)]),
  (30048232735276, [(4,0x20061000055000024880041210)]),
  (79428310338609, [(3,0x1018082005100401220)]),
  (81682004053179, [(3,0x98408005401001208)])]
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_3088


namespace E19OutsideThreePart52_772_2562_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (20013818718977, [(10,0x4064010018108005200081440000d02000528080049000112200014840005208)]),
  (2829615760386, [(10,0x80061002018100406010081500100520040140808050104014020044880003210)]),
  (36614647127172, [(7,0x11840100604008180404454000094808005009001208)]),
  (2551658318085, [(8,0x16400801880002601020141008050102014020104880041208)]),
  (72885903065734, [(10,0x1006200801840010504200140801050102012802104900003220000c840003208)]),
  (36977727320711, [(11,0x988002060220018041005400401408000d01040140201049010012204004840081208)]),
  (20453617306376, [(8,0x8060108014400045020021402000ca010012204004841001208)]),
  (15600474171657, [(8,0x2006400101808a00504080140420050080412800104900041220)]),
  (76705217221899, [(11,0x20019000406200009810040601002148000451000814020014a000032400014880005208)]),
  (31474210605969, [(6,0x400640008184004050100214020014a00201240)]),
  (1534155169938, [(11,0x418100086020005804100520040141000150102012804004900041220000c840021208)]),
  (21004572901395, [(4,0x1064000214040085008009210)]),
  (10809303499416, [(7,0x40184004060200098040805400401440000ca00003220)]),
  (50303869201567, [(3,0x4018102005010005220)]),
  (22404904669862, [(4,0x162008018080085100041210)]),
  (30054675186220, [(4,0x860400055000104a00041240)])]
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_3104


namespace E19OutsideThreePart52_772_2562_3328

private def tables : List (Nat × List (Nat × Nat)) := [
  (73820441549824, [(11,0x80188020060808018082006010081480100508040141040050090012404004880201210)]),
  (24584939645443, [(11,0x388040060800038040105200801440010508004141008050084012801004880081208)]),
  (2517157184646, [(12,0x9062000818201006040041804080520004142080050202012802104900003220000c840003208)]),
  (94765311371529, [(6,0x1610010180880050400412800104880801208)]),
  (12207005565196, [(7,0x3840008602008144002050802012808004880201208)]),
  (73369098245006, [(3,0x1018400205020003220)]),
  (91683670950031, [(9,0x41880000e08000380800950110014020404a000052402004880401210)]),
  (83048042056081, [(7,0x81840400608010148000450102012801004880041208)]),
  (53989921734675, [(5,0x384080050200214020014a00005208)]),
  (11703805566996, [(3,0x8018800405010005208)]),
  (88888656352150, [(9,0x11840400604000980408052000814022004a000112402004880801210)]),
  (90356882487959, [(3,0x118108005010005220)]),
  (82652941541657, [(4,0x4060408014040014a00201240)]),
  (6322741390495, [(9,0x20018201006040009804400510080140420050080052201004840003208)]),
  (27490559990306, [(4,0x2061000034200105010401210)]),
  (92498770940582, [(3,0x58800085100041210)]),
  (105795919881265, [(5,0x4181004060208014401004a00041210)]),
  (38488317725636, [(3,0x11840000d020005210)])]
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
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 3328]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 3328] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_3328


namespace E19OutsideThreePart52_772_2562_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_4616


namespace E19OutsideThreePart52_772_2562_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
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
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_4672


namespace E19OutsideThreePart52_772_2562_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_5128


namespace E19OutsideThreePart52_772_2562_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_5184


namespace E19OutsideThreePart52_772_2562_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_6152


namespace E19OutsideThreePart52_772_2562_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_6208


namespace E19OutsideThreePart52_772_2562_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2562, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2562, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2562_7168


namespace E19OutsideThreePart52_772_2592_3074

private def tables : List (Nat × List (Nat × Nat)) := [
  (33381032667651, [(6,0xe01004150000251000414200105040401280)]),
  (18371800813956, [(6,0x4610040181004454002014202005020009280)]),
  (27700999047815, [(9,0x219000086200021808008601040150008050800054101005020041240)]),
  (22652792605448, [(8,0x106040201804000d2008014400405080081404000ca01001240)]),
  (109221096171663, [(9,0x401810000e021001500080510080142040050400254040404a00005240)]),
  (82773164210577, [(10,0x40064000118040405200081440040508010141004050200114040804a00201240)]),
  (19605396545560, [(5,0x588004060200054800085010003240)]),
  (46267711729949, [(3,0x98108005021001240)]),
  (12684552908853, [(4,0x8006100003410000d010201280)])]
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 3074]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 3074] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_3074


namespace E19OutsideThreePart52_772_2592_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (97534759240068, [(7,0x401810010601008180200454002014208005008003240)]),
  (110269298279558, [(3,0x4018100405010041240)]),
  (38627797447303, [(12,0x200640200180404060084015001005100201420001504040140810050104014020024a00041240)]),
  (107959450904841, [(7,0x101808200508080141020050108014020104a00041240)]),
  (73780193591564, [(3,0x218080205400201240)]),
  (38852351994255, [(8,0x1006040003808400540020144020050800054040025008101280)]),
  (40870978216217, [(4,0x4060400414080014a00201240)]),
  (14882736491300, [(6,0xe10002150020050400094080025008121280)]),
  (29967652821163, [(3,0x58400205010101280)]),
  (62916476339249, [(3,0x218400045080401280)])]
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
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [(5,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_3200


namespace E19OutsideThreePart52_772_2592_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_4736


namespace E19OutsideThreePart52_772_2592_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_5122


namespace E19OutsideThreePart52_772_2592_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_5136


namespace E19OutsideThreePart52_772_2592_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_5376


namespace E19OutsideThreePart52_772_2592_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_6152


namespace E19OutsideThreePart52_772_2592_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 2592, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 2592, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_2592_6272


namespace E19OutsideThreePart52_772_3074_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_5124


namespace E19OutsideThreePart52_772_3074_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_5152


namespace E19OutsideThreePart52_772_3074_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_5376


namespace E19OutsideThreePart52_772_3074_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_6148


namespace E19OutsideThreePart52_772_3074_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_6176


namespace E19OutsideThreePart52_772_3074_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3074, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3074, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3074_6400


namespace E19OutsideThreePart52_772_3104_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3104, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3104, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3104_5376


namespace E19OutsideThreePart52_772_3104_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3104, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3104, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3104_6148


namespace E19OutsideThreePart52_772_3104_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3104, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3104, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3104_6208


namespace E19OutsideThreePart52_772_3104_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3104, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3104, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3104_6656


namespace E19OutsideThreePart52_772_3200_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3200, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3200, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3200_6152


namespace E19OutsideThreePart52_772_3200_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 772, 3200, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 772, 3200, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_772_3200_6208

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 772, 1312, 2066], [52, 772, 1312, 2120], [52, 772, 1312, 2128], [52, 772, 1312, 2240], [52, 772, 1312, 2562], [52, 772, 1312, 2568], [52, 772, 1312, 2576], [52, 772, 1312, 3076], [52, 772, 1312, 3200], [52, 772, 1312, 6152], [52, 772, 1312, 6208], [52, 772, 1312, 6656], [52, 772, 2116, 2306], [52, 772, 2116, 2568], [52, 772, 2116, 2576], [52, 772, 2116, 3074], [52, 772, 2116, 3328], [52, 772, 2116, 4228], [52, 772, 2116, 4288], [52, 772, 2116, 4360], [52, 772, 2116, 4384], [52, 772, 2116, 4616], [52, 772, 2116, 4736], [52, 772, 2116, 5128], [52, 772, 2116, 5248], [52, 772, 2116, 6152], [52, 772, 2116, 6272], [52, 772, 2116, 7168], [52, 772, 2192, 2306], [52, 772, 2192, 2312], [52, 772, 2192, 2592], [52, 772, 2192, 3080], [52, 772, 2192, 4288], [52, 772, 2192, 4360], [52, 772, 2192, 4624], [52, 772, 2192, 4640], [52, 772, 2192, 5124], [52, 772, 2192, 5136], [52, 772, 2192, 5184], [52, 772, 2192, 6152], [52, 772, 2192, 6400], [52, 772, 2306, 2568], [52, 772, 2306, 2576], [52, 772, 2306, 3076], [52, 772, 2306, 4416], [52, 772, 2306, 4624], [52, 772, 2306, 4736], [52, 772, 2306, 5128], [52, 772, 2306, 5184], [52, 772, 2306, 5376], [52, 772, 2306, 6148], [52, 772, 2306, 6176], [52, 772, 2306, 6656], [52, 772, 2562, 3088], [52, 772, 2562, 3104], [52, 772, 2562, 3328], [52, 772, 2562, 4616], [52, 772, 2562, 4672], [52, 772, 2562, 5128], [52, 772, 2562, 5184], [52, 772, 2562, 6152], [52, 772, 2562, 6208], [52, 772, 2562, 7168], [52, 772, 2592, 3074], [52, 772, 2592, 3200], [52, 772, 2592, 4736], [52, 772, 2592, 5122], [52, 772, 2592, 5136], [52, 772, 2592, 5376], [52, 772, 2592, 6152], [52, 772, 2592, 6272], [52, 772, 3074, 5124], [52, 772, 3074, 5152], [52, 772, 3074, 5376], [52, 772, 3074, 6148], [52, 772, 3074, 6176], [52, 772, 3074, 6400], [52, 772, 3104, 5376], [52, 772, 3104, 6148], [52, 772, 3104, 6208], [52, 772, 3104, 6656], [52, 772, 3200, 6152], [52, 772, 3200, 6208]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_772_1312_2066.close
  · exact E19OutsideThreePart52_772_1312_2120.close
  · exact E19OutsideThreePart52_772_1312_2128.close
  · exact E19OutsideThreePart52_772_1312_2240.close
  · exact E19OutsideThreePart52_772_1312_2562.close
  · exact E19OutsideThreePart52_772_1312_2568.close
  · exact E19OutsideThreePart52_772_1312_2576.close
  · exact E19OutsideThreePart52_772_1312_3076.close
  · exact E19OutsideThreePart52_772_1312_3200.close
  · exact E19OutsideThreePart52_772_1312_6152.close
  · exact E19OutsideThreePart52_772_1312_6208.close
  · exact E19OutsideThreePart52_772_1312_6656.close
  · exact E19OutsideThreePart52_772_2116_2306.close
  · exact E19OutsideThreePart52_772_2116_2568.close
  · exact E19OutsideThreePart52_772_2116_2576.close
  · exact E19OutsideThreePart52_772_2116_3074.close
  · exact E19OutsideThreePart52_772_2116_3328.close
  · exact E19OutsideThreePart52_772_2116_4228.close
  · exact E19OutsideThreePart52_772_2116_4288.close
  · exact E19OutsideThreePart52_772_2116_4360.close
  · exact E19OutsideThreePart52_772_2116_4384.close
  · exact E19OutsideThreePart52_772_2116_4616.close
  · exact E19OutsideThreePart52_772_2116_4736.close
  · exact E19OutsideThreePart52_772_2116_5128.close
  · exact E19OutsideThreePart52_772_2116_5248.close
  · exact E19OutsideThreePart52_772_2116_6152.close
  · exact E19OutsideThreePart52_772_2116_6272.close
  · exact E19OutsideThreePart52_772_2116_7168.close
  · exact E19OutsideThreePart52_772_2192_2306.close
  · exact E19OutsideThreePart52_772_2192_2312.close
  · exact E19OutsideThreePart52_772_2192_2592.close
  · exact E19OutsideThreePart52_772_2192_3080.close
  · exact E19OutsideThreePart52_772_2192_4288.close
  · exact E19OutsideThreePart52_772_2192_4360.close
  · exact E19OutsideThreePart52_772_2192_4624.close
  · exact E19OutsideThreePart52_772_2192_4640.close
  · exact E19OutsideThreePart52_772_2192_5124.close
  · exact E19OutsideThreePart52_772_2192_5136.close
  · exact E19OutsideThreePart52_772_2192_5184.close
  · exact E19OutsideThreePart52_772_2192_6152.close
  · exact E19OutsideThreePart52_772_2192_6400.close
  · exact E19OutsideThreePart52_772_2306_2568.close
  · exact E19OutsideThreePart52_772_2306_2576.close
  · exact E19OutsideThreePart52_772_2306_3076.close
  · exact E19OutsideThreePart52_772_2306_4416.close
  · exact E19OutsideThreePart52_772_2306_4624.close
  · exact E19OutsideThreePart52_772_2306_4736.close
  · exact E19OutsideThreePart52_772_2306_5128.close
  · exact E19OutsideThreePart52_772_2306_5184.close
  · exact E19OutsideThreePart52_772_2306_5376.close
  · exact E19OutsideThreePart52_772_2306_6148.close
  · exact E19OutsideThreePart52_772_2306_6176.close
  · exact E19OutsideThreePart52_772_2306_6656.close
  · exact E19OutsideThreePart52_772_2562_3088.close
  · exact E19OutsideThreePart52_772_2562_3104.close
  · exact E19OutsideThreePart52_772_2562_3328.close
  · exact E19OutsideThreePart52_772_2562_4616.close
  · exact E19OutsideThreePart52_772_2562_4672.close
  · exact E19OutsideThreePart52_772_2562_5128.close
  · exact E19OutsideThreePart52_772_2562_5184.close
  · exact E19OutsideThreePart52_772_2562_6152.close
  · exact E19OutsideThreePart52_772_2562_6208.close
  · exact E19OutsideThreePart52_772_2562_7168.close
  · exact E19OutsideThreePart52_772_2592_3074.close
  · exact E19OutsideThreePart52_772_2592_3200.close
  · exact E19OutsideThreePart52_772_2592_4736.close
  · exact E19OutsideThreePart52_772_2592_5122.close
  · exact E19OutsideThreePart52_772_2592_5136.close
  · exact E19OutsideThreePart52_772_2592_5376.close
  · exact E19OutsideThreePart52_772_2592_6152.close
  · exact E19OutsideThreePart52_772_2592_6272.close
  · exact E19OutsideThreePart52_772_3074_5124.close
  · exact E19OutsideThreePart52_772_3074_5152.close
  · exact E19OutsideThreePart52_772_3074_5376.close
  · exact E19OutsideThreePart52_772_3074_6148.close
  · exact E19OutsideThreePart52_772_3074_6176.close
  · exact E19OutsideThreePart52_772_3074_6400.close
  · exact E19OutsideThreePart52_772_3104_5376.close
  · exact E19OutsideThreePart52_772_3104_6148.close
  · exact E19OutsideThreePart52_772_3104_6208.close
  · exact E19OutsideThreePart52_772_3104_6656.close
  · exact E19OutsideThreePart52_772_3200_6152.close
  · exact E19OutsideThreePart52_772_3200_6208.close

/-! Erdős 19 degree-five star branch. -/
