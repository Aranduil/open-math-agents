import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

import Mathlib.Data.List.OfFn

/-! Reduce the case with at least two quads using the ordered three-block color class. -/

section
/- A finite certificate for the normalized C00 large-block configurations.
The input conditions are expressed using vertex and unordered-pair masks.
The fourteen colorings are positive witnesses. The checker generates the
admissible configurations independently of the Python enumeration. -/

namespace C00OtherThreeProof_NormalizedCertificate

private structure Block where
  vertices : Nat
  edges : Nat
  deriving DecidableEq

private def edge (a b : Nat) : Nat := 1 <<< (12 * min a b + max a b)

private def pairMasks (vs : List Nat) : List Nat :=
  vs.flatMap fun u => vs.filterMap fun v => if u < v then some (edge u v) else none

private def block (vs : List Nat) : Block where
  vertices := vs.foldl (fun s v => s ||| (1 <<< v)) 0
  edges := (pairMasks vs).foldl (· ||| ·) 0

private abbrev Raw := List (List Nat) × List (List Nat)

private def W : List Nat := List.range 5
private def W012 : List Nat := List.range 3

private def W34 : List Nat := [3, 4]
private def positivePartners : List Nat := [1, 2, 3, 4]
private def shifts : List Nat := [1, 2]

private def allPairs (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.filterMap fun b => if a < b then some [a, b] else none

private def triplesFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => xs.flatMap fun b => xs.filterMap fun c =>
    if a < b && b < c then some [a, b, c] else none

private def quadsFrom (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun a => (triplesFrom xs).filterMap fun bs =>
    if a < bs.head! then some (a :: bs) else none

private def triples : List Block := [
  ⟨7, 0x4006⟩,
  ⟨11, 0x800a⟩,
  ⟨19, 0x10012⟩,
  ⟨35, 0x20022⟩,
  ⟨67, 0x40042⟩,
  ⟨131, 0x80082⟩,
  ⟨259, 0x100102⟩,
  ⟨515, 0x200202⟩,
  ⟨1027, 0x400402⟩,
  ⟨13, 0x800000c⟩,
  ⟨21, 0x10000014⟩,
  ⟨37, 0x20000024⟩,
  ⟨69, 0x40000044⟩,
  ⟨133, 0x80000084⟩,
  ⟨261, 0x100000104⟩,
  ⟨517, 0x200000204⟩,
  ⟨1029, 0x400000404⟩,
  ⟨25, 0x10000000018⟩,
  ⟨41, 0x20000000028⟩,
  ⟨73, 0x40000000048⟩,
  ⟨137, 0x80000000088⟩,
  ⟨265, 0x100000000108⟩,
  ⟨521, 0x200000000208⟩,
  ⟨1033, 0x400000000408⟩,
  ⟨49, 0x20000000000030⟩,
  ⟨81, 0x40000000000050⟩,
  ⟨145, 0x80000000000090⟩,
  ⟨273, 0x100000000000110⟩,
  ⟨529, 0x200000000000210⟩,
  ⟨1041, 0x400000000000410⟩,
  ⟨97, 0x40000000000000060⟩,
  ⟨161, 0x800000000000000a0⟩,
  ⟨289, 0x100000000000000120⟩,
  ⟨545, 0x200000000000000220⟩,
  ⟨1057, 0x400000000000000420⟩,
  ⟨193, 0x800000000000000000c0⟩,
  ⟨321, 0x100000000000000000140⟩,
  ⟨577, 0x200000000000000000240⟩,
  ⟨1089, 0x400000000000000000440⟩,
  ⟨385, 0x100000000000000000000180⟩,
  ⟨641, 0x200000000000000000000280⟩,
  ⟨1153, 0x400000000000000000000480⟩,
  ⟨769, 0x200000000000000000000000300⟩,
  ⟨1281, 0x400000000000000000000000500⟩,
  ⟨1537, 0x400000000000000000000000000600⟩,
  ⟨14, 0x800c000⟩,
  ⟨22, 0x10014000⟩,
  ⟨38, 0x20024000⟩,
  ⟨70, 0x40044000⟩,
  ⟨134, 0x80084000⟩,
  ⟨262, 0x100104000⟩,
  ⟨518, 0x200204000⟩,
  ⟨1030, 0x400404000⟩,
  ⟨26, 0x10000018000⟩,
  ⟨42, 0x20000028000⟩,
  ⟨74, 0x40000048000⟩,
  ⟨138, 0x80000088000⟩,
  ⟨266, 0x100000108000⟩,
  ⟨522, 0x200000208000⟩,
  ⟨1034, 0x400000408000⟩,
  ⟨50, 0x20000000030000⟩,
  ⟨82, 0x40000000050000⟩,
  ⟨146, 0x80000000090000⟩,
  ⟨274, 0x100000000110000⟩,
  ⟨530, 0x200000000210000⟩,
  ⟨1042, 0x400000000410000⟩,
  ⟨98, 0x40000000000060000⟩,
  ⟨162, 0x800000000000a0000⟩,
  ⟨290, 0x100000000000120000⟩,
  ⟨546, 0x200000000000220000⟩,
  ⟨1058, 0x400000000000420000⟩,
  ⟨194, 0x800000000000000c0000⟩,
  ⟨322, 0x100000000000000140000⟩,
  ⟨578, 0x200000000000000240000⟩,
  ⟨1090, 0x400000000000000440000⟩,
  ⟨386, 0x100000000000000000180000⟩,
  ⟨642, 0x200000000000000000280000⟩,
  ⟨1154, 0x400000000000000000480000⟩,
  ⟨770, 0x200000000000000000000300000⟩,
  ⟨1282, 0x400000000000000000000500000⟩,
  ⟨1538, 0x400000000000000000000000600000⟩,
  ⟨28, 0x10018000000⟩,
  ⟨44, 0x20028000000⟩,
  ⟨76, 0x40048000000⟩,
  ⟨140, 0x80088000000⟩,
  ⟨268, 0x100108000000⟩,
  ⟨524, 0x200208000000⟩,
  ⟨1036, 0x400408000000⟩,
  ⟨52, 0x20000030000000⟩,
  ⟨84, 0x40000050000000⟩,
  ⟨148, 0x80000090000000⟩,
  ⟨276, 0x100000110000000⟩,
  ⟨532, 0x200000210000000⟩,
  ⟨1044, 0x400000410000000⟩,
  ⟨100, 0x40000000060000000⟩,
  ⟨164, 0x800000000a0000000⟩,
  ⟨292, 0x100000000120000000⟩,
  ⟨548, 0x200000000220000000⟩,
  ⟨1060, 0x400000000420000000⟩,
  ⟨196, 0x800000000000c0000000⟩,
  ⟨324, 0x100000000000140000000⟩,
  ⟨580, 0x200000000000240000000⟩,
  ⟨1092, 0x400000000000440000000⟩,
  ⟨388, 0x100000000000000180000000⟩,
  ⟨644, 0x200000000000000280000000⟩,
  ⟨1156, 0x400000000000000480000000⟩,
  ⟨772, 0x200000000000000000300000000⟩,
  ⟨1284, 0x400000000000000000500000000⟩,
  ⟨1540, 0x400000000000000000000600000000⟩,
  ⟨56, 0x20030000000000⟩,
  ⟨88, 0x40050000000000⟩,
  ⟨152, 0x80090000000000⟩,
  ⟨280, 0x100110000000000⟩,
  ⟨536, 0x200210000000000⟩,
  ⟨1048, 0x400410000000000⟩,
  ⟨104, 0x40000060000000000⟩,
  ⟨168, 0x800000a0000000000⟩,
  ⟨296, 0x100000120000000000⟩,
  ⟨552, 0x200000220000000000⟩,
  ⟨1064, 0x400000420000000000⟩,
  ⟨200, 0x800000000c0000000000⟩,
  ⟨328, 0x100000000140000000000⟩,
  ⟨584, 0x200000000240000000000⟩,
  ⟨1096, 0x400000000440000000000⟩,
  ⟨392, 0x100000000000180000000000⟩,
  ⟨648, 0x200000000000280000000000⟩,
  ⟨1160, 0x400000000000480000000000⟩,
  ⟨776, 0x200000000000000300000000000⟩,
  ⟨1288, 0x400000000000000500000000000⟩,
  ⟨1544, 0x400000000000000000600000000000⟩,
  ⟨112, 0x40060000000000000⟩,
  ⟨176, 0x800a0000000000000⟩,
  ⟨304, 0x100120000000000000⟩,
  ⟨560, 0x200220000000000000⟩,
  ⟨1072, 0x400420000000000000⟩,
  ⟨208, 0x800000c0000000000000⟩,
  ⟨336, 0x100000140000000000000⟩,
  ⟨592, 0x200000240000000000000⟩,
  ⟨1104, 0x400000440000000000000⟩,
  ⟨400, 0x100000000180000000000000⟩,
  ⟨656, 0x200000000280000000000000⟩,
  ⟨1168, 0x400000000480000000000000⟩,
  ⟨784, 0x200000000000300000000000000⟩,
  ⟨1296, 0x400000000000500000000000000⟩,
  ⟨1552, 0x400000000000000600000000000000⟩,
  ⟨224, 0x800c0000000000000000⟩,
  ⟨352, 0x100140000000000000000⟩,
  ⟨608, 0x200240000000000000000⟩,
  ⟨1120, 0x400440000000000000000⟩,
  ⟨416, 0x100000180000000000000000⟩,
  ⟨672, 0x200000280000000000000000⟩,
  ⟨1184, 0x400000480000000000000000⟩,
  ⟨800, 0x200000000300000000000000000⟩,
  ⟨1312, 0x400000000500000000000000000⟩,
  ⟨1568, 0x400000000000600000000000000000⟩,
  ⟨448, 0x100180000000000000000000⟩,
  ⟨704, 0x200280000000000000000000⟩,
  ⟨1216, 0x400480000000000000000000⟩,
  ⟨832, 0x200000300000000000000000000⟩,
  ⟨1344, 0x400000500000000000000000000⟩,
  ⟨1600, 0x400000000600000000000000000000⟩,
  ⟨896, 0x200300000000000000000000000⟩,
  ⟨1408, 0x400500000000000000000000000⟩,
  ⟨1664, 0x400000600000000000000000000000⟩,
  ⟨1792, 0x400600000000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem triples_eq : triples = (triplesFrom (List.range 11)).map block := by
  decide +kernel
private def quads : List Block := [
  ⟨15, 0x800c00e⟩,
  ⟨23, 0x10014016⟩,
  ⟨39, 0x20024026⟩,
  ⟨71, 0x40044046⟩,
  ⟨135, 0x80084086⟩,
  ⟨263, 0x100104106⟩,
  ⟨519, 0x200204206⟩,
  ⟨1031, 0x400404406⟩,
  ⟨27, 0x1000001801a⟩,
  ⟨43, 0x2000002802a⟩,
  ⟨75, 0x4000004804a⟩,
  ⟨139, 0x8000008808a⟩,
  ⟨267, 0x10000010810a⟩,
  ⟨523, 0x20000020820a⟩,
  ⟨1035, 0x40000040840a⟩,
  ⟨51, 0x20000000030032⟩,
  ⟨83, 0x40000000050052⟩,
  ⟨147, 0x80000000090092⟩,
  ⟨275, 0x100000000110112⟩,
  ⟨531, 0x200000000210212⟩,
  ⟨1043, 0x400000000410412⟩,
  ⟨99, 0x40000000000060062⟩,
  ⟨163, 0x800000000000a00a2⟩,
  ⟨291, 0x100000000000120122⟩,
  ⟨547, 0x200000000000220222⟩,
  ⟨1059, 0x400000000000420422⟩,
  ⟨195, 0x800000000000000c00c2⟩,
  ⟨323, 0x100000000000000140142⟩,
  ⟨579, 0x200000000000000240242⟩,
  ⟨1091, 0x400000000000000440442⟩,
  ⟨387, 0x100000000000000000180182⟩,
  ⟨643, 0x200000000000000000280282⟩,
  ⟨1155, 0x400000000000000000480482⟩,
  ⟨771, 0x200000000000000000000300302⟩,
  ⟨1283, 0x400000000000000000000500502⟩,
  ⟨1539, 0x400000000000000000000000600602⟩,
  ⟨29, 0x1001800001c⟩,
  ⟨45, 0x2002800002c⟩,
  ⟨77, 0x4004800004c⟩,
  ⟨141, 0x8008800008c⟩,
  ⟨269, 0x10010800010c⟩,
  ⟨525, 0x20020800020c⟩,
  ⟨1037, 0x40040800040c⟩,
  ⟨53, 0x20000030000034⟩,
  ⟨85, 0x40000050000054⟩,
  ⟨149, 0x80000090000094⟩,
  ⟨277, 0x100000110000114⟩,
  ⟨533, 0x200000210000214⟩,
  ⟨1045, 0x400000410000414⟩,
  ⟨101, 0x40000000060000064⟩,
  ⟨165, 0x800000000a00000a4⟩,
  ⟨293, 0x100000000120000124⟩,
  ⟨549, 0x200000000220000224⟩,
  ⟨1061, 0x400000000420000424⟩,
  ⟨197, 0x800000000000c00000c4⟩,
  ⟨325, 0x100000000000140000144⟩,
  ⟨581, 0x200000000000240000244⟩,
  ⟨1093, 0x400000000000440000444⟩,
  ⟨389, 0x100000000000000180000184⟩,
  ⟨645, 0x200000000000000280000284⟩,
  ⟨1157, 0x400000000000000480000484⟩,
  ⟨773, 0x200000000000000000300000304⟩,
  ⟨1285, 0x400000000000000000500000504⟩,
  ⟨1541, 0x400000000000000000000600000604⟩,
  ⟨57, 0x20030000000038⟩,
  ⟨89, 0x40050000000058⟩,
  ⟨153, 0x80090000000098⟩,
  ⟨281, 0x100110000000118⟩,
  ⟨537, 0x200210000000218⟩,
  ⟨1049, 0x400410000000418⟩,
  ⟨105, 0x40000060000000068⟩,
  ⟨169, 0x800000a00000000a8⟩,
  ⟨297, 0x100000120000000128⟩,
  ⟨553, 0x200000220000000228⟩,
  ⟨1065, 0x400000420000000428⟩,
  ⟨201, 0x800000000c00000000c8⟩,
  ⟨329, 0x100000000140000000148⟩,
  ⟨585, 0x200000000240000000248⟩,
  ⟨1097, 0x400000000440000000448⟩,
  ⟨393, 0x100000000000180000000188⟩,
  ⟨649, 0x200000000000280000000288⟩,
  ⟨1161, 0x400000000000480000000488⟩,
  ⟨777, 0x200000000000000300000000308⟩,
  ⟨1289, 0x400000000000000500000000508⟩,
  ⟨1545, 0x400000000000000000600000000608⟩,
  ⟨113, 0x40060000000000070⟩,
  ⟨177, 0x800a00000000000b0⟩,
  ⟨305, 0x100120000000000130⟩,
  ⟨561, 0x200220000000000230⟩,
  ⟨1073, 0x400420000000000430⟩,
  ⟨209, 0x800000c00000000000d0⟩,
  ⟨337, 0x100000140000000000150⟩,
  ⟨593, 0x200000240000000000250⟩,
  ⟨1105, 0x400000440000000000450⟩,
  ⟨401, 0x100000000180000000000190⟩,
  ⟨657, 0x200000000280000000000290⟩,
  ⟨1169, 0x400000000480000000000490⟩,
  ⟨785, 0x200000000000300000000000310⟩,
  ⟨1297, 0x400000000000500000000000510⟩,
  ⟨1553, 0x400000000000000600000000000610⟩,
  ⟨225, 0x800c00000000000000e0⟩,
  ⟨353, 0x100140000000000000160⟩,
  ⟨609, 0x200240000000000000260⟩,
  ⟨1121, 0x400440000000000000460⟩,
  ⟨417, 0x1000001800000000000001a0⟩,
  ⟨673, 0x2000002800000000000002a0⟩,
  ⟨1185, 0x4000004800000000000004a0⟩,
  ⟨801, 0x200000000300000000000000320⟩,
  ⟨1313, 0x400000000500000000000000520⟩,
  ⟨1569, 0x400000000000600000000000000620⟩,
  ⟨449, 0x1001800000000000000001c0⟩,
  ⟨705, 0x2002800000000000000002c0⟩,
  ⟨1217, 0x4004800000000000000004c0⟩,
  ⟨833, 0x200000300000000000000000340⟩,
  ⟨1345, 0x400000500000000000000000540⟩,
  ⟨1601, 0x400000000600000000000000000640⟩,
  ⟨897, 0x200300000000000000000000380⟩,
  ⟨1409, 0x400500000000000000000000580⟩,
  ⟨1665, 0x400000600000000000000000000680⟩,
  ⟨1793, 0x400600000000000000000000000700⟩,
  ⟨30, 0x1001801c000⟩,
  ⟨46, 0x2002802c000⟩,
  ⟨78, 0x4004804c000⟩,
  ⟨142, 0x8008808c000⟩,
  ⟨270, 0x10010810c000⟩,
  ⟨526, 0x20020820c000⟩,
  ⟨1038, 0x40040840c000⟩,
  ⟨54, 0x20000030034000⟩,
  ⟨86, 0x40000050054000⟩,
  ⟨150, 0x80000090094000⟩,
  ⟨278, 0x100000110114000⟩,
  ⟨534, 0x200000210214000⟩,
  ⟨1046, 0x400000410414000⟩,
  ⟨102, 0x40000000060064000⟩,
  ⟨166, 0x800000000a00a4000⟩,
  ⟨294, 0x100000000120124000⟩,
  ⟨550, 0x200000000220224000⟩,
  ⟨1062, 0x400000000420424000⟩,
  ⟨198, 0x800000000000c00c4000⟩,
  ⟨326, 0x100000000000140144000⟩,
  ⟨582, 0x200000000000240244000⟩,
  ⟨1094, 0x400000000000440444000⟩,
  ⟨390, 0x100000000000000180184000⟩,
  ⟨646, 0x200000000000000280284000⟩,
  ⟨1158, 0x400000000000000480484000⟩,
  ⟨774, 0x200000000000000000300304000⟩,
  ⟨1286, 0x400000000000000000500504000⟩,
  ⟨1542, 0x400000000000000000000600604000⟩,
  ⟨58, 0x20030000038000⟩,
  ⟨90, 0x40050000058000⟩,
  ⟨154, 0x80090000098000⟩,
  ⟨282, 0x100110000118000⟩,
  ⟨538, 0x200210000218000⟩,
  ⟨1050, 0x400410000418000⟩,
  ⟨106, 0x40000060000068000⟩,
  ⟨170, 0x800000a00000a8000⟩,
  ⟨298, 0x100000120000128000⟩,
  ⟨554, 0x200000220000228000⟩,
  ⟨1066, 0x400000420000428000⟩,
  ⟨202, 0x800000000c00000c8000⟩,
  ⟨330, 0x100000000140000148000⟩,
  ⟨586, 0x200000000240000248000⟩,
  ⟨1098, 0x400000000440000448000⟩,
  ⟨394, 0x100000000000180000188000⟩,
  ⟨650, 0x200000000000280000288000⟩,
  ⟨1162, 0x400000000000480000488000⟩,
  ⟨778, 0x200000000000000300000308000⟩,
  ⟨1290, 0x400000000000000500000508000⟩,
  ⟨1546, 0x400000000000000000600000608000⟩,
  ⟨114, 0x40060000000070000⟩,
  ⟨178, 0x800a00000000b0000⟩,
  ⟨306, 0x100120000000130000⟩,
  ⟨562, 0x200220000000230000⟩,
  ⟨1074, 0x400420000000430000⟩,
  ⟨210, 0x800000c00000000d0000⟩,
  ⟨338, 0x100000140000000150000⟩,
  ⟨594, 0x200000240000000250000⟩,
  ⟨1106, 0x400000440000000450000⟩,
  ⟨402, 0x100000000180000000190000⟩,
  ⟨658, 0x200000000280000000290000⟩,
  ⟨1170, 0x400000000480000000490000⟩,
  ⟨786, 0x200000000000300000000310000⟩,
  ⟨1298, 0x400000000000500000000510000⟩,
  ⟨1554, 0x400000000000000600000000610000⟩,
  ⟨226, 0x800c00000000000e0000⟩,
  ⟨354, 0x100140000000000160000⟩,
  ⟨610, 0x200240000000000260000⟩,
  ⟨1122, 0x400440000000000460000⟩,
  ⟨418, 0x1000001800000000001a0000⟩,
  ⟨674, 0x2000002800000000002a0000⟩,
  ⟨1186, 0x4000004800000000004a0000⟩,
  ⟨802, 0x200000000300000000000320000⟩,
  ⟨1314, 0x400000000500000000000520000⟩,
  ⟨1570, 0x400000000000600000000000620000⟩,
  ⟨450, 0x1001800000000000001c0000⟩,
  ⟨706, 0x2002800000000000002c0000⟩,
  ⟨1218, 0x4004800000000000004c0000⟩,
  ⟨834, 0x200000300000000000000340000⟩,
  ⟨1346, 0x400000500000000000000540000⟩,
  ⟨1602, 0x400000000600000000000000640000⟩,
  ⟨898, 0x200300000000000000000380000⟩,
  ⟨1410, 0x400500000000000000000580000⟩,
  ⟨1666, 0x400000600000000000000000680000⟩,
  ⟨1794, 0x400600000000000000000000700000⟩,
  ⟨60, 0x20030038000000⟩,
  ⟨92, 0x40050058000000⟩,
  ⟨156, 0x80090098000000⟩,
  ⟨284, 0x100110118000000⟩,
  ⟨540, 0x200210218000000⟩,
  ⟨1052, 0x400410418000000⟩,
  ⟨108, 0x40000060068000000⟩,
  ⟨172, 0x800000a00a8000000⟩,
  ⟨300, 0x100000120128000000⟩,
  ⟨556, 0x200000220228000000⟩,
  ⟨1068, 0x400000420428000000⟩,
  ⟨204, 0x800000000c00c8000000⟩,
  ⟨332, 0x100000000140148000000⟩,
  ⟨588, 0x200000000240248000000⟩,
  ⟨1100, 0x400000000440448000000⟩,
  ⟨396, 0x100000000000180188000000⟩,
  ⟨652, 0x200000000000280288000000⟩,
  ⟨1164, 0x400000000000480488000000⟩,
  ⟨780, 0x200000000000000300308000000⟩,
  ⟨1292, 0x400000000000000500508000000⟩,
  ⟨1548, 0x400000000000000000600608000000⟩,
  ⟨116, 0x40060000070000000⟩,
  ⟨180, 0x800a00000b0000000⟩,
  ⟨308, 0x100120000130000000⟩,
  ⟨564, 0x200220000230000000⟩,
  ⟨1076, 0x400420000430000000⟩,
  ⟨212, 0x800000c00000d0000000⟩,
  ⟨340, 0x100000140000150000000⟩,
  ⟨596, 0x200000240000250000000⟩,
  ⟨1108, 0x400000440000450000000⟩,
  ⟨404, 0x100000000180000190000000⟩,
  ⟨660, 0x200000000280000290000000⟩,
  ⟨1172, 0x400000000480000490000000⟩,
  ⟨788, 0x200000000000300000310000000⟩,
  ⟨1300, 0x400000000000500000510000000⟩,
  ⟨1556, 0x400000000000000600000610000000⟩,
  ⟨228, 0x800c00000000e0000000⟩,
  ⟨356, 0x100140000000160000000⟩,
  ⟨612, 0x200240000000260000000⟩,
  ⟨1124, 0x400440000000460000000⟩,
  ⟨420, 0x1000001800000001a0000000⟩,
  ⟨676, 0x2000002800000002a0000000⟩,
  ⟨1188, 0x4000004800000004a0000000⟩,
  ⟨804, 0x200000000300000000320000000⟩,
  ⟨1316, 0x400000000500000000520000000⟩,
  ⟨1572, 0x400000000000600000000620000000⟩,
  ⟨452, 0x1001800000000001c0000000⟩,
  ⟨708, 0x2002800000000002c0000000⟩,
  ⟨1220, 0x4004800000000004c0000000⟩,
  ⟨836, 0x200000300000000000340000000⟩,
  ⟨1348, 0x400000500000000000540000000⟩,
  ⟨1604, 0x400000000600000000000640000000⟩,
  ⟨900, 0x200300000000000000380000000⟩,
  ⟨1412, 0x400500000000000000580000000⟩,
  ⟨1668, 0x400000600000000000000680000000⟩,
  ⟨1796, 0x400600000000000000000700000000⟩,
  ⟨120, 0x40060070000000000⟩,
  ⟨184, 0x800a00b0000000000⟩,
  ⟨312, 0x100120130000000000⟩,
  ⟨568, 0x200220230000000000⟩,
  ⟨1080, 0x400420430000000000⟩,
  ⟨216, 0x800000c00d0000000000⟩,
  ⟨344, 0x100000140150000000000⟩,
  ⟨600, 0x200000240250000000000⟩,
  ⟨1112, 0x400000440450000000000⟩,
  ⟨408, 0x100000000180190000000000⟩,
  ⟨664, 0x200000000280290000000000⟩,
  ⟨1176, 0x400000000480490000000000⟩,
  ⟨792, 0x200000000000300310000000000⟩,
  ⟨1304, 0x400000000000500510000000000⟩,
  ⟨1560, 0x400000000000000600610000000000⟩,
  ⟨232, 0x800c00000e0000000000⟩,
  ⟨360, 0x100140000160000000000⟩,
  ⟨616, 0x200240000260000000000⟩,
  ⟨1128, 0x400440000460000000000⟩,
  ⟨424, 0x1000001800001a0000000000⟩,
  ⟨680, 0x2000002800002a0000000000⟩,
  ⟨1192, 0x4000004800004a0000000000⟩,
  ⟨808, 0x200000000300000320000000000⟩,
  ⟨1320, 0x400000000500000520000000000⟩,
  ⟨1576, 0x400000000000600000620000000000⟩,
  ⟨456, 0x1001800000001c0000000000⟩,
  ⟨712, 0x2002800000002c0000000000⟩,
  ⟨1224, 0x4004800000004c0000000000⟩,
  ⟨840, 0x200000300000000340000000000⟩,
  ⟨1352, 0x400000500000000540000000000⟩,
  ⟨1608, 0x400000000600000000640000000000⟩,
  ⟨904, 0x200300000000000380000000000⟩,
  ⟨1416, 0x400500000000000580000000000⟩,
  ⟨1672, 0x400000600000000000680000000000⟩,
  ⟨1800, 0x400600000000000000700000000000⟩,
  ⟨240, 0x800c00e0000000000000⟩,
  ⟨368, 0x100140160000000000000⟩,
  ⟨624, 0x200240260000000000000⟩,
  ⟨1136, 0x400440460000000000000⟩,
  ⟨432, 0x1000001801a0000000000000⟩,
  ⟨688, 0x2000002802a0000000000000⟩,
  ⟨1200, 0x4000004804a0000000000000⟩,
  ⟨816, 0x200000000300320000000000000⟩,
  ⟨1328, 0x400000000500520000000000000⟩,
  ⟨1584, 0x400000000000600620000000000000⟩,
  ⟨464, 0x1001800001c0000000000000⟩,
  ⟨720, 0x2002800002c0000000000000⟩,
  ⟨1232, 0x4004800004c0000000000000⟩,
  ⟨848, 0x200000300000340000000000000⟩,
  ⟨1360, 0x400000500000540000000000000⟩,
  ⟨1616, 0x400000000600000640000000000000⟩,
  ⟨912, 0x200300000000380000000000000⟩,
  ⟨1424, 0x400500000000580000000000000⟩,
  ⟨1680, 0x400000600000000680000000000000⟩,
  ⟨1808, 0x400600000000000700000000000000⟩,
  ⟨480, 0x1001801c0000000000000000⟩,
  ⟨736, 0x2002802c0000000000000000⟩,
  ⟨1248, 0x4004804c0000000000000000⟩,
  ⟨864, 0x200000300340000000000000000⟩,
  ⟨1376, 0x400000500540000000000000000⟩,
  ⟨1632, 0x400000000600640000000000000000⟩,
  ⟨928, 0x200300000380000000000000000⟩,
  ⟨1440, 0x400500000580000000000000000⟩,
  ⟨1696, 0x400000600000680000000000000000⟩,
  ⟨1824, 0x400600000000700000000000000000⟩,
  ⟨960, 0x200300380000000000000000000⟩,
  ⟨1472, 0x400500580000000000000000000⟩,
  ⟨1728, 0x400000600680000000000000000000⟩,
  ⟨1856, 0x400600000700000000000000000000⟩,
  ⟨1920, 0x400600700000000000000000000000⟩
]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem quads_eq : quads = (quadsFrom (List.range 11)).map block := by
  decide +kernel

private def disjoint (a b : Nat) : Bool := a &&& b == 0

private theorem fold_or_test (xs : List Nat) (acc i : Nat) :
    (xs.foldl (· ||| ·) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ n ∈ xs, n.testBit i = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tail ih =>
    simp [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    grind

private theorem edge_test (vs : List Nat) (i : Nat) :
    (block vs).edges.testBit i = true ↔
      ∃ u ∈ vs, ∃ v ∈ vs, u < v ∧ 12 * u + v = i := by
  change ((pairMasks vs).foldl (· ||| ·) 0).testBit i = true ↔ _
  rw [fold_or_test]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, pairMasks, List.mem_flatMap,
    List.mem_filterMap]
  constructor
  · rintro ⟨n, ⟨u, hu, v, hv, he⟩, ht⟩
    split at he
    · rename_i h
      obtain rfl := Option.some.inj he
      simp [edge, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h),
        Nat.one_shiftLeft, Nat.testBit_two_pow] at ht
      exact ⟨u, hu, v, hv, h, ht⟩
    · contradiction
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    refine ⟨edge u v, ⟨u, hu, v, hv, by simp [huv]⟩, ?_⟩
    simp [edge, Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv),
      Nat.one_shiftLeft]

private theorem linear_masks {a b : List Nat}
    (ha : ∀ v ∈ a, v < 12) (hb : ∀ v ∈ b, v < 12)
    (hlinear : ∀ u ∈ a, ∀ v ∈ a, u ∈ b → v ∈ b → u = v) :
    (block a).edges &&& (block b).edges = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hh : ((block a).edges.testBit i && (block b).edges.testBit i) = true
  · simp only [Bool.and_eq_true] at hh
    obtain ⟨ha', hb'⟩ := hh
    obtain ⟨u, hu, v, hv, huv, he⟩ := (edge_test a i).mp ha'
    obtain ⟨w, hw, z, hz, _, hz'⟩ := (edge_test b i).mp hb'
    have hv12 := ha v hv
    have hz12 := hb z hz
    have hu' : u = w := by omega
    have hv' : v = z := by omega
    have hEq := hlinear u hu v hv (hu'.symm ▸ hw) (hv'.symm ▸ hz)
    omega
  · exact Bool.eq_false_iff.mpr hh

private theorem fold_vertices_test (vs : List Nat) (acc n : Nat) :
    (vs.foldl (fun s v => s ||| (1 <<< v)) acc).testBit n =
      (acc.testBit n || vs.contains n) := by
  induction vs generalizing acc with
  | nil => simp
  | cons v tail ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, List.contains_cons]
    by_cases hv : v = n
    · subst v
      simp
    · have hn : n ≠ v := fun he => hv he.symm
      rw [Nat.testBit_two_pow_of_ne hv]
      have hbeq : (n == v) = false := by simp [hn]
      rw [hbeq, Bool.or_false, Bool.false_or]

private theorem block_disjoint_sound {a b : List Nat}
    (h : ((block a).vertices &&& (block b).vertices) = 0) :
    ∀ v ∈ a, v ∉ b := by
  intro v ha hb
  have ha' : (block a).vertices.testBit v = true := by
    simp [block, fold_vertices_test, ha]
  have hb' : (block b).vertices.testBit v = true := by
    simp [block, fold_vertices_test, hb]
  have hh := congrArg (fun z : Nat => z.testBit v) h
  simp [Nat.testBit_and, ha', hb'] at hh

end C00OtherThreeProof_NormalizedCertificate
end

section
/- The vertex and edge masks depend only on the labeled point sets.
A new block can be added to a linear list exactly when its pairs do
not overlap the pairs already in the list. -/

open C00OtherThreeProof_NormalizedCertificate
open C00OtherThreeProof_NormalizedCertificate (block edge_test fold_vertices_test triples quads triplesFrom quadsFrom triples_eq quads_eq)

namespace C00OtherThreeProof_MaskBridge

theorem block_eq_of_mem {a b : List Nat} (h : ∀ v, v ∈ a ↔ v ∈ b) :
    block a = block b := by
  have hv : (block a).vertices = (block b).vertices := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i ∈ a
    · simp [block, fold_vertices_test, hi, (h i).mp hi]
    · have hj : i ∉ b := fun hj => hi ((h i).mpr hj)
      simp [block, fold_vertices_test, hi, hj]
  have he : (block a).edges = (block b).edges := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit : (block a).edges.testBit i = true ↔ (block b).edges.testBit i = true := by
      rw [edge_test, edge_test]
      simp only [h]
    cases hleft : (block a).edges.testBit i <;>
      cases hright : (block b).edges.testBit i <;>
      simp_all
  cases hl : block a
  cases hr : block b
  simp_all

private theorem triple_list_mem {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < 11) :
    [a, b, c] ∈ triplesFrom (List.range 11) := by
  unfold triplesFrom
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨c, List.mem_range.mpr hc, by simp [hab, hbc]⟩

theorem triple_block_mem {points : List Nat} {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c]) : block points ∈ triples := by
  rw [block_eq_of_mem hpoints, triples_eq]
  exact List.mem_map.mpr ⟨[a, b, c], triple_list_mem hab hbc hc, rfl⟩

theorem quad_block_mem {points : List Nat} {a b c d : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 11)
    (hpoints : ∀ i, i ∈ points ↔ i ∈ [a, b, c, d]) : block points ∈ quads := by
  rw [block_eq_of_mem hpoints, quads_eq]
  apply List.mem_map.mpr
  refine ⟨[a, b, c, d], ?_, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_filterMap.mpr ⟨[b, c, d], triple_list_mem hbc hcd hd, by simp [hab]⟩

private theorem vertex_mask_bit (points : List Nat) (v : Nat) :
    (block points).vertices.testBit v = true ↔ v ∈ points := by
  simp [block, fold_vertices_test]

theorem avoids_vertex {points : List Nat} {v : Nat} (h : v ∉ points) :
    (block points).vertices &&& (1 <<< v) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.one_shiftLeft]
  by_cases hi : v = i
  · subst i
    have hv : (block points).vertices.testBit v = false := Bool.eq_false_iff.mpr
      (fun he => h ((vertex_mask_bit points v).mp he))
    simp [hv]
  · simp [Nat.testBit_two_pow_of_ne hi]

end C00OtherThreeProof_MaskBridge
end

section
/- Transport membership and linearity between a family on the original
points and its numeric encoding. -/

open Finset C00OtherThreeProof_NormalizedCertificate C00OtherThreeProof_MaskBridge
open C00OtherThreeProof_NormalizedCertificate (block linear_masks triples quads)

namespace C00OtherThreeProof_EncodedFamily

variable {V : Type} [DecidableEq V]

private def Encodes (label : V ↪ Fin 12) (points : List Nat) (s : Finset V) : Prop :=
  ∀ n : Nat, n ∈ points ↔ ∃ v ∈ s, (label v).val = n

private noncomputable def enumerate (label : V ↪ Fin 12) (s : Finset V) : List Nat :=
  s.toList.map fun v => (label v).val

theorem enumerate_encodes (label : V ↪ Fin 12) (s : Finset V) :
    Encodes label (enumerate label s) s := by
  intro n
  simp [enumerate]

theorem block_eq_of_encoding {label : V ↪ Fin 12} {points : List Nat} {s : Finset V}
    (h : Encodes label points s) : block points = block (enumerate label s) :=
  block_eq_of_mem fun n => (h n).trans ((enumerate_encodes label s) n).symm

theorem masks_eq_of_family_encoding {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (h : List.Forall₂ (Encodes label) points blocks) :
    points.map block = blocks.map (fun s => block (enumerate label s)) := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp [block_eq_of_encoding he, ih]

theorem mask_linear {label : V ↪ Fin 12} {xs ys : List Nat} {s t : Finset V}
    (hx : Encodes label xs s) (hy : Encodes label ys t) (hlin : (s ∩ t).card ≤ 1) :
    (block xs).edges &&& (block ys).edges = 0 := by
  apply linear_masks
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hx n).mp hn
    exact (label v).isLt
  · intro n hn
    obtain ⟨v, _, rfl⟩ := (hy n).mp hn
    exact (label v).isLt
  · intro n hn m hm hn' hm'
    obtain ⟨a, ha, hr⟩ := (hx n).mp hn
    obtain ⟨b, hb, hs⟩ := (hx m).mp hm
    obtain ⟨a', ha', hr'⟩ := (hy n).mp hn'
    obtain ⟨b', hb', hs'⟩ := (hy m).mp hm'
    have ea : a = a' := label.injective (Fin.ext (hr.trans hr'.symm))
    have eb : b = b' := label.injective (Fin.ext (hs.trans hs'.symm))
    have e := card_le_one.mp hlin a (mem_inter.mpr ⟨ha, ea.symm ▸ ha'⟩)
      b (mem_inter.mpr ⟨hb, eb.symm ▸ hb'⟩)
    exact hr.symm.trans ((congrArg (fun v => (label v).val) e).trans hs)

theorem family_mask_linear {label : V ↪ Fin 12}
    {points : List (List Nat)} {blocks : List (Finset V)}
    (he : List.Forall₂ (Encodes label) points blocks)
    (hl : blocks.Pairwise (fun s t => (s ∩ t).card ≤ 1)) :
    (points.map block).Pairwise (fun s t => s.edges &&& t.edges = 0) := by
  rw [masks_eq_of_family_encoding he, List.pairwise_map]
  exact hl.imp fun h => mask_linear (enumerate_encodes label _) (enumerate_encodes label _) h

private def embedIndex (label : V ↪ Fin 12) : V ↪ Nat :=
  ⟨fun v => (label v).val, fun _ _ he => label.injective (Fin.ext he)⟩

theorem triple_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 3)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ triples := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcxs : c ∈ xs := (hs c).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he c).mp hcxs
    apply triple_block_mem hab hbc (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

theorem quad_of_encoding {label : V ↪ Fin 12} {xs : List Nat} {s : Finset V}
    (he : Encodes label xs s) (hc : s.card = 4)
    (hbnd : ∀ v ∈ s, (label v).val < 11) : block xs ∈ quads := by
  let ns := s.map (embedIndex label)
  have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, hc]
  have hs (n : Nat) : n ∈ ns.sort ↔ n ∈ xs := by
    rw [mem_sort, he n, mem_map]
    rfl
  have hp := ns.sortedLT_sort.pairwise
  rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  all_goals try simp [hsort] at hlen
  · rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hdxs : d ∈ xs := (hs d).mp (by rw [hsort]; simp)
    obtain ⟨v, hv, heq⟩ := (he d).mp hdxs
    apply quad_block_mem hab hbc hcd (heq ▸ hbnd v hv)
    intro n
    rw [← hsort]
    exact (hs n).symm

end C00OtherThreeProof_EncodedFamily
end

section
/- A list of the twelve points gives canonical consecutive labels to
each consecutive segment of the list. -/

open Finset C00OtherThreeProof_EncodedFamily
open scoped Classical

namespace C00OtherThreeProof_OrderedPointLabels

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def label (L : List V) (hN : L.Nodup)
    (hL : L.length = 12) (hV : Fintype.card V = 12) : V ≃ Fin 12 :=
  (Equiv.ofBijective
    (fun i : Fin 12 => L.get (Fin.cast hL.symm i))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he => Fin.ext (congrArg (fun k : Fin L.length => k.val) (hN.injective_get he)), by simpa using hV.symm⟩)).symm

theorem label_get (L : List V) (hN : L.Nodup) (hL : L.length = 12)
    (hV : Fintype.card V = 12) (i : Fin L.length) :
    (label L hN hL hV (L.get i)).val = i.val := by
  have h := (label L hN hL hV).apply_symm_apply (Fin.cast hL i)
  exact congrArg Fin.val h

set_option maxHeartbeats 800000 in
theorem segment (A B C : List V) (hN : (A ++ B ++ C).Nodup)
    (hL : (A ++ B ++ C).length = 12) (hV : Fintype.card V = 12) :
    Encodes (label (A ++ B ++ C) hN hL hV).toEmbedding
      (List.range' A.length B.length) B.toFinset := by
  let E := label (A ++ B ++ C) hN hL hV
  have indexed (i : Nat) (hi : i < B.length) : i + A.length < (A ++ B ++ C).length := by
    simp only [List.length_append]
    omega
  have lookup (i : Nat) (hi : i < B.length) :
      (A ++ B ++ C)[i + A.length]'(indexed i hi) = B[i] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have lab (i : Nat) (hi : i < B.length) : (E B[i]).val = i + A.length := by
    have h := label_get (A ++ B ++ C) hN hL hV ⟨i + A.length, indexed i hi⟩
    change (E ((A ++ B ++ C)[i + A.length]'(indexed i hi))).val = i + A.length at h
    rw [lookup] at h
    exact h
  intro n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hn
    have hi' : i < B.length := hi
    refine ⟨B[i], List.mem_toFinset.mpr (List.getElem_mem hi'), ?_⟩
    simp only [Nat.one_mul]
    change (E B[i]).val = A.length + i
    rw [lab i hi', Nat.add_comm]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    change (E B[i]).val ∈ List.range' A.length B.length
    rw [lab i hi, Nat.add_comm]
    exact List.mem_range'.mpr ⟨i, hi, by simp⟩

end C00OtherThreeProof_OrderedPointLabels
end

section
/- Large-block shapes of the three free color classes in C00 H4. -/

open Finset
open scoped Classical
open E19H4Absorb7Pd9

open private QuadFrame.maxSize QuadFrame.linear QuadCore.subset from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Triples Pairs csz cblk remaining nb used pd td ac rdeg from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2 SubA2Frame.w3 SubA2Frame.w4
  SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2 SubA2Frame.i3
  SubA2Frame.hi01 SubA2Frame.hi02 SubA2Frame.hi03 SubA2Frame.hi12 SubA2Frame.hi13
  SubA2Frame.hi23 SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.hTxc
  SubA2Frame.hw03 SubA2Frame.hw04 SubA2Frame.hw13 SubA2Frame.hw14
  SubA2Frame.hw23 SubA2Frame.hw24 SubA2Frame.hw0x SubA2Frame.hw1x SubA2Frame.hw2x
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw01 SubA2Frame.hw02 SubA2Frame.hw12 SubA2Frame.hWeq SubA2Frame.hx_not
  suba2_used_x suba2_full_W012 suba2_full_Y suba2_color_used_card suba2_color_cover_card
  suba2_pair_deg_ge_14 suba2_sum_V_split suba2_sum_I_split suba2_f_pair_rdeg_ge5 suba2_swap_add_r5
  suba2_edge_cov uFOf SubA2Frame.hp0 SubA2Frame.hp1 SubA2Frame.hp2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.A
  Circumstances.x Circumstances.labels Circumstances.proper Circumstances.valid
  Circumstances.frame Circumstances.core Circumstances.minimal Circumstances.coverage
  Circumstances.residualSix Circumstances.assignedThree Circumstances.oneLarge Circumstances.nonemptyColors
  colorSize oneQuadThirteen finalSubcases from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00OtherThreeProof_NormalizeGeometry

private lemma proper_disjoint (D : Circumstances) {i : I}
    {P Q : ↑(Triples (Circumstances.M D))}
    (hp : P ∈ cblk (Circumstances.c D) i) (hq : Q ∈ cblk (Circumstances.c D) i)
    (hne : P ≠ Q) : Disjoint P.1 Q.1 := by
  rw [disjoint_iff_inter_eq_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact Circumstances.proper D P Q hne h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

private lemma classUpper (D : Circumstances) {f : I} (hf : f ≠ SubA2Frame.i3 (Circumstances.labels D)) :
    csz (Circumstances.c D) f ≤ 3 := by
  let C := cblk (Circumstances.c D) f
  let U := (univ : Finset V).erase (Circumstances.x D)
  have hU : U.card = 11 := by simp [U]
  have hb := suba2_color_cover_card (Circumstances.proper D) (Circumstances.valid D) f C
    (fun T ht => (mem_filter.mp ht).2) ∅ (by simp) U
  simp only [biUnion_empty, union_empty, sum_empty, add_zero] at hb
  have hle : (C.biUnion fun T => T.1 ∩ U).card ≤ 11 := by
    rw [← hU]
    apply card_le_card
    intro v hv
    obtain ⟨_, _, hv⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hv).2
  rw [hb] at hle
  have hsum : 3 * csz (Circumstances.c D) f ≤ ∑ T ∈ C, (T.1 ∩ U).card := by
    calc
      _ = ∑ _T ∈ C, 3 := by simp [C, csz, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro T ht
        have hx := SubA2Frame.hx_not (Circumstances.labels D) f hf T ht
        have hsub : T.1 ⊆ U := fun v hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv), mem_univ _⟩
        rw [inter_eq_left.mpr hsub]
        exact (mem_filter.mp T.2).2
  omega

end C00OtherThreeProof_NormalizeGeometry
end

section
/- With eight large blocks, either two disjoint pairs of blocks or a
disjoint triple of blocks extends to a proper six-coloring. -/

open Finset
open scoped Classical
open private V B Triples Paint Proper
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

namespace C00OtherThreeProof_EightColoring

private abbrev Large (D : Circumstances) := ↑(Triples (Circumstances.M D))

private theorem contradiction_of_partial (D : Circumstances)
    (P : Finset (Large D)) (n : Nat) (g : Large D → Fin n)
    (hcard : (Triples (Circumstances.M D)).card + n = P.card + 6)
    (hproper : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → g a = g b → Disjoint a.1 b.1) : False := by
  let R : Finset (Large D) := univ \ P
  have hP : P.card ≤ (Triples (Circumstances.M D)).card := by
    have h := card_le_card (subset_univ P)
    simpa using h
  have hR : R.card = (Triples (Circumstances.M D)).card - P.card := by
    rw [show R = univ \ P by rfl, card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_coe]
  have hsize : n + R.card = 6 := by omega
  let e : R ≃ Fin R.card := Finset.equivFinOfCardEq rfl
  let c : Paint (Circumstances.M D) 6 := fun block =>
    if hb : block ∈ P then ⟨(g block).val, by have := (g block).isLt; omega⟩
    else ⟨n + (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val,
      by have := (e ⟨block, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).isLt; omega⟩
  apply Circumstances.noSix D
  refine ⟨c, ?_⟩
  intro a b hab hmeet hsame
  have hsame := congrArg Fin.val hsame
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · have he : (g a).val = (g b).val := by simpa [c, ha, hb] using hsame
    obtain ⟨v, hv⟩ := hmeet
    exact disjoint_left.mp (hproper a ha b hb hab (Fin.ext he)) (mem_inter.mp hv).1 (mem_inter.mp hv).2
  · have he : (g a).val = n + (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    have := (g a).isLt
    omega
  · have he : n + (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val = (g b).val := by
      simpa [c, ha, hb] using hsame
    have := (g b).isLt
    omega
  · have he : (e ⟨a, mem_sdiff.mpr ⟨mem_univ _, ha⟩⟩).val =
        (e ⟨b, mem_sdiff.mpr ⟨mem_univ _, hb⟩⟩).val := by
      simpa [c, ha, hb] using hsame
    exact hab (congrArg Subtype.val (e.injective (Fin.ext he)))

end C00OtherThreeProof_EightColoring
end

section
/- A seven-block intersection clique in the eight-block case omits Tx. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private QuadFrame.linear QuadFrame.maxSize QuadCore.subset
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B Triples td csz cblk
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.frame Circumstances.core colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw34 SubA2Frame.hx_not
  SubA2Frame.hTx_eq SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)

namespace C00OtherThreeProof_EightCliques

private theorem linear (D : Circumstances) {a b : Large D} (hne : a ≠ b) :
    (a.1 ∩ b.1).card ≤ 1 :=
  QuadFrame.linear (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp a.2).1) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp b.2).1)
    (fun he => hne (Subtype.ext he))

private theorem large_max (D : Circumstances) (T : Large D) : T.1.card ≤ 4 :=
  QuadFrame.maxSize (Circumstances.frame D) _
    (QuadCore.subset (Circumstances.core D) (mem_filter.mp T.2).1)

private theorem same_point_capacity (D : Circumstances) {S : Finset (Large D)} {v : V}
    (hv : ∀ T ∈ S, v ∈ T.1) : 2 * S.card ≤ 11 := by
  let f (T : Large D) := T.1.erase v
  have hsep : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact (mem_erase.mp hwa).1 (card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩) _
      (mem_inter.mpr ⟨hv a ha, hv b hb⟩))
  have hsub : S.biUnion f ⊆ (univ : Finset V).erase v := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, mem_univ w⟩
  calc
    2 * S.card = ∑ _a ∈ S, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ a ∈ S, (f a).card := sum_le_sum fun a ha => by
      have h3 := (mem_filter.mp a.2).2
      rw [show (f a).card = a.1.card - 1 by exact card_erase_of_mem (hv a ha)]
      omega
    _ = (S.biUnion f).card := (card_biUnion hsep).symm
    _ ≤ ((univ : Finset V).erase v).card := card_le_card hsub
    _ = 11 := by simp

private theorem opposite_capacity (D : Circumstances) {S : Finset (Large D)} (P : Large D)
    {u v : V} (huP : u ∈ P.1) (hvP : v ∉ P.1)
    (hsep : ∀ T ∈ S, u ∉ T.1 ∧ v ∈ T.1)
    (hmeet : ∀ T ∈ S, (P.1 ∩ T.1).Nonempty) : S.card ≤ P.1.card - 1 := by
  let f (T : Large D) := P.1 ∩ T.1
  have hdisj : (S : Set (Large D)).PairwiseDisjoint f := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    exact hvP ((card_le_one.mp (linear D hab) _
      (mem_inter.mpr ⟨(mem_inter.mp hwa).2, (mem_inter.mp hwb).2⟩) _
      (mem_inter.mpr ⟨(hsep a ha).2, (hsep b hb).2⟩)) ▸ (mem_inter.mp hwa).1)
  have hsub : S.biUnion f ⊆ P.1.erase u := by
    intro w hw
    obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨fun he => (hsep T hT).1 (he ▸ (mem_inter.mp hwT).2), (mem_inter.mp hwT).1⟩
  calc
    _ ≤ (S.biUnion f).card := card_le_card_biUnion hdisj hmeet
    _ ≤ (P.1.erase u).card := card_le_card hsub
    _ = _ := card_erase_of_mem huP

set_option maxHeartbeats 1100000 in
private theorem no_clique_through_Tx (D : Circumstances) (S : Finset (Large D))
    (hS : S.card = 6) (hTx : SubA2Frame.Tx (Circumstances.labels D) ∉ S)
    (havoidsX : ∀ T ∈ S, Circumstances.x D ∉ T.1)
    (hintersects : ∀ T ∈ S, ((SubA2Frame.Tx (Circumstances.labels D)).1 ∩ T.1).Nonempty)
    (hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a.1 ∩ b.1).Nonempty)
    (hq : ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card ≤ 4) : False := by
  let L := Circumstances.labels D
  let u := SubA2Frame.w3 L
  let v := SubA2Frame.w4 L
  let A := S.filter fun T => u ∈ T.1
  let B' := S.filter fun T => v ∈ T.1
  have huTx : u ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [u]
  have hvTx : v ∈ (SubA2Frame.Tx L).1 := by rw [SubA2Frame.hTx_eq L]; simp [v]
  have hne : u ≠ v := SubA2Frame.hw34 L
  have hor (T : Large D) (ht : T ∈ S) : u ∈ T.1 ∨ v ∈ T.1 := by
    obtain ⟨p, hp⟩ := hintersects T ht
    have hmem := (mem_inter.mp hp).1
    rw [SubA2Frame.hTx_eq L, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with he | he | he
    · exact (havoidsX T ht (he ▸ (mem_inter.mp hp).2)).elim
    · change p = u at he
      exact Or.inl (he ▸ (mem_inter.mp hp).2)
    · change p = v at he
      exact Or.inr (he ▸ (mem_inter.mp hp).2)
  have hnotBoth (T : Large D) (ht : T ∈ S) (hu : u ∈ T.1) (hv : v ∈ T.1) : False := by
    have hd := linear D (show SubA2Frame.Tx L ≠ T from fun he => hTx (he.symm ▸ ht))
    exact hne (card_le_one.mp hd _ (mem_inter.mpr ⟨huTx, hu⟩) _ (mem_inter.mpr ⟨hvTx, hv⟩))
  have hA (T : Large D) (ht : T ∈ A) : u ∈ T.1 ∧ v ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, hnotBoth T (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩
  have hB (T : Large D) (ht : T ∈ B') : v ∈ T.1 ∧ u ∉ T.1 :=
    ⟨(mem_filter.mp ht).2, fun hu => hnotBoth T (mem_filter.mp ht).1 hu (mem_filter.mp ht).2⟩
  have hcover : A ∪ B' = S := by
    ext T
    simp only [A, B', mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (hor T h).imp (And.intro h) (And.intro h)⟩
  have hDisj : Disjoint A B' := disjoint_left.mpr fun T ha hb => (hA T ha).2 (hB T hb).1
  have hsum : A.card + B'.card = 6 := by rw [← card_union_of_disjoint hDisj, hcover, hS]
  have hApos : A.Nonempty := by
    by_contra hn
    have hz : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := B') (fun T ht => (hB T ht).1)
    omega
  have hBpos : B'.Nonempty := by
    by_contra hn
    have hz : B'.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have := same_point_capacity D (S := A) (fun T ht => (hA T ht).1)
    omega
  have hA_cap (P : Large D) (hp : P ∈ B') : A.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hB P hp).1 (hB P hp).2 (fun T ht => (hA T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj ht (he ▸ hp))
  have hB_cap (P : Large D) (hp : P ∈ A) : B'.card ≤ P.1.card - 1 := by
    apply opposite_capacity D P (hA P hp).1 (hA P hp).2 (fun T ht => (hB T ht).symm)
    intro T ht
    exact hclique P (mem_filter.mp hp).1 T (mem_filter.mp ht).1
      (fun he => disjoint_left.mp hDisj hp (he.symm ▸ ht))
  obtain ⟨a, ha⟩ := hApos
  obtain ⟨b, hb⟩ := hBpos
  have hAC := hA_cap b hb
  have hBC := hB_cap a ha
  have hamax := large_max D a
  have hbmax := large_max D b
  have hAllQuad (T : Large D) (ht : T ∈ S) : T.1.card = 4 := by
    have hTmax := large_max D T
    have htu : T ∈ A ∪ B' := hcover.symm ▸ ht
    rcases mem_union.mp htu with h | h
    · have := hB_cap T h
      omega
    · have := hA_cap T h
      omega
  have hsub : S.image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := by
    intro T ht
    obtain ⟨U, hU, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨U.2, hAllQuad U hU⟩
  have hle := (card_le_card hsub).trans hq
  rw [card_image_of_injective S Subtype.val_injective, hS] at hle
  omega

end C00OtherThreeProof_EightCliques
end

section
/- Normalize the three distinguished blocks and one singleton triple.
The remaining vertex labels are arbitrary. -/

open Finset C00OtherThreeProof_EncodedFamily C00OtherThreeProof_OrderedPointLabels
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced Circumstances.x colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hTx_eq
  SubA2Frame.hw34 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hx_not suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)
open C00OtherThreeProof_EightCliques (large_max)

namespace C00OtherThreeProof_H1NormalizedBase

private noncomputable def orderFirst (s : Finset V) (u : V) : List V :=
  u :: (s.erase u).toList

private theorem orderFirst_set {s : Finset V} {u : V} (hu : u ∈ s) :
    (orderFirst s u).toFinset = s := by
  simp [orderFirst, insert_erase hu]

private theorem orderFirst_nodup (s : Finset V) (u : V) : (orderFirst s u).Nodup := by
  simp [orderFirst, (s.erase u).nodup_toList]

private theorem nodup_union {a b : List V} (ha : a.Nodup) (hb : b.Nodup)
    (hd : Disjoint a.toFinset b.toFinset) : (a ++ b).Nodup := by
  exact List.nodup_append.mpr ⟨ha, hb, fun u hu v hv he =>
    disjoint_left.mp hd (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr (he.symm ▸ hv))⟩

private theorem orderFirst_len {s : Finset V} {u : V} (hu : u ∈ s) :
    (orderFirst s u).length = s.card := by
  rw [← (List.toFinset_card_of_nodup (orderFirst_nodup s u)), orderFirst_set hu]

private structure Base (D : Circumstances) (S : Large D) where
  label : V ≃ Fin 12
  left : Large D
  right : Large D
  leftQuad : Bool
  rightQuad : Bool
  classEq : cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) =
    {SubA2Frame.Tx (Circumstances.labels D), left, right}
  distinct : left ≠ right
  leftTx : left ≠ SubA2Frame.Tx (Circumstances.labels D)
  rightTx : right ≠ SubA2Frame.Tx (Circumstances.labels D)
  leftSize : left.1.card = if leftQuad then 4 else 3
  rightSize : right.1.card = if rightQuad then 4 else 3
  label_x : (label (Circumstances.x D)).val = 0
  tx : Encodes label.toEmbedding [0, 1, 2] (SubA2Frame.Tx (Circumstances.labels D)).1
  encLeft : Encodes label.toEmbedding (List.range' 3 (if leftQuad then 4 else 3)) left.1
  encRight : Encodes label.toEmbedding (List.range' (if leftQuad then 7 else 6) (if rightQuad then 4 else 3)) right.1
  singleton : Encodes label.toEmbedding [1, 3, if leftQuad then 7 else 6] S.1

set_option maxHeartbeats 1500000 in
theorem normalize (D : Circumstances) (hc : colorSize D = 3) (S : Large D)
    (hs : csz (Circumstances.c D) (Circumstances.c D S) = 1) (hs3 : S.1.card = 3) :
    Nonempty (Base D S) := by
  let c := Circumstances.c D
  let L := Circumstances.labels D
  let x := Circumstances.x D
  let f := SubA2Frame.i3 L
  let Tx := SubA2Frame.Tx L
  let C := cblk c f
  have hc' : csz c f = 3 := hc
  have hTx : Tx ∈ C := mem_filter.mpr ⟨mem_attach _ _, SubA2Frame.hTxc L⟩
  have hC : (C.erase Tx).card = 2 := by rw [card_erase_of_mem hTx, show C.card = 3 from hc]
  obtain ⟨A, B, hAB, he⟩ := card_eq_two.mp hC
  have hA' : A ∈ C.erase Tx := by rw [he]; simp
  have hB' : B ∈ C.erase Tx := by rw [he]; simp
  obtain ⟨hAT, hA⟩ := mem_erase.mp hA'
  obtain ⟨hBT, hB⟩ := mem_erase.mp hB'
  have classEq : C = {Tx, A, B} := by rw [← insert_erase hTx, he]
  have dTA := proper_disjoint D hTx hA hAT.symm
  have dTB := proper_disjoint D hTx hB hBT.symm
  have dAB := proper_disjoint D hA hB hAB
  have meet (T : Large D) (hT : T ∈ C) : (T.1 ∩ S.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc hs hT
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  obtain ⟨p, hp⟩ := meet Tx hTx
  obtain ⟨u, hu⟩ := meet A hA
  obtain ⟨v, hv⟩ := meet B hB
  have hSf : c S ≠ f := by
    intro h
    have ht := hs
    change csz c (c S) = 1 at ht
    rw [h, hc'] at ht
    omega
  have hpx : p ≠ x := by
    intro h
    have hxS : x ∈ S.1 := h ▸ (mem_inter.mp hp).2
    exact SubA2Frame.hx_not L (c S) hSf S
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩) hxS
  have hxT : x ∈ Tx.1 := by rw [SubA2Frame.hTx_eq L]; simp [x]
  have hT3 : Tx.1.card = 3 := by
    rw [SubA2Frame.hTx_eq L]
    simp [Ne.symm (SubA2Frame.hw3x L), Ne.symm (SubA2Frame.hw4x L), SubA2Frame.hw34 L]
  let a := decide (A.1.card = 4)
  let b := decide (B.1.card = 4)
  have hA3 : A.1.card = if a then 4 else 3 := by
    have hmin := (mem_filter.mp A.2).2
    have hmax := large_max D A
    simp only [a, decide_eq_true_eq]
    split <;> omega
  have hB3 : B.1.card = if b then 4 else 3 := by
    have hmin := (mem_filter.mp B.2).2
    have hmax := large_max D B
    simp only [b, decide_eq_true_eq]
    split <;> omega
  have hpT : p ∈ Tx.1.erase x := mem_erase.mpr ⟨hpx, (mem_inter.mp hp).1⟩
  let segT := x :: orderFirst (Tx.1.erase x) p
  let segA := orderFirst A.1 u
  let segB := orderFirst B.1 v
  let spare := ((univ : Finset V) \ (Tx.1 ∪ A.1 ∪ B.1)).toList
  have hsegT : segT.toFinset = Tx.1 := by
    rw [show segT = x :: orderFirst (Tx.1.erase x) p by rfl, List.toFinset_cons,
      orderFirst_set hpT, insert_erase hxT]
  have hsegA : segA.toFinset = A.1 := orderFirst_set (mem_inter.mp hu).1
  have hsegB : segB.toFinset = B.1 := orderFirst_set (mem_inter.mp hv).1
  have hNT : segT.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, orderFirst_nodup _ _⟩
    intro h
    have hx := List.mem_toFinset.mpr h
    rw [orderFirst_set hpT] at hx
    exact (mem_erase.mp hx).1 rfl
  have hNA : segA.Nodup := orderFirst_nodup _ _
  have hNB : segB.Nodup := orderFirst_nodup _ _
  have hNTA : (segT ++ segA).Nodup := nodup_union hNT hNA (by rwa [hsegT, hsegA])
  have hNTAB : (segT ++ segA ++ segB).Nodup := nodup_union hNTA hNB
    (by simpa only [List.toFinset_append, hsegT, hsegA, hsegB, disjoint_union_left] using And.intro dTB dAB)
  have hNs : spare.Nodup := nodup_toList _
  let points := segT ++ segA ++ segB ++ spare
  have hprefix : (segT ++ segA ++ segB).toFinset = Tx.1 ∪ A.1 ∪ B.1 := by
    rw [List.toFinset_append, List.toFinset_append, hsegT, hsegA, hsegB]
  have hspare : spare.toFinset = (univ : Finset V) \ (Tx.1 ∪ A.1 ∪ B.1) := toList_toFinset _
  have hpN : points.Nodup := by
    apply nodup_union hNTAB hNs
    rw [hprefix, hspare]
    exact disjoint_left.mpr fun v hv hw => (mem_sdiff.mp hw).2 hv
  have hpSet : points.toFinset = (univ : Finset V) := by
    change ((segT ++ segA ++ segB) ++ spare).toFinset = _
    rw [List.toFinset_append, hprefix, hspare, union_comm, sdiff_union_of_subset (subset_univ _)]
  have hpL : points.length = 12 := by
    rw [← List.toFinset_card_of_nodup hpN, hpSet, card_univ]
    decide
  let lab := label points hpN hpL (by decide)
  have lT : segT.length = 3 := by rw [← List.toFinset_card_of_nodup hNT, hsegT, hT3]
  have lA : segA.length = if a then 4 else 3 := (orderFirst_len (mem_inter.mp hu).1).trans hA3
  have lB : segB.length = if b then 4 else 3 := (orderFirst_len (mem_inter.mp hv).1).trans hB3
  have hx0 : (lab x).val = 0 := by
    simpa [points, segT, lab] using label_get points hpN hpL (by decide) ⟨0, by omega⟩
  have hp1 : (lab p).val = 1 := by
    simpa [points, segT, orderFirst, lab] using label_get points hpN hpL (by decide) ⟨1, by omega⟩
  have hAidx : (lab u).val = 3 := by
    have hidx : segT.length < points.length := by omega
    have h := label_get points hpN hpL (by decide) ⟨segT.length, hidx⟩
    change (lab points[segT.length]).val = segT.length at h
    have hv : points[segT.length] = u := by
      simp [points, segA, List.append_assoc, List.getElem_append_right, orderFirst]
    rwa [hv, lT] at h
  have hBidx : (lab v).val = if a then 7 else 6 := by
    have hidx : (segT ++ segA).length < points.length := by simp [points, segB, orderFirst]
    have h := label_get points hpN hpL (by decide) ⟨(segT ++ segA).length, hidx⟩
    change (lab points[(segT ++ segA).length]).val = (segT ++ segA).length at h
    have hv : points[(segT ++ segA).length] = v := by
      simp [points, segB, List.append_assoc, List.getElem_append_right, orderFirst]
    rw [hv, List.length_append, lT, lA] at h
    by_cases ha : a = true <;> simpa [ha] using h
  have hTS : S.1 = {p, u, v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_inter.mp hp).2 (insert_subset (mem_inter.mp hu).2
        (singleton_subset_iff.mpr (mem_inter.mp hv).2))
    · have hpu : p ≠ u := fun he => disjoint_left.mp dTA (mem_inter.mp hp).1 (he.symm ▸ (mem_inter.mp hu).1)
      have hpv : p ≠ v := fun he => disjoint_left.mp dTB (mem_inter.mp hp).1 (he.symm ▸ (mem_inter.mp hv).1)
      have huv : u ≠ v := fun he => disjoint_left.mp dAB (mem_inter.mp hu).1 (he.symm ▸ (mem_inter.mp hv).1)
      simp [hs3, hpu, hpv, huv]
  have eT : Encodes lab.toEmbedding [0, 1, 2] Tx.1 := by
    have e := segment [] segT (segA ++ segB ++ spare) (by simpa [points, List.append_assoc] using hpN)
      (by simpa [points, List.append_assoc] using hpL) (by decide)
    simpa [lab, points, List.append_assoc, lT, hsegT, List.range'] using e
  have eA : Encodes lab.toEmbedding (List.range' 3 (if a then 4 else 3)) A.1 := by
    have e := segment segT segA (segB ++ spare) (by simpa [points, List.append_assoc] using hpN)
      (by simpa [points, List.append_assoc] using hpL) (by decide)
    simpa [lab, points, List.append_assoc, lT, lA, hsegA] using e
  have eB : Encodes lab.toEmbedding (List.range' (if a then 7 else 6) (if b then 4 else 3)) B.1 := by
    have e := segment (segT ++ segA) segB spare hpN hpL (by decide)
    by_cases ha : a = true <;> simpa [lab, points, lT, lA, lB, hsegB, ha] using e
  have eS : Encodes lab.toEmbedding [1, 3, if a then 7 else 6] S.1 := by
    intro n
    simp only [hTS, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨p, Or.inl rfl, hp1⟩
      · exact ⟨u, Or.inr (Or.inl rfl), hAidx⟩
      · exact ⟨v, Or.inr (Or.inr rfl), hBidx⟩
    · rintro ⟨w, (rfl | rfl | rfl), hw⟩
      · exact Or.inl (hw.symm.trans hp1)
      · exact Or.inr (Or.inl (hw.symm.trans hAidx))
      · exact Or.inr (Or.inr (hw.symm.trans hBidx))
  exact ⟨⟨lab, A, B, a, b, classEq, hAB, hAT, hBT, hA3, hB3, hx0, eT, eA, eB, eS⟩⟩

end C00OtherThreeProof_H1NormalizedBase
end

section
/- Search for disjoint pairs and return a partition certificate.
Unmatched rows become singleton classes. -/

namespace C00OtherThreeProof_FinitePairings

private def disjoint (a b : Nat) : Bool := a &&& b == 0

private def check : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, need + 1, a :: tail =>
    decide (2 * (need + 1) ≤ (a :: tail).length) &&
      ((tail.any fun b => disjoint a b && check fuel need (tail.erase b)) ||
        check fuel (need + 1) tail)

private def Group : List Nat → Prop
  | [a, b] => disjoint a b = true
  | [_] => True
  | _ => False

private theorem singletons (rows : List Nat) :
    ∃ groups : List (List Nat), groups.flatten.Perm rows ∧
      (∀ g ∈ groups, Group g) ∧ groups.length = rows.length := by
  refine ⟨rows.map (fun a => [a]), ?_, ?_, by simp⟩
  · have he (xs : List Nat) : (xs.map (fun a => [a])).flatten = xs := by
      induction xs with
      | nil => rfl
      | cons a as ih => simp [ih]
    rw [he]
  · intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    trivial

set_option maxHeartbeats 800000 in
theorem partition {fuel need : Nat} {rows : List Nat} (h : check fuel need rows = true) :
    ∃ groups : List (List Nat), groups.flatten.Perm rows ∧
      (∀ g ∈ groups, Group g) ∧ groups.length + need = rows.length := by
  induction fuel generalizing need rows with
  | zero =>
    cases need with
    | zero => simpa using singletons rows
    | succ n => simp [check] at h
  | succ fuel ih =>
    cases need with
    | zero => simpa using singletons rows
    | succ need =>
      cases rows with
      | nil => simp [check] at h
      | cons a tail =>
        simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.2 with hc | hs
        · obtain ⟨b, hb, hm⟩ := List.any_eq_true.mp hc
          obtain ⟨hd, hr⟩ := Bool.and_eq_true_iff.mp hm
          obtain ⟨gs, hPerm, hGroup, hlen⟩ := ih hr
          refine ⟨[a, b] :: gs, ?_, ?_, ?_⟩
          · change (a :: b :: gs.flatten).Perm (a :: tail)
            exact (List.Perm.cons a (List.Perm.cons b hPerm)).trans
              (List.Perm.cons a (List.perm_cons_erase hb).symm)
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hd
            · exact hGroup g hg
          · rw [List.length_erase_of_mem hb] at hlen
            simp only [List.length_cons]
            have := List.length_pos_of_mem hb
            omega
        · obtain ⟨gs, hPerm, hGroup, hlen⟩ := ih hs
          refine ⟨[a] :: gs, List.Perm.cons a hPerm, ?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · trivial
            · exact hGroup g hg
          · simp only [List.length_cons]
            omega

end C00OtherThreeProof_FinitePairings
end

section
/- Geometry check for the positive-quad C00 cases with a three-block
distinguished color. The distinguished block containing x occupies
labels 0, 1, 2. A selected singleton triple uses the first available
label in each of the three distinguished blocks. -/

open C00OtherThreeProof_NormalizedCertificate
open C00OtherThreeProof_NormalizedCertificate (block disjoint triplesFrom quadsFrom)

namespace C00OtherThreeProof_H1QuadGeometryCheck

private abbrev Row := Block × Nat
private abbrev Family := List Row

private def candidateRows : Family :=
  ((triplesFrom (List.range' 1 11)).map fun r => (block r, 0)) ++
    ((quadsFrom (List.range' 1 11)).map fun r => (block r, 1))

private def c0Rows (a b : Bool) : Family :=
  let length := if a then 4 else 3
  [(block [0, 1, 2], 0), (block (List.range' 3 length), if a then 1 else 0),
    (block (List.range' (3 + length) (if b then 4 else 3)), if b then 1 else 0)]

private def firstSingleton (a : Bool) : Row :=
  (block [1, 3, if a then 7 else 6], 0)

private def vertices (r : Row) : Nat := r.1.vertices
private def rowEdges (r : Row) : Nat := r.1.edges
private def quadCount (rows : Family) : Nat := (rows.map Prod.snd).sum

private def meets (a b : Row) : Bool := !disjoint (vertices a) (vertices b)

private def compatible (a b : Row) : Bool :=
  disjoint (rowEdges a) (rowEdges b)

private def missed (S : Family) (a : Row) : Bool := !S.all (meets a)

private def additions : (Row → Row → Bool) → Nat → Family → List Family
  | _, 0, _ => [[]]
  | fit, n + 1, available =>
    available.flatMap fun a =>
      (additions fit n (available.filter fun b => decide (vertices a < vertices b) && fit a b)).map (a :: ·)

private def singletonCandidates (C : Family) (first : Row) : Family :=
  candidateRows.filter fun a => C.all (meets a) && (first :: C).all (compatible a) && meets a first

private def singletonCliques (a b : Bool) (n : Nat) : List Family :=
  let first := firstSingleton a
  let C := c0Rows a b
  (additions (fun a b => meets a b && compatible a b) (n - 1)
    (singletonCandidates C first)).map (first :: ·)

private def pairsOK (C S : Family) (p : Family) : Bool :=
  match p with
  | [a, b] => (!missed S a || C.all (meets b)) && (!missed S b || C.all (meets a))
  | _ => true

private def colorGroups (C S : Family) (q n : Nat) : List Family :=
  let candidates := candidateRows.filter fun a =>
    decide (a.2 ≤ q) && (C ++ S).all (compatible a)
  (additions (fun a b => !meets a b) n candidates).filter fun p =>
    decide (quadCount p ≤ q) && p.any (fun a => !missed S a) && pairsOK C S p

private def compatibleWith (rows : Family) (forbidden : Nat) : Bool :=
  rows.all fun a => disjoint (rowEdges a) forbidden

private def combinedEdges (rows : Family) (used : Nat) : Nat :=
  rows.foldl (fun acc row => acc ||| rowEdges row) used

private def groupKey (p : Family) : Nat :=
  match p with
  | [] => 0
  | a :: _ => vertices a

private def orderedAfter (prev : Option (Nat × Nat)) (n : Nat) (p : Family) : Bool :=
  match prev with
  | none => true
  | some (size, k) => size != n || decide (k < groupKey p)

private def combine (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → List Family
  | [], q, _, _ => if q = 0 then [[]] else []
  | n :: ns, q, used, previous =>
    (colorGroups C S q n).flatMap fun group =>
      if orderedAfter previous n group && compatibleWith group used then
        (combine C S ns (q - quadCount group) (combinedEdges group used)
          (some (n, groupKey group))).map (group ++ ·)
      else []

private def layouts (a b : Bool) (q s : Nat) (sizes : List Nat) : List Family :=
  let C := c0Rows a b
  if quadCount C ≤ q then
    (singletonCliques a b s).flatMap fun S =>
      if quadCount (C ++ S) ≤ q then
        (combine C S sizes (q - quadCount (C ++ S)) (combinedEdges (C ++ S) 0) none).map
          (fun rest => C ++ S ++ rest)
      else []
  else []

private def checkLayout (rows : Family) : Bool :=
  C00OtherThreeProof_FinitePairings.check rows.length (rows.length - 7) (rows.map vertices)

private def checkCase (a b : Bool) (q s : Nat) (sizes : List Nat) : Bool :=
  (layouts a b q s sizes).all checkLayout

private theorem additions_complete {fit : Row → Row → Bool} {rows available : Family} {n : Nat}
    (hlen : rows.length = n) (hmem : ∀ a ∈ rows, a ∈ available)
    (hpair : rows.Pairwise (fun a b => vertices a < vertices b ∧ fit a b = true)) :
    rows ∈ additions fit n available := by
  induction rows generalizing n available with
  | nil =>
    simp only [List.length_nil] at hlen
    subst n
    simp [additions]
  | cons a tail ih =>
    subst n
    rw [List.length_cons, additions]
    refine List.mem_flatMap.mpr ⟨a, hmem a (by simp), List.mem_map.mpr ⟨tail, ?_, rfl⟩⟩
    refine ih rfl (fun b hb => List.mem_filter.mpr ⟨hmem b (by simp [hb]), ?_⟩)
      (List.pairwise_cons.mp hpair).2
    obtain ⟨hkey, hfit⟩ := (List.pairwise_cons.mp hpair).1 b hb
    simp [hkey, hfit]

theorem singletonCliques_complete {a b : Bool} {n : Nat} {tail : Family}
    (hn : tail.length + 1 = n) (hrow : ∀ r ∈ tail, r ∈ singletonCandidates (c0Rows a b) (firstSingleton a))
    (hgood : tail.Pairwise (fun a b => vertices a < vertices b ∧ (meets a b && compatible a b) = true)) :
    firstSingleton a :: tail ∈ singletonCliques a b n := by
  unfold singletonCliques
  exact List.mem_map.mpr ⟨tail, additions_complete (show tail.length = n - 1 by omega) hrow hgood, rfl⟩

theorem colorGroups_complete {C S group : Family} {q n : Nat}
    (hn : group.length = n)
    (hrows : ∀ a ∈ group, a ∈ candidateRows ∧ a.2 ≤ q ∧ (C ++ S).all (compatible a) = true)
    (hpair : group.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true))
    (hquads : quadCount group ≤ q) (hhit : group.any (fun a => !missed S a) = true)
    (hOK : pairsOK C S group = true) : group ∈ colorGroups C S q n := by
  apply List.mem_filter.mpr
  refine ⟨additions_complete hn (fun a ha => List.mem_filter.mpr ?_) hpair, by simp [hquads, hhit, hOK]⟩
  obtain ⟨hm, hq, hc⟩ := hrows a ha
  exact ⟨hm, by simp [hq, hc]⟩

private def ValidCombination (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → List Family → Prop
  | [], q, _, _, gs => q = 0 ∧ gs = []
  | _ :: _, _, _, _, [] => False
  | n :: ns, q, used, previous, g :: gs =>
    g ∈ colorGroups C S q n ∧ orderedAfter previous n g = true ∧ compatibleWith g used = true ∧
      ValidCombination C S ns (q - quadCount g) (combinedEdges g used) (some (n, groupKey g)) gs

theorem combine_complete {C S : Family} {sizes : List Nat} {q used : Nat}
    {previous : Option (Nat × Nat)} {gs : List Family}
    (h : ValidCombination C S sizes q used previous gs) :
    gs.flatten ∈ combine C S sizes q used previous := by
  induction sizes generalizing gs q used previous with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    simp [combine]
  | cons n ns ih =>
    cases gs with
    | nil => exact h.elim
    | cons g gs =>
      obtain ⟨hm, ho, hl, hv⟩ := h
      rw [combine]
      refine List.mem_flatMap.mpr ⟨g, hm, ?_⟩
      simp only [ho, hl, Bool.and_self, if_true, List.flatten_cons]
      exact List.mem_map.mpr ⟨gs.flatten, ih hv, rfl⟩

theorem layouts_complete {a b : Bool} {q n : Nat} {sizes : List Nat} {S : Family} {gs : List Family}
    (hS : S ∈ singletonCliques a b n) (hq : quadCount (c0Rows a b ++ S) ≤ q)
    (hgs : ValidCombination (c0Rows a b) S sizes (q - quadCount (c0Rows a b ++ S))
      (combinedEdges (c0Rows a b ++ S) 0) none gs) :
    c0Rows a b ++ S ++ gs.flatten ∈ layouts a b q n sizes := by
  have hC : quadCount (c0Rows a b) ≤ q := by
    unfold quadCount at hq ⊢
    rw [List.map_append, List.sum_append] at hq
    omega
  simp only [layouts, if_pos hC, List.mem_flatMap]
  refine ⟨S, hS, ?_⟩
  rw [if_pos hq]
  exact List.mem_map.mpr ⟨gs.flatten, combine_complete hgs, rfl⟩

end C00OtherThreeProof_H1QuadGeometryCheck
end

section
/- The three-block color avoids x in these smaller cores. The color
containing x has exactly two blocks. The checker preserves this distinction. -/

open C00OtherThreeProof_NormalizedCertificate
open C00OtherThreeProof_NormalizedCertificate (block disjoint triplesFrom quadsFrom)
open C00OtherThreeProof_H1QuadGeometryCheck (Row Family vertices additions compatible meets rowEdges quadCount missed pairsOK orderedAfter groupKey combinedEdges additions_complete)
open C00OtherThreeProof_H1QuadGeometryCheck (checkLayout)

namespace C00OtherThreeProof_OtherThreeKernel

private def rows : Family :=
  ((triplesFrom (List.range 12)).map fun r => (block r, 0)) ++
    ((quadsFrom (List.range 11)).map fun r => (block r, 1))

private def size (b : Bool) : Nat := if b then 4 else 3
private def quad (b : Bool) : Nat := if b then 1 else 0

private def base (a b c : Bool) : Family :=
  [(block (List.range (size a)), quad a),
   (block (List.range' (size a) (size b)), quad b),
   (block (List.range' (size a + size b) (size c)), quad c)]

private def first (a b : Bool) : Row := (block [0, size a, size a + size b], 0)

private def avoidsX (r : Row) : Bool := !r.1.vertices.testBit 11

private def singletonRows (a b c : Bool) (s q : Nat) : List Family :=
  let core := base a b c
  let anchor := first a b
  let available := rows.filter fun r => avoidsX r && core.all (meets r) &&
    (anchor :: core).all (compatible r) && meets r anchor
  ((additions (fun r t => meets r t && compatible r t) (s-1) available).map (anchor :: ·)).filter fun extra =>
    quadCount (core ++ extra) ≤ q

private def hasX (g : Family) : Bool := g.any fun r => !avoidsX r

private def nextGroup (C S : Family) (q n used : Nat) : List Family :=
  let available := rows.filter fun row => decide (row.2 ≤ q) &&
    (C ++ S).all (compatible row) && disjoint (rowEdges row) used
  (additions (fun a b => !meets a b) n available).filter fun g =>
    decide (quadCount g ≤ q) && g.any (fun a => !missed S a) && pairsOK C S g

private def xOK (n : Nat) (seen : Bool) (g : Family) : Bool := !hasX g || (!seen && n == 2)

private def checkGroups (C S : Family) :
    List Nat → Nat → Nat → Option (Nat × Nat) → Bool → Family → Bool
  | [], q, _, _, seen, current => if q == 0 && seen then checkLayout current else true
  | n :: ns, q, used, prev, seen, current =>
    (nextGroup C S q n used).all fun g =>
      if orderedAfter prev n g && xOK n seen g then
        checkGroups C S ns (q - quadCount g) (combinedEdges g used) (some (n, groupKey g))
          (seen || hasX g) (current ++ g)
      else true

private def window (a b c : Bool) (s q : Nat) (sizes : List Nat) (start count : Nat) : Bool :=
  let C := base a b c
  let supports := singletonRows a b c s q
  (List.range' start count).all fun i =>
    (supports[i]?).elim true (fun S =>
      checkGroups C S sizes (q - quadCount (C ++ S)) (combinedEdges (C ++ S) 0) none false (C ++ S))

private theorem appendWindows {a b c : Bool} {s q start n k : Nat} {sizes : List Nat}
    (ha : window a b c s q sizes start n = true) (hb : window a b c s q sizes (start + n) k = true) :
    window a b c s q sizes start (n + k) = true := by
  unfold window at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

private theorem repeatWindows {a b c : Bool} {s q : Nat} {sizes : List Nat} (start count : Nat)
    (h : ∀ i : Fin count, window a b c s q sizes (start + i.val) 1 = true) :
    window a b c s q sizes start count = true := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have hp : window a b c s q sizes start n = true := ih (fun i => h ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩)
    exact appendWindows hp (h ⟨n, Nat.lt_succ_self n⟩)

private def FitsGroup (C S : Family) (q n used : Nat) (g : Family) : Prop :=
  g.length = n ∧ (∀ a ∈ g, a ∈ rows ∧ a.2 ≤ q ∧ (C ++ S).all (compatible a) = true ∧
    disjoint (rowEdges a) used = true) ∧
  g.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true) ∧
  quadCount g ≤ q ∧ g.any (fun a => !missed S a) = true ∧ pairsOK C S g = true

private def Fits (C S : Family) : List Nat → Nat → Nat → Option (Nat × Nat) → Bool → List Family → Prop
  | [], q, _, _, seen, [] => q = 0 ∧ seen = true
  | n :: ns, q, used, prev, seen, g :: gs =>
    FitsGroup C S q n used g ∧ orderedAfter prev n g = true ∧ xOK n seen g = true ∧
    Fits C S ns (q - quadCount g) (combinedEdges g used) (some (n, groupKey g)) (seen || hasX g) gs
  | _, _, _, _, _, _ => False

private theorem nextGroup_mem {C S : Family} {q n used : Nat} {g : Family} (h : FitsGroup C S q n used g) :
    g ∈ nextGroup C S q n used := by
  obtain ⟨hlen, hrows, hp, hquad, hhit, hpairs⟩ := h
  refine List.mem_filter.mpr ⟨?_, by simp [hquad, hhit, hpairs]⟩
  apply additions_complete hlen _ hp
  intro a ha
  obtain ⟨hrow, hq, hc, hused⟩ := hrows a ha
  exact List.mem_filter.mpr ⟨hrow, by simp [hq, hc, hused]⟩

private theorem checkGroups_sound {C S : Family} {sizes : List Nat} {q used : Nat}
    {prev : Option (Nat × Nat)} {seen : Bool} {current : Family} {gs : List Family}
    (hCheck : checkGroups C S sizes q used prev seen current = true)
    (hFit : Fits C S sizes q used prev seen gs) : checkLayout (current ++ gs.flatten) = true := by
  induction sizes generalizing q used prev seen current gs with
  | nil =>
    cases gs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hFit
      simpa [checkGroups] using hCheck
    | cons g gs => exact False.elim hFit
  | cons n ns ih =>
    cases gs with
    | nil => exact False.elim hFit
    | cons g gs =>
      obtain ⟨hg, horder, hx, hnext⟩ := hFit
      unfold checkGroups at hCheck
      have hh := List.all_eq_true.mp hCheck g (nextGroup_mem hg)
      simp only [horder, hx, Bool.and_self, if_true] at hh
      simpa [List.append_assoc] using ih hh hnext

private theorem singletonRows_mem {a b c : Bool} {s q : Nat} {tail : Family}
    (hlen : tail.length = s - 1)
    (hrows : ∀ r ∈ tail, r ∈ rows ∧ avoidsX r = true ∧ (base a b c).all (meets r) = true ∧
      (first a b :: base a b c).all (compatible r) = true ∧ meets r (first a b) = true)
    (hp : tail.Pairwise fun r t => vertices r < vertices t ∧ (meets r t && compatible r t) = true)
    (hquad : quadCount (base a b c ++ (first a b :: tail)) ≤ q) :
    first a b :: tail ∈ singletonRows a b c s q := by
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tail, ?_, rfl⟩, decide_eq_true hquad⟩
  apply additions_complete hlen _ hp
  intro r hr
  obtain ⟨ha, hb, hc, hd, he⟩ := hrows r hr
  exact List.mem_filter.mpr ⟨ha, by simp [hb, hc, hd, he]⟩

theorem checked_layout {a b c : Bool} {s q limit : Nat} {sizes : List Nat} {S : Family} {gs : List Family}
    (hCount : (singletonRows a b c s q).length ≤ limit)
    (hCheck : window a b c s q sizes 0 limit = true) (hS : S ∈ singletonRows a b c s q)
    (hFit : Fits (base a b c) S sizes (q - quadCount (base a b c ++ S))
      (combinedEdges (base a b c ++ S) 0) none false gs) :
    checkLayout (base a b c ++ S ++ gs.flatten) = true := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hS
  have hIn : i ∈ List.range' 0 limit := List.mem_range'.mpr ⟨i, hi.trans_le hCount, by simp⟩
  have h := List.all_eq_true.mp hCheck i hIn
  change ((singletonRows a b c s q)[i]?).elim true _ = true at h
  rw [List.getElem?_eq_some_iff.mpr ⟨hi, he⟩] at h
  exact checkGroups_sound h hFit

end C00OtherThreeProof_OtherThreeKernel
end

section
/- Put the three blocks of the chosen color first, each beginning
with its intersection with the singleton triple. Label x last. -/

open Finset C00OtherThreeProof_EncodedFamily C00OtherThreeProof_OrderedPointLabels
open scoped Classical
open private V B I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.hx_not suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)
open C00OtherThreeProof_EightCliques (large_max)
open C00OtherThreeProof_H1NormalizedBase (orderFirst orderFirst_set orderFirst_nodup orderFirst_len nodup_union)
open C00OtherThreeProof_OtherThreeKernel (size)

namespace C00OtherThreeProof_OtherThreeLabels

private structure Labels (D : Circumstances) (f : I) (T : Large D) where
  e : V ≃ Fin 12
  xLast : (e (Circumstances.x D)).val = 11
  A : Large D
  B : Large D
  C : Large D
  hclass : cblk (Circumstances.c D) f = {A,B,C}
  distinctAB : A ≠ B
  distinctAC : A ≠ C
  distinctBC : B ≠ C
  a : Bool
  b : Bool
  c : Bool
  okay : !(a && b && c) = true
  aSize : A.1.card = size a
  bSize : B.1.card = size b
  cSize : C.1.card = size c
  aLabels : Encodes e.toEmbedding (List.range (size a)) A.1
  bLabels : Encodes e.toEmbedding (List.range' (size a) (size b)) B.1
  cLabels : Encodes e.toEmbedding (List.range' (size a + size b) (size c)) C.1
  rootLabels : Encodes e.toEmbedding [0, size a, size a + size b] T.1

private theorem size_is (D : Circumstances) (T : Large D) : T.1.card = size (decide (T.1.card = 4)) := by
  have hlo := (mem_filter.mp T.2).2
  have hhi := large_max D T
  unfold size
  simp only [decide_eq_true_eq]
  split <;> omega

set_option maxHeartbeats 2400000 in
theorem normalize (D : Circumstances) (hc : colorSize D = 2) {f : I}
    (hf : csz (Circumstances.c D) f = 3) (T : Large D)
    (ht : csz (Circumstances.c D) (Circumstances.c D T) = 1) (ht3 : T.1.card = 3) :
    Nonempty (Labels D f T) := by
  let S := cblk (Circumstances.c D) f
  have hS3 : S.card = 3 := hf
  have hfs : f ≠ SubA2Frame.i3 (Circumstances.labels D) := by
    intro he
    rw [he] at hf
    change csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 2 at hc
    omega
  obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < S.card)
  have hS2 : (S.erase A).card = 2 := by rw [card_erase_of_mem hA, hS3]
  obtain ⟨B, C, hBC, hset⟩ := card_eq_two.mp hS2
  have hB' : B ∈ S.erase A := hset.symm ▸ mem_insert_self _ _
  have hC' : C ∈ S.erase A := hset.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hBA, hB⟩ := mem_erase.mp hB'
  obtain ⟨hCA, hC⟩ := mem_erase.mp hC'
  have hClass : S = {A, B, C} := by rw [← insert_erase hA, hset]
  have hAB := proper_disjoint D hA hB hBA.symm
  have hAC := proper_disjoint D hA hC hCA.symm
  have hBCd := proper_disjoint D hB hC hBC
  have hit (R : Large D) (hr : R ∈ S) : (R.1 ∩ T.1).Nonempty :=
    suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hf ht hr
      (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  obtain ⟨u, hu⟩ := hit A hA
  obtain ⟨v, hv⟩ := hit B hB
  obtain ⟨w, hw⟩ := hit C hC
  have huv : u ≠ v := fun he => disjoint_left.mp hAB (mem_inter.mp hu).1 (he.symm ▸ (mem_inter.mp hv).1)
  have huw : u ≠ w := fun he => disjoint_left.mp hAC (mem_inter.mp hu).1 (he.symm ▸ (mem_inter.mp hw).1)
  have hvw : v ≠ w := fun he => disjoint_left.mp hBCd (mem_inter.mp hv).1 (he.symm ▸ (mem_inter.mp hw).1)
  have htEq : T.1 = {u,v,w} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (mem_inter.mp hu).2
      · exact (mem_inter.mp hv).2
      · exact (mem_inter.mp hw).2
    · rw [card_insert_of_notMem (by simp [huv,huw]), card_pair hvw, ht3]
  let x := Circumstances.x D
  have xnot (R : Large D) (hr : R ∈ S) : x ∉ R.1 := SubA2Frame.hx_not (Circumstances.labels D) f hfs R hr
  let U := A.1 ∪ B.1 ∪ C.1
  have hxU : x ∉ U := by simp [U, xnot A hA, xnot B hB, xnot C hC]
  let sa := orderFirst A.1 u
  let sb := orderFirst B.1 v
  let sc := orderFirst C.1 w
  let tail := ((univ : Finset V) \ insert x U).toList
  let word := sa ++ sb ++ sc ++ tail ++ [x]
  have saSet : sa.toFinset = A.1 := orderFirst_set (mem_inter.mp hu).1
  have sbSet : sb.toFinset = B.1 := orderFirst_set (mem_inter.mp hv).1
  have scSet : sc.toFinset = C.1 := orderFirst_set (mem_inter.mp hw).1
  have tails : tail.toFinset = (univ : Finset V) \ insert x U := toList_toFinset _
  have habc : (sa ++ sb ++ sc).toFinset = U := by simp [U, saSet, sbSet, scSet, List.toFinset_append]
  have habcN : (sa ++ sb ++ sc).Nodup := by
    have hI : Disjoint (sa.toFinset ∪ sb.toFinset) sc.toFinset := by rw [saSet, sbSet, scSet, disjoint_union_left]; exact ⟨hAC,hBCd⟩
    apply nodup_union (nodup_union (orderFirst_nodup _ _) (orderFirst_nodup _ _) (by rw [saSet,sbSet]; exact hAB)) (orderFirst_nodup _ _)
    simpa only [List.toFinset_append] using hI
  have hpreN : (sa ++ sb ++ sc ++ tail).Nodup := by
    apply nodup_union habcN (nodup_toList _)
    rw [habc, tails]
    exact disjoint_left.mpr fun _ hu' ht' => (mem_sdiff.mp ht').2 (mem_insert_of_mem hu')
  have hpre : (sa ++ sb ++ sc ++ tail).toFinset = univ \ {x} := by
    rw [List.toFinset_append, habc, tails]
    ext z
    by_cases hz : z ∈ U <;> by_cases hxz : z = x <;> simp [hz, hxz]
    all_goals first | exact hxU | exact (hxU (hxz ▸ hz)).elim
  have hN : word.Nodup := by
    apply nodup_union hpreN (by simp)
    rw [hpre]
    simp
  have hlen : word.length = 12 := by
    rw [← List.toFinset_card_of_nodup hN]
    change ((sa ++ sb ++ sc ++ tail ++ [x]).toFinset).card = 12
    rw [List.toFinset_append, hpre]
    simp
  let l := label word hN hlen (by rfl)
  let a := decide (A.1.card = 4)
  let b := decide (B.1.card = 4)
  let c := decide (C.1.card = 4)
  have la : sa.length = size a := (orderFirst_len (mem_inter.mp hu).1).trans (size_is D A)
  have lb : sb.length = size b := (orderFirst_len (mem_inter.mp hv).1).trans (size_is D B)
  have lc : sc.length = size c := (orderFirst_len (mem_inter.mp hw).1).trans (size_is D C)
  have hlenPre : (sa ++ sb ++ sc ++ tail).length = 11 := by
    have hlen' := hlen
    change ((sa ++ sb ++ sc ++ tail) ++ [x]).length = 12 at hlen'
    rw [List.length_append] at hlen'
    simp only [List.length_cons, List.length_nil] at hlen'
    omega
  have hx : (l x).val = 11 := by
    have hh := label_get word hN hlen (by rfl) ⟨11, by rw [hlen]; decide⟩
    have he : word[11]'(by rw [hlen]; decide) = x := by
      change (sa ++ sb ++ sc ++ tail ++ [x])[11]'_ = x
      rw [List.getElem_append_right (by omega)]
      simp [hlenPre]
    simpa only [List.get_eq_getElem, he] using hh
  have hvalid : !(a && b && c) = true := by
    have htotal : size a + size b + size c + tail.length = 11 := by
      simpa only [List.length_append, la, lb, lc] using hlenPre
    cases ha : a <;> cases hb : b <;> cases hc' : c <;> simp
    simp [ha, hb, hc', size] at htotal <;> omega
  have hLA : Encodes l.toEmbedding (List.range (size a)) A.1 := by
    have hh := segment ([] : List V) sa (sb ++ sc ++ tail ++ [x])
      (by simpa [word, List.append_assoc] using hN) (by simpa [word, List.append_assoc] using hlen) (by rfl)
    simpa [l, word, List.append_assoc, saSet, la, List.range_eq_range'] using hh
  have hLB : Encodes l.toEmbedding (List.range' (size a) (size b)) B.1 := by
    have hh := segment sa sb (sc ++ tail ++ [x])
      (by simpa [word, List.append_assoc] using hN) (by simpa [word, List.append_assoc] using hlen) (by rfl)
    simpa [l, word, List.append_assoc, sbSet, la, lb] using hh
  have hLC : Encodes l.toEmbedding (List.range' (size a + size b) (size c)) C.1 := by
    have hh := segment (sa ++ sb) sc (tail ++ [x])
      (by simpa [word, List.append_assoc] using hN) (by simpa [word, List.append_assoc] using hlen) (by rfl)
    simpa [l, word, List.append_assoc, scSet, List.length_append, la, lb, lc] using hh
  have head (P Q R : List V) (hword : word = P ++ Q ++ R) {y : V} (hQ : Q.head? = some y) :
      (l y).val = P.length := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hQ
    have hi : P.length < word.length := by simp only [hword, List.length_append, List.length_cons]; omega
    have hget : word[P.length] = y := by
      revert hi
      rw [hword]
      intro hi
      rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons]; omega)]
      rw [List.getElem_append_right (by omega)]
      simp
    have hh := label_get word hN hlen (by rfl) ⟨P.length, hi⟩
    simpa only [List.get_eq_getElem, hget] using hh
  have hLu : (l u).val = 0 := head [] sa (sb ++ sc ++ tail ++ [x]) (by simp [word, List.append_assoc]) rfl
  have hLv : (l v).val = size a := (head sa sb (sc ++ tail ++ [x]) (by simp [word,List.append_assoc]) rfl).trans la
  have hLw : (l w).val = size a + size b := (head (sa ++ sb) sc (tail ++ [x]) (by simp [word,List.append_assoc]) rfl).trans (by simp [la,lb])
  refine ⟨⟨l, hx, A, B, C, hClass, hBA.symm, hCA.symm, hBC, a, b, c, hvalid,
    size_is D A, size_is D B, size_is D C, hLA, hLB, hLC, ?_⟩⟩
  intro i
  rw [htEq]
  simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton, Equiv.toEmbedding_apply]
  grind

end C00OtherThreeProof_OtherThreeLabels
end

section
/- The packed rows preserve linearity, intersections, and quad counts. -/

open Finset C00OtherThreeProof_EncodedFamily C00OtherThreeProof_NormalizedCertificate
open scoped Classical
open private V Triples td
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.labels Circumstances.oneLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_EightCliques (linear large_max)
open C00OtherThreeProof_NormalizedCertificate (block block_disjoint_sound triplesFrom quadsFrom disjoint)
open C00OtherThreeProof_MaskBridge (vertex_mask_bit)
open C00OtherThreeProof_EncodedFamily (embedIndex)
open C00OtherThreeProof_H1QuadGeometryCheck (vertices meets compatible)

namespace C00OtherThreeProof_H1PackedRows

private noncomputable def encode (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) : Block × Nat :=
  (block (enumerate l T.1), if T.1.card = 4 then 1 else 0)

theorem x_only_tx (D : Circumstances) {T : Large D} (hx : Circumstances.x D ∈ T.1) :
    T = SubA2Frame.Tx (Circumstances.labels D) := by
  let K := SubA2Frame.Tx (Circumstances.labels D)
  let U := (Triples (Circumstances.M D)).filter fun A => Circumstances.x D ∈ A
  have hU : U.card = 1 := Circumstances.oneLarge D
  have hTx : Circumstances.x D ∈ K.1 := by rw [SubA2Frame.hTx_eq]; simp [K]
  apply Subtype.ext
  exact card_le_one.mp hU.le T.1 (mem_filter.mpr ⟨T.2, hx⟩) K.1 (mem_filter.mpr ⟨K.2, hTx⟩)

private theorem list_range' {n : Nat} (h0 : 0 < n) (h12 : n < 12) :
    n ∈ List.range' 1 11 :=
  List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩

private theorem triple_from {allowed : List Nat} {a b c : Nat} (ha : a ∈ allowed) (hb : b ∈ allowed)
    (hc : c ∈ allowed) (hab : a < b) (hbc : b < c) :
    [a, b, c] ∈ triplesFrom (allowed) := by
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr
    ⟨b, hb, List.mem_filterMap.mpr ⟨c, hc, by simp [hab, hbc]⟩⟩⟩

set_option maxHeartbeats 900000 in
theorem candidate_in {D : Circumstances} (l : V ↪ Fin 12)
    (T : Large D) (allowed : List Nat) (hdom : ∀ j ∈ enumerate l T.1, j ∈ allowed) :
    encode l T ∈ ((triplesFrom allowed).map fun r => (block r,0)) ++
      ((quadsFrom allowed).map fun r => (block r,1)) := by
  let ns := T.1.map (embedIndex l)
  have e (j : Nat) : j ∈ ns.sort ↔ j ∈ enumerate l T.1 := by
    rw [mem_sort, enumerate_encodes l T.1 j, mem_map]
    rfl
  have domain {j : Nat} (hj : j ∈ ns.sort) : j ∈ allowed := hdom j ((e j).mp hj)
  have hp := ns.sortedLT_sort.pairwise
  by_cases h4 : T.1.card = 4
  · have hlen : ns.sort.length = 4 := by rw [length_sort, card_map, h4]
    rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e', tail⟩⟩⟩⟩⟩
    all_goals try simp [hsort] at hlen
    rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).1 d (by simp)
    have hq : [a, b, c, d] ∈ quadsFrom (allowed) := by
      apply List.mem_flatMap.mpr
      refine ⟨a, domain (by rw [hsort]; simp), List.mem_filterMap.mpr ⟨[b, c, d], ?_, by simp [hab]⟩⟩
      exact triple_from (domain (by rw [hsort]; simp)) (domain (by rw [hsort]; simp))
        (domain (by rw [hsort]; simp)) hbc hcd
    have hsame : block (enumerate l T.1) = block [a, b, c, d] := by
      apply C00OtherThreeProof_MaskBridge.block_eq_of_mem
      intro n
      rw [← hsort]
      exact (e n).symm
    rw [encode, if_pos h4, hsame]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
  · have hmin := (mem_filter.mp T.2).2
    have hmax := large_max D T
    have h3 : T.1.card = 3 := by omega
    have hlen : ns.sort.length = 3 := by rw [length_sort, card_map, h3]
    rcases hsort : ns.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    all_goals try simp [hsort] at hlen
    rw [hsort] at hp
    have hab := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 c (by simp)
    have ht := triple_from (domain (by rw [hsort]; simp)) (domain (by rw [hsort]; simp))
      (domain (by rw [hsort]; simp)) hab hbc
    have hsame : block (enumerate l T.1) = block [a, b, c] := by
      apply C00OtherThreeProof_MaskBridge.block_eq_of_mem
      intro n
      rw [← hsort]
      exact (e n).symm
    rw [encode, if_neg h4, hsame]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩)

theorem candidate (D : Circumstances) (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 0)
    (T : Large D) (hn : T ≠ SubA2Frame.Tx (Circumstances.labels D)) :
    encode l T ∈ C00OtherThreeProof_H1QuadGeometryCheck.candidateRows := by
  apply candidate_in l T
  intro j hj
  obtain ⟨v,hv,rfl⟩ := (enumerate_encodes l T.1 j).mp hj
  apply list_range' _ (l v).isLt
  by_contra h
  have he := l.injective (Fin.ext (show (l v).val = (l (Circumstances.x D)).val by omega))
  exact hn (x_only_tx D (he ▸ hv))

theorem vertices_bound (l : V ↪ Fin 12) {D : Circumstances} (A : Large D) :
    vertices (encode l A) < 4096 := by
  change (block (enumerate l A.1)).vertices < 2 ^ 12
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  cases he : (block (enumerate l A.1)).vertices.testBit i
  · rfl
  · obtain ⟨v, _, hv⟩ := (enumerate_encodes l A.1 i).mp ((vertex_mask_bit _ _).mp he)
    exact (show False from (Nat.not_lt_of_ge hi) (hv ▸ (l v).isLt)).elim

theorem vertices_injective (l : V ↪ Fin 12) (D : Circumstances) :
    Function.Injective (fun A : Large D => vertices (encode l A)) := by
  intro A B h
  apply Subtype.ext
  ext v
  have hv (T : Large D) : (vertices (encode l T)).testBit (l v).val = true ↔ v ∈ T.1 := by
    change (block (enumerate l T.1)).vertices.testBit (l v).val = true ↔ _
    rw [vertex_mask_bit, enumerate_encodes]
    constructor
    · rintro ⟨z, hz, he⟩
      exact l.injective (Fin.ext he) ▸ hz
    · intro h
      exact ⟨v, h, rfl⟩
  change vertices (encode l A) = vertices (encode l B) at h
  rw [← hv A, ← hv B, h]

theorem linear_encodes (D : Circumstances) (l : V ↪ Fin 12) {A B : Large D} (hAB : A ≠ B) :
    compatible (encode l A) (encode l B) = true :=
  beq_iff_eq.mpr (mask_linear (enumerate_encodes l A.1) (enumerate_encodes l B.1) (linear D hAB))

theorem meets_encodes (l : V ↪ Fin 12) {D : Circumstances} (A B : Large D) :
    meets (encode l A) (encode l B) = true ↔ (A.1 ∩ B.1).Nonempty := by
  unfold meets vertices encode disjoint
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hbit : ((block (enumerate l A.1)).vertices.testBit i &&
        (block (enumerate l B.1)).vertices.testBit i) with
    | false => rfl
    | true =>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hbit
      obtain ⟨a, haA, hai⟩ := (enumerate_encodes l A.1 i).mp ((vertex_mask_bit _ _).mp ha)
      obtain ⟨b, hbB, hbi⟩ := (enumerate_encodes l B.1 i).mp ((vertex_mask_bit _ _).mp hb)
      have he : a = b := l.injective (Fin.ext (hai.trans hbi.symm))
      exact (hn ⟨a, mem_inter.mpr ⟨haA, he.symm ▸ hbB⟩⟩).elim
  · rintro ⟨v, hv⟩ hz
    exact block_disjoint_sound hz (l v).val
      ((enumerate_encodes l A.1 _).mpr ⟨v, (mem_inter.mp hv).1, rfl⟩)
      ((enumerate_encodes l B.1 _).mpr ⟨v, (mem_inter.mp hv).2, rfl⟩)

end C00OtherThreeProof_H1PackedRows
end

section
/- Remove a two-block color by assigning its blocks to two distinct
singleton colors when each new pair is disjoint. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OtherThreeProof_EightColoring (Large)

namespace C00OtherThreeProof_DoubleIntoSingletons

private theorem singleton_unique (D : Circumstances) (s : Large D)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1) :
    ∀ t : Large D, Circumstances.c D t = Circumstances.c D s → t = s := by
  let C := cblk (Circumstances.c D) (Circumstances.c D s)
  have hsC : s ∈ C := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
  have hC : C = {s} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hsC) (by rw [card_singleton]; exact hs.le)
  intro t ht
  have htC : t ∈ C := mem_filter.mpr ⟨mem_attach _ _, ht⟩
  rw [hC, mem_singleton] at htC
  exact htC

private theorem disjoint_contradiction {D : Circumstances} {u v : Large D}
    (h : Disjoint u.1 v.1) (hm : (u.1 ∩ v.1).Nonempty) : False := by
  obtain ⟨p, hp⟩ := hm
  exact disjoint_left.mp h (mem_inter.mp hp).1 (mem_inter.mp hp).2

set_option maxHeartbeats 650000 in
theorem merge_singletons (D : Circumstances) (a b : Large D) (hab : a ≠ b)
    (ha : csz (Circumstances.c D) (Circumstances.c D a) = 1)
    (hb : csz (Circumstances.c D) (Circumstances.c D b) = 1)
    (hd : Disjoint a.1 b.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c b else c u
  have hc : c b ≠ c a := fun h => hab (singleton_unique D a ha b h).symm
  have hp : Proper p := by
    intro u v huv hmeet he
    by_cases h : u = a
    · subst u
      have hcol : c v = c b := by simpa [p, huv.symm] using he.symm
      have hv := singleton_unique D b hb v hcol
      exact disjoint_contradiction hd (hv ▸ hmeet)
    by_cases hv : v = a
    · subst v
      have hcol : c u = c b := by simpa [p, h] using he
      have hu := singleton_unique D b hb u hcol
      exact disjoint_contradiction hd.symm (hu ▸ hmeet)
    exact Circumstances.proper D u v huv hmeet (by simpa [p, h, hv] using he)
  have havoid (u : Large D) : p u ≠ c a := by
    by_cases h : u = a
    · simpa [p, h] using hc
    · simpa [p, h] using (fun he => h (singleton_unique D a ha u he) : c u ≠ c a)
  have hpos := csz_pos_of_no6 hp (Circumstances.noSix D) (c a)
  have he : cblk p (c a) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p (c a)).card at hpos
  rw [he, card_empty] at hpos
  omega

set_option maxHeartbeats 850000 in
theorem contradiction (D : Circumstances) (g : I) (a b s t : Large D)
    (hab : a ≠ b) (hst : s ≠ t) (hg : cblk (Circumstances.c D) g = {a, b})
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (ht : csz (Circumstances.c D) (Circumstances.c D t) = 1)
    (has : Disjoint a.1 s.1) (hbt : Disjoint b.1 t.1) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u => if u = a then c s else if u = b then c t else c u
  have hsize : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hsg : c s ≠ g := fun he => by
    have hn : csz c (c s) = 1 := hs
    rw [he] at hn
    omega
  have htg : c t ≠ g := fun he => by
    have hn : csz c (c t) = 1 := ht
    rw [he] at hn
    omega
  have hcols : c s ≠ c t := fun he => hst (singleton_unique D t ht s he)
  have hp_a : p a = c s := by simp [p]
  have hp_b : p b = c t := by simp [p, hab.symm]
  have hp_other {u : Large D} (hua : u ≠ a) (hub : u ≠ b) : p u = c u := by simp [p, hua, hub]
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hua : u = a
    · subst u
      have hva : v ≠ a := huv.symm
      by_cases hvb : v = b
      · exact hcols (by simpa [hvb, hp_a, hp_b] using he)
      · rw [hp_a, hp_other hva hvb] at he
        have eq := singleton_unique D s hs v he.symm
        exact disjoint_contradiction has (eq ▸ hmeet)
    by_cases hub : u = b
    · subst u
      have hvb : v ≠ b := huv.symm
      by_cases hva : v = a
      · exact hcols (by simpa [hva, hp_a, hp_b] using he.symm)
      · rw [hp_b, hp_other hva hvb] at he
        have eq := singleton_unique D t ht v he.symm
        exact disjoint_contradiction hbt (eq ▸ hmeet)
    by_cases hva : v = a
    · subst v
      rw [hp_other hua hub, hp_a] at he
      have eq := singleton_unique D s hs u he
      exact disjoint_contradiction has.symm (eq ▸ hmeet)
    by_cases hvb : v = b
    · subst v
      rw [hp_other hua hub, hp_b] at he
      have eq := singleton_unique D t ht u he
      exact disjoint_contradiction hbt.symm (eq ▸ hmeet)
    rw [hp_other hua hub, hp_other hva hvb] at he
    exact Circumstances.proper D u v huv hmeet he
  have havoid (u : Large D) : p u ≠ g := by
    by_cases hua : u = a
    · rwa [hua, hp_a]
    by_cases hub : u = b
    · rwa [hub, hp_b]
    rw [hp_other hua hub]
    intro he
    have hu : u ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _, he⟩
    rw [hg, mem_insert, mem_singleton] at hu
    exact hu.elim hua hub
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have he : cblk p g = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => havoid u (mem_filter.mp hu).2
  change 1 ≤ (cblk p g).card at hpos
  rw [he, card_empty] at hpos
  omega

end C00OtherThreeProof_DoubleIntoSingletons
end

section
/- Remove a color when each of its blocks can move to a singleton
color whose block is disjoint from it. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Paint Proper cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.noSix
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_DoubleIntoSingletons (singleton_unique)

namespace C00OtherThreeProof_IntoSingletons

set_option maxHeartbeats 800000 in
theorem contradiction (D : Circumstances) (g : I)
    (pick : {a : Large D // Circumstances.c D a = g} → Large D)
    (hs : ∀ a, csz (Circumstances.c D) (Circumstances.c D (pick a)) = 1)
    (hgo : ∀ a, Circumstances.c D (pick a) ≠ g)
    (hd : ∀ a, Disjoint a.val.val (pick a).val) : False := by
  let c := Circumstances.c D
  let p : Paint (Circumstances.M D) 7 := fun u =>
    if h : c u = g then c (pick ⟨u, h⟩) else c u
  have hmove {u : Large D} (hu : c u = g) : p u = c (pick ⟨u, hu⟩) :=
    dif_pos hu
  have hstay {u : Large D} (hu : c u ≠ g) : p u = c u := dif_neg hu
  have hproper : Proper p := by
    intro u v huv hmeet he
    by_cases hu : c u = g
    · rw [hmove hu] at he
      by_cases hv : c v = g
      · exact Circumstances.proper D u v huv hmeet (hu.trans hv.symm)
      · rw [hstay hv] at he
        have hp := singleton_unique D (pick ⟨u, hu⟩) (hs ⟨u, hu⟩) v he.symm
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨u, hu⟩) (mem_inter.mp hz).1 (hp ▸ (mem_inter.mp hz).2)
    · rw [hstay hu] at he
      by_cases hv : c v = g
      · rw [hmove hv] at he
        have hp := singleton_unique D (pick ⟨v, hv⟩) (hs ⟨v, hv⟩) u he
        obtain ⟨z, hz⟩ := hmeet
        exact disjoint_left.mp (hd ⟨v, hv⟩) (mem_inter.mp hz).2 (hp ▸ (mem_inter.mp hz).1)
      · rw [hstay hv] at he
        exact Circumstances.proper D u v huv hmeet he
  have havoid (a : Large D) : p a ≠ g := by
    by_cases h : c a = g
    · exact (hmove h).symm ▸ hgo ⟨a, h⟩
    · rw [hstay h]
      exact h
  have hpos := csz_pos_of_no6 hproper (Circumstances.noSix D) g
  have hempty : cblk p g = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun a ha => havoid a (mem_filter.mp ha).2
  change 1 ≤ (cblk p g).card at hpos
  rw [hempty, card_empty] at hpos
  omega

end C00OtherThreeProof_IntoSingletons
end

section
/- A balanced coloring cannot replace classes of sizes three, two,
and one by three compatible pairs. -/

open Finset
open scoped Classical
open private I Paint Proper cblk csz balScore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.proper Circumstances.balanced
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_DoubleIntoSingletons (singleton_unique)

namespace C00OtherThreeProof_BalanceExchange

set_option maxHeartbeats 1300000 in
theorem contradiction (D : Circumstances) (f g : I) (a b w s : Large D)
    (hf : csz (Circumstances.c D) f = 3)
    (hg : cblk (Circumstances.c D) g = {a, b}) (hab : a ≠ b)
    (hw : Circumstances.c D w = f)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hfg : f ≠ g) (has : Disjoint a.1 s.1) (hwb : Disjoint w.1 b.1) : False := by
  let c := Circumstances.c D
  let k := c s
  change c w = f at hw
  change csz c f = 3 at hf
  change csz c k = 1 at hs
  have hszG : csz c g = 2 := by change (cblk c g).card = 2; rw [hg, card_pair hab]
  have hkf : k ≠ f := by
    intro h
    change csz c k = 1 at hs
    rw [h, hf] at hs
    omega
  have hkg : k ≠ g := by
    intro h
    change csz c k = 1 at hs
    rw [h, hszG] at hs
    omega
  have ha : c a = g := (mem_filter.mp (show a ∈ cblk c g by rw [hg]; simp)).2
  have hb : c b = g := (mem_filter.mp (show b ∈ cblk c g by rw [hg]; simp)).2
  have haw : a ≠ w := fun h => hfg (hw.symm.trans (h ▸ ha))
  have hbw : b ≠ w := fun h => hfg (hw.symm.trans (h ▸ hb))
  have has' : a ≠ s := fun h => hkg ((congrArg c h).symm.trans ha)
  have hws' : w ≠ s := fun h => hkf ((congrArg c h).symm.trans hw)
  let p : Paint (Circumstances.M D) 7 := fun T =>
    if T = a then k else if T = w then g else c T
  have pa : p a = k := by simp [p]
  have pw : p w = g := by simp [p, haw.symm]
  have pcopy {T : Large D} (hTa : T ≠ a) (hTw : T ≠ w) : p T = c T := by simp [p, hTa, hTw]
  have pk_only {T : Large D} (hne : T ≠ a) (h : p T = k) : T = s := by
    have hn : T ≠ w := fun he => hkg (((he ▸ h).symm).trans pw)
    exact singleton_unique D s hs T ((pcopy hne hn).symm.trans h)
  have pg_only {T : Large D} (hne : T ≠ w) (h : p T = g) : T = b := by
    have hn : T ≠ a := fun he => hkg (pa.symm.trans (he ▸ h))
    have hm : T ∈ cblk c g := mem_filter.mpr ⟨mem_attach _ _, (pcopy hn hne).symm.trans h⟩
    rw [hg, mem_insert, mem_singleton] at hm
    exact hm.resolve_left hn
  have hp : Proper p := by
    intro T U hTU hmeet he
    obtain ⟨v, hv⟩ := hmeet
    obtain ⟨hvT, hvU⟩ := mem_inter.mp hv
    by_cases hTa : T = a
    · subst T
      have he' := pk_only hTU.symm (he.symm.trans pa)
      exact disjoint_left.mp has hvT (he' ▸ hvU)
    by_cases hTw : T = w
    · subst T
      have he' := pg_only hTU.symm (he.symm.trans pw)
      exact disjoint_left.mp hwb hvT (he' ▸ hvU)
    by_cases hUa : U = a
    · subst U
      have he' := pk_only hTa (he.trans pa)
      exact disjoint_left.mp has hvU (he' ▸ hvT)
    by_cases hUw : U = w
    · subst U
      have he' := pg_only hTw (he.trans pw)
      exact disjoint_left.mp hwb hvU (he' ▸ hvT)
    exact Circumstances.proper D T U hTU ⟨v, hv⟩
      ((pcopy hTa hTw).symm.trans (he.trans (pcopy hUa hUw)))
  have hwm : w ∈ cblk c f := mem_filter.mpr ⟨mem_attach _ _, hw⟩
  have hfSize : csz p f = 2 := by
    have he : cblk p f = (cblk c f).erase w := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_erase]
      by_cases hTa : T = a
      · subst T
        simp [pa, hkf, ha, hfg.symm]
      · by_cases hTw : T = w
        · subst T
          simp [pw, hfg.symm]
        · simp [pcopy hTa hTw, hTw]
    change (cblk p f).card = 2
    rw [he, card_erase_of_mem hwm]
    change csz c f - 1 = 2
    rw [hf]
  have hgSize : csz p g = 2 := by
    have he : cblk p g = {w, b} := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases hT : T = w
        · exact Or.inl hT
        · exact Or.inr (pg_only hT h)
      · rintro (rfl | rfl)
        · exact pw
        · exact (pcopy hab.symm hbw).trans hb
    change (cblk p g).card = 2
    rw [he, card_pair hbw.symm]
  have hkSize : csz p k = 2 := by
    have he : cblk p k = {a, s} := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases hT : T = a
        · exact Or.inl hT
        · exact Or.inr (pk_only hT h)
      · rintro (rfl | rfl)
        · exact pa
        · exact pcopy has'.symm hws'.symm
    change (cblk p k).card = 2
    rw [he, card_pair has']
  have hOther (i : I) (hif : i ≠ f) (hig : i ≠ g) (hik : i ≠ k) : csz p i = csz c i := by
    have he : cblk p i = cblk c i := by
      ext T
      simp only [cblk, mem_filter, mem_attach, true_and]
      by_cases hTa : T = a
      · subst T
        simp [pa, ha, hig.symm, hik.symm]
      · by_cases hTw : T = w
        · subst T
          simp [pw, hw, hig.symm, hif.symm]
        · rw [pcopy hTa hTw]
    change (cblk p i).card = (cblk c i).card
    rw [he]
  have term (i : I) : csz p i * csz p i + (if i = f then 5 else 0) =
      csz c i * csz c i + (if i = k then 3 else 0) := by
    by_cases hif : i = f
    · subst i
      simp [hfSize, hf, hkf.symm]
    by_cases hig : i = g
    · subst i
      simp [hgSize, hszG, hfg.symm, hkg.symm]
    by_cases hik : i = k
    · subst i
      simp [hkSize, hs, k, hkf]
    simp [hOther i hif hig hik, hif, hik]
  have sum := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => term i)
  rw [sum_add_distrib, sum_add_distrib] at sum
  have htotal : balScore p + 5 = balScore c + 3 := by
    simpa [balScore] using sum
  have h : balScore c ≤ balScore p := Circumstances.balanced D p hp
  omega

end C00OtherThreeProof_BalanceExchange
end

section
/- The two color checks used in the finite positive-quad search. -/

open Finset
open scoped Classical
open private I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)

namespace C00OtherThreeProof_H1ColorCuts

theorem all_singletons (D : Circumstances) (g : I) (hs : 1 < csz (Circumstances.c D) g)
    (S : List (Large D))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    ∃ a ∈ cblk (Circumstances.c D) g, ∀ b ∈ S, (a.1 ∩ b.1).Nonempty := by
  by_contra h
  have miss (a : {a : Large D // Circumstances.c D a = g}) :
      ∃ b ∈ S, ¬ (a.val.val ∩ b.1).Nonempty := by
    have hnot : ¬ ∀ b ∈ S, (a.val.val ∩ b.1).Nonempty :=
      fun hall => h ⟨a.val, mem_filter.mpr ⟨mem_attach _ _, a.2⟩, hall⟩
    obtain ⟨b, hb⟩ := not_forall.mp hnot
    exact ⟨b, (_root_.not_imp.mp hb).1, (_root_.not_imp.mp hb).2⟩
  let pick := fun a => Classical.choose (miss a)
  have hmem (a) : pick a ∈ S := (Classical.choose_spec (miss a)).1
  refine C00OtherThreeProof_IntoSingletons.contradiction D g pick (fun a => hS _ (hmem a)) ?_ ?_
  · intro a he
    have ha := hS _ (hmem a)
    rw [he] at ha
    omega
  · intro a
    exact disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp (Classical.choose_spec (miss a)).2)

theorem double (D : Circumstances) (hc : colorSize D = 3) (g : I)
    (a b s : Large D) (hg : cblk (Circumstances.c D) g = {a, b}) (hab : a ≠ b)
    (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (has : Disjoint a.1 s.1)
    (w : Large D) (hw : w ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D))) :
    (b.1 ∩ w.1).Nonempty := by
  by_contra h
  have hf : csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 3 := hc
  have hgs : csz (Circumstances.c D) g = 2 := by
    change (cblk (Circumstances.c D) g).card = 2
    rw [hg, card_pair hab]
  have hfg : SubA2Frame.i3 (Circumstances.labels D) ≠ g := by
    intro he
    rw [he] at hf
    omega
  apply C00OtherThreeProof_BalanceExchange.contradiction D _ g a b w s hc hg hab (mem_filter.mp hw).2 hs hfg has
  rw [disjoint_comm, disjoint_iff_inter_eq_empty]
  exact not_nonempty_iff_eq_empty.mp h

theorem meets_distinguished (D : Circumstances) (hc : colorSize D = 3)
    (s w : Large D) (hs : csz (Circumstances.c D) (Circumstances.c D s) = 1)
    (hw : w ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D))) :
    (s.1 ∩ w.1).Nonempty := by
  rw [inter_comm]
  exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hc hs hw
    (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)

end C00OtherThreeProof_H1ColorCuts
end

section
/- A partition into ordered groups gives an enumerated combination
when its groups pass the local tests and have disjoint edge masks. -/

open C00OtherThreeProof_NormalizedCertificate
open C00OtherThreeProof_NormalizedCertificate (disjoint)
open C00OtherThreeProof_H1QuadGeometryCheck (Row Family meets vertices rowEdges quadCount compatible compatibleWith combinedEdges groupKey orderedAfter pairsOK colorGroups missed)
open C00OtherThreeProof_H1QuadGeometryCheck

namespace C00OtherThreeProof_H1GroupedRows

private def validGroup (C S : Family) (rows : Family) : Prop :=
  (∀ a ∈ rows, a ∈ candidateRows ∧ (C ++ S).all (compatible a) = true) ∧
  rows.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true) ∧
  rows.any (fun a => !missed S a) = true ∧ pairsOK C S rows = true

private theorem disjoint_join (a b c : Nat) (hb : disjoint a b = true)
    (hc : disjoint a c = true) : disjoint a (b ||| c) = true := by
  unfold disjoint at *
  rw [beq_iff_eq] at hb hc ⊢
  rw [Nat.and_or_distrib_left, hb, hc]
  decide

private theorem disjoint_prefix {a : Row} {L : Family} {m : Nat}
    (h : ∀ b ∈ L, compatible a b = true) (hm : disjoint (rowEdges a) m = true) :
    disjoint (rowEdges a) (combinedEdges L m) = true := by
  induction L generalizing m with
  | nil => exact hm
  | cons b rest ih =>
    exact ih (fun c hc => h c (by simp [hc]))
      (disjoint_join _ _ _ hm (h b (by simp)))

private theorem quad_nonneg {r : Row} {rows : Family} (h : r ∈ rows) : r.2 ≤ quadCount rows := by
  induction rows with
  | nil => simp at h
  | cons a rest ih =>
    change r.2 ≤ a.2 + quadCount rest
    obtain rfl | h := List.mem_cons.mp h
    · omega
    · have hh := ih h
      omega

private theorem quad_append (xs ys : Family) :
    quadCount (xs ++ ys) = quadCount xs + quadCount ys := by
  simp [quadCount, List.sum_append]

private def follows (g h : Family) : Prop := orderedAfter (some (g.length, groupKey g)) h.length h = true

set_option maxHeartbeats 1200000 in
theorem valid_combination (C S : Family) (groups : List Family) (used : Nat)
    (previous : Option (Nat × Nat))
    (hhead : ∀ g, groups.head? = some g → orderedAfter previous g.length g = true)
    (horder : groups.Pairwise follows)
    (hgroups : ∀ g ∈ groups, validGroup C S g)
    (hcross : groups.Pairwise (fun g h => ∀ b ∈ g, ∀ a ∈ h, compatible a b = true))
    (hused : ∀ a ∈ groups.flatten, disjoint (rowEdges a) used = true) :
    ValidCombination C S (groups.map List.length) (quadCount groups.flatten) used previous groups := by
  induction groups generalizing used previous with
  | nil => simp [ValidCombination, quadCount]
  | cons g gs ih =>
    obtain ⟨ha, hrows, hhit, hp⟩ := hgroups g (by simp)
    simp only [List.map_cons, ValidCombination, List.flatten_cons, quad_append]
    refine ⟨colorGroups_complete rfl ?_ hrows (Nat.le_add_right _ _) hhit hp,
      hhead _ rfl, ?_, ?_⟩
    · intro a ha'
      have hq := quad_nonneg ha'
      exact ⟨(ha _ ha').1, by omega, (ha _ ha').2⟩
    · apply List.all_eq_true.mpr
      intro a ha
      exact hused a (by simp [ha])
    · rw [Nat.add_sub_cancel_left]
      refine ih (combinedEdges g used) _ ?_ (List.pairwise_cons.mp horder).2
        (fun a ha => hgroups _ (by simp [ha])) (List.pairwise_cons.mp hcross).2 ?_
      · intro a h
        exact (List.pairwise_cons.mp horder).1 a (List.mem_of_head? h)
      · intro a ha'
        obtain ⟨j, hj, hA⟩ := List.mem_flatten.mp ha'
        exact disjoint_prefix (fun b hb => (List.pairwise_cons.mp hcross).1 j hj b hb a hA)
          (hused a (by simp [ha']))

theorem disjoint_combined (g h : Family)
    (hsep : ∀ a ∈ g, ∀ b ∈ h, compatible a b = true) :
    ∀ a ∈ g, disjoint (rowEdges a) (combinedEdges h 0) = true := by
  intro a ha
  apply disjoint_prefix (hsep a ha)
  simp [disjoint]

end C00OtherThreeProof_H1GroupedRows
end

section
/- A deterministic sort with a strict key order for lists of distinct
objects whose keys are injective on the list. -/

namespace C00OtherThreeProof_H1SortKeys

variable {α : Type}

private def sorted (key : α → Nat) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (key a ≤ key b)

theorem perm (key : α → Nat) (xs : List α) : (sorted key xs).Perm xs :=
  List.mergeSort_perm _ _

theorem keys_nondec (key : α → Nat) (xs : List α) :
    (sorted key xs).Pairwise (fun a b => key a ≤ key b) := by
  simpa [sorted] using (List.pairwise_mergeSort
    (le := fun a b : α => decide (key a ≤ key b))
    (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact Nat.le_total (key a) (key b)) xs)

theorem keys_strict (key : α → Nat) (xs : List α)
    (hn : xs.Nodup) (hi : ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → a = b) :
    (sorted key xs).Pairwise (fun a b => key a < key b) := by
  have hle := keys_nondec key xs
  have hd := (perm key xs).nodup_iff.mpr hn
  have hm : ∀ a ∈ sorted key xs, ∀ b ∈ sorted key xs, key a = key b → a = b :=
    fun a ha b hb => hi a ((perm key xs).mem_iff.mp ha) b ((perm key xs).mem_iff.mp hb)
  generalize sorted key xs = ys at hle hd hm ⊢
  induction ys with
  | nil => simp
  | cons a ys ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (List.pairwise_cons.mp hle).2 (List.nodup_cons.mp hd).2
      (fun b hb c hc => hm b (by simp [hb]) c (by simp [hc]))⟩
    intro b hb
    have he : key a ≠ key b := fun e => (List.nodup_cons.mp hd).1
      (hm a (by simp) b (by simp [hb]) e ▸ hb)
    exact lt_of_le_of_ne ((List.pairwise_cons.mp hle).1 b hb) he

end C00OtherThreeProof_H1SortKeys
end

section
/- The size distribution of the six colors other than a three-block
distinguished color. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_NormalizeGeometry (classUpper)

namespace C00OtherThreeProof_H1Palettes

private def otherColors (D : Circumstances) : Finset I :=
  univ.erase (SubA2Frame.i3 (Circumstances.labels D))

private def ofSize (D : Circumstances) (n : Nat) : Finset I :=
  (otherColors D).filter fun i => csz (Circumstances.c D) i = n

set_option maxHeartbeats 800000 in
theorem count (D : Circumstances) (hc : colorSize D = 3) :
    (ofSize D 1).card + (ofSize D 2).card + (ofSize D 3).card = 6 ∧
    (ofSize D 1).card + 2 * (ofSize D 2).card + 3 * (ofSize D 3).card + 3 =
      (Triples (Circumstances.M D)).card := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  let A := ofSize D 1
  let B := ofSize D 2
  let C := ofSize D 3
  let R := otherColors D
  have hR : R.card = 6 := by simp [R, otherColors]
  have hfilter (n : Nat) (i : I) : i ∈ ofSize D n ↔ i ∈ R ∧ csz c i = n := mem_filter
  have hre : A ∪ B ∪ C = R := by
    ext i
    simp only [A, B, C, mem_union, hfilter]
    constructor
    · rintro ((ha | hb) | hc)
      · exact ha.1
      · exact hb.1
      · exact hc.1
    · intro hi
      have hp := Circumstances.nonemptyColors D i
      have hiF : i ≠ f := (mem_erase.mp hi).1
      have hle := classUpper D hiF
      change 1 ≤ csz c i at hp
      change csz c i ≤ 3 at hle
      by_cases h1 : csz c i = 1
      · exact Or.inl (Or.inl ⟨hi, h1⟩)
      by_cases h2 : csz c i = 2
      · exact Or.inl (Or.inr ⟨hi, h2⟩)
      · exact Or.inr ⟨hi, show csz c i = 3 by omega⟩
  have hdAB : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    have h1 := ((hfilter 1 i).mp hi).2
    have h2 := ((hfilter 2 i).mp hj).2
    omega
  have hdC : Disjoint (A ∪ B) C := disjoint_left.mpr fun i hi hj => by
    have h3 := ((hfilter 3 i).mp hj).2
    rcases mem_union.mp hi with h | h
    · have h1 := ((hfilter 1 i).mp h).2
      omega
    · have h2 := ((hfilter 2 i).mp h).2
      omega
  have hcards : A.card + B.card + C.card = 6 := by
    rw [← card_union_of_disjoint hdAB, ← card_union_of_disjoint hdC, hre, hR]
  have hsum (n : Nat) : (∑ i ∈ ofSize D n, csz c i) = n * (ofSize D n).card := by
    rw [sum_congr rfl (fun i hi => ((hfilter n i).mp hi).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hcard : ∑ i : I, csz c i = (Triples (Circumstances.M D)).card := by
    simpa only [csz, cblk, card_attach, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← add_sum_erase univ _ (mem_univ f), show csz c f = 3 from hc] at hcard
  change 3 + (∑ i ∈ R, csz c i) = (Triples (Circumstances.M D)).card at hcard
  rw [← hre, sum_union hdC, sum_union hdAB] at hcard
  change 3 + (((∑ i ∈ ofSize D 1, csz c i) + ∑ i ∈ ofSize D 2, csz c i) +
    (∑ i ∈ ofSize D 3, csz c i)) = (Triples (Circumstances.M D)).card at hcard
  rw [hsum 1, hsum 2, hsum 3] at hcard
  exact ⟨hcards, by omega⟩

end C00OtherThreeProof_H1Palettes
end

section
/- Sort the blocks of each color and the colors of each size. -/

open Finset C00OtherThreeProof_H1PackedRows C00OtherThreeProof_H1Palettes
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_H1QuadGeometryCheck (Row Family vertices meets compatible missed pairsOK groupKey orderedAfter)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)

namespace C00OtherThreeProof_H1ActualGroups

private noncomputable def key (l : V ↪ Fin 12) {D : Circumstances} (A : Large D) : Nat :=
  vertices (encode l A)

private noncomputable def blocks (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) : List (Large D) :=
  C00OtherThreeProof_H1SortKeys.sorted (key l) U.toList

theorem blocks_mem (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) (A : Large D) :
    A ∈ blocks D l U ↔ A ∈ U :=
  (C00OtherThreeProof_H1SortKeys.perm _ _).mem_iff.trans mem_toList

theorem blocks_length (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).length = U.card :=
  (C00OtherThreeProof_H1SortKeys.perm _ _).length_eq.trans (length_toList U)

theorem blocks_sorted (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).Pairwise (fun a b => key l a < key l b) :=
  C00OtherThreeProof_H1SortKeys.keys_strict (key l) U.toList (nodup_toList _) (fun _ _ _ _ h => vertices_injective l D h)

theorem blocks_nodup (D : Circumstances) (l : V ↪ Fin 12) (U : Finset (Large D)) :
    (blocks D l U).Nodup :=
  (C00OtherThreeProof_H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _)

private noncomputable def group (D : Circumstances) (l : V ↪ Fin 12) (i : I) :=
  blocks D l (cblk (Circumstances.c D) i)

private noncomputable def groupStart (D : Circumstances) (l : V ↪ Fin 12) (i : I) : Nat :=
  groupKey ((group D l i).map (encode l))

theorem group_mem (D : Circumstances) (l : V ↪ Fin 12) (i : I) (A : Large D) :
    A ∈ group D l i ↔ Circumstances.c D A = i := by
  simp [group, blocks_mem, cblk]

theorem group_length (D : Circumstances) (l : V ↪ Fin 12) (i : I) :
    (group D l i).length = csz (Circumstances.c D) i :=
  blocks_length D l _

theorem group_key_inj (D : Circumstances) (l : V ↪ Fin 12)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    Function.Injective (groupStart D l) := by
  intro i j h
  have hi : (group D l i).length ≠ 0 := by rw [group_length]; exact ne_of_gt (positive i)
  have hj : (group D l j).length ≠ 0 := by rw [group_length]; exact ne_of_gt (positive j)
  obtain ⟨A, as, hi'⟩ := List.exists_cons_of_ne_nil (l := group D l i) (fun he => hi (by simp [he]))
  obtain ⟨B, bs, hj'⟩ := List.exists_cons_of_ne_nil (l := group D l j) (fun he => hj (by simp [he]))
  have hAi := (group_mem D l i A).mp (by rw [hi']; simp)
  have hBj := (group_mem D l j B).mp (by rw [hj']; simp)
  unfold groupStart at h
  rw [hi', hj'] at h
  have he := vertices_injective l D (show vertices (encode l A) = vertices (encode l B) from h)
  exact hAi.symm.trans ((congrArg (Circumstances.c D) he).trans hBj)

private noncomputable def colors (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) : List I :=
  C00OtherThreeProof_H1SortKeys.sorted (groupStart D l) (ofSize D n).toList

theorem colors_mem (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) (i : I) :
    i ∈ colors D l n ↔ i ∈ ofSize D n :=
  (C00OtherThreeProof_H1SortKeys.perm _ _).mem_iff.trans mem_toList

theorem colors_sorted (D : Circumstances) (l : V ↪ Fin 12) (n : Nat)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    (colors D l n).Pairwise (fun i j => groupStart D l i < groupStart D l j) :=
  C00OtherThreeProof_H1SortKeys.keys_strict _ _ (nodup_toList _) (fun _ _ _ _ h => group_key_inj D l positive h)

theorem colors_nodup (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) :
    (colors D l n).Nodup :=
  (C00OtherThreeProof_H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _)

theorem group_sizes (D : Circumstances) (l : V ↪ Fin 12) (n : Nat) :
    ((colors D l n).map fun i => ((group D l i).map (encode l)).length) =
      List.replicate (ofSize D n).card n := by
  rw [← length_toList, ← (C00OtherThreeProof_H1SortKeys.perm (groupStart D l) (ofSize D n).toList).length_eq,
    ← List.map_const']
  apply List.map_congr_left
  intro i hi
  rw [List.length_map, group_length]
  exact (mem_filter.mp ((colors_mem D l n i).mp hi)).2

theorem ordered (D : Circumstances) (l : V ↪ Fin 12)
    (positive : ∀ i, 0 < csz (Circumstances.c D) i) :
    ((colors D l 2 ++ colors D l 3).map fun i => (group D l i).map (encode l)).Pairwise
      C00OtherThreeProof_H1GroupedRows.follows := by
  rw [List.pairwise_map, List.pairwise_append]
  have lens {n i} (h : i ∈ colors D l n) : ((group D l i).map (encode l)).length = n := by
    rw [List.length_map, group_length]
    exact (mem_filter.mp ((colors_mem D l n i).mp h)).2
  refine ⟨?_, ?_, ?_⟩
  · apply List.Pairwise.imp_of_mem _ (colors_sorted D l 2 positive)
    intro i j hi hj h
    simp [C00OtherThreeProof_H1GroupedRows.follows, orderedAfter, lens hi, lens hj, groupStart] at *
    exact h
  · apply List.Pairwise.imp_of_mem _ (colors_sorted D l 3 positive)
    intro i j hi hj h
    simp [C00OtherThreeProof_H1GroupedRows.follows, orderedAfter, lens hi, lens hj, groupStart] at *
    exact h
  · intro i hi j hj
    simp [C00OtherThreeProof_H1GroupedRows.follows, orderedAfter, lens hi, lens hj]

theorem colors_pairwise_ne (D : Circumstances) (l : V ↪ Fin 12) :
    (colors D l 2 ++ colors D l 3).Pairwise (· ≠ ·) := by
  rw [List.pairwise_append]
  exact ⟨colors_nodup D l 2, colors_nodup D l 3, fun i hi j hj he => by
    have h2 := (mem_filter.mp ((colors_mem D l 2 i).mp hi)).2
    have h3 := (mem_filter.mp ((colors_mem D l 3 j).mp hj)).2
    rw [he] at h2
    omega⟩

end C00OtherThreeProof_H1ActualGroups
end

section
/- Relate each of the packed color-group tests to the original coloring. -/

open Finset C00OtherThreeProof_H1PackedRows C00OtherThreeProof_H1ActualGroups
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels Circumstances.x colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_H1QuadGeometryCheck (Family vertices meets compatible missed pairsOK)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)

namespace C00OtherThreeProof_H1ValidGroups

private theorem disjoint_iff_not_meets (D : Circumstances) (l : V ↪ Fin 12) (a b : Large D) :
    Disjoint a.1 b.1 ↔ (!meets (encode l a) (encode l b)) = true := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, meets_encodes, disjoint_iff_inter_eq_empty,
    not_nonempty_iff_eq_empty]

private theorem encoded_meets_all (D : Circumstances) (l : V ↪ Fin 12) (a : Large D)
    (xs : List (Large D)) :
    (xs.map (encode l)).all (meets (encode l a)) = true ↔ ∀ b ∈ xs, (a.1 ∩ b.1).Nonempty := by
  simp only [List.all_map, List.all_eq_true, Function.comp_apply, meets_encodes]

private theorem missed_pick (D : Circumstances) (l : V ↪ Fin 12) (a : Large D)
    (xs : List (Large D)) (h : missed (xs.map (encode l)) (encode l a) = true) :
    ∃ s ∈ xs, Disjoint a.1 s.1 := by
  unfold missed at h
  rw [Bool.not_eq_true', ← Bool.not_eq_true, encoded_meets_all] at h
  obtain ⟨s, hnot⟩ := not_forall.mp h
  obtain ⟨hs, hd⟩ := _root_.not_imp.mp hnot
  exact ⟨s, hs, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hd)⟩

private theorem pair_check (D : Circumstances) (hc : colorSize D = 3) (l : V ↪ Fin 12)
    (C S : List (Large D)) (g : I)
    (hC : ∀ a ∈ C, a ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    pairsOK (C.map (encode l)) (S.map (encode l)) ((group D l g).map (encode l)) = true := by
  have aux (a b : Large D) (hab : a ≠ b) (hg : cblk (Circumstances.c D) g = {a, b}) :
      (!missed (S.map (encode l)) (encode l a) ||
      (C.map (encode l)).all (meets (encode l b))) = true := by
    cases h : missed (S.map (encode l)) (encode l a)
    · simp [h]
    · obtain ⟨s, hsm, hd⟩ := missed_pick D l a S h
      simp only [h, Bool.not_true, Bool.false_or, encoded_meets_all]
      exact fun w hw => C00OtherThreeProof_H1ColorCuts.double D hc g a b s hg hab (hS s hsm) hd w (hC w hw)
  rcases hg : group D l g with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  all_goals try rfl
  have hab : a ≠ b := by
    have hn := blocks_nodup D l (cblk (Circumstances.c D) g)
    change (group D l g).Nodup at hn
    rw [hg] at hn
    exact fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have hG : cblk (Circumstances.c D) g = {a, b} := by
    ext w
    rw [← blocks_mem D l]
    change w ∈ group D l g ↔ w ∈ ({a, b} : Finset (Large D))
    rw [hg]
    simp
  have hG' : cblk (Circumstances.c D) g = {b, a} := hG.trans (pair_comm _ _)
  change (_ && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨aux a b hab hG, aux b a hab.symm hG'⟩

set_option maxHeartbeats 1200000 in
theorem local_tests (D : Circumstances) (hc : colorSize D = 3) (l : V ↪ Fin 12)
    (hx : (l (Circumstances.x D)).val = 0) (C S : List (Large D)) (g : I)
    (hg : g ≠ SubA2Frame.i3 (Circumstances.labels D)) (hg2 : 1 < csz (Circumstances.c D) g)
    (hC : ∀ a ∈ C, a ∈ cblk (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)))
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    C00OtherThreeProof_H1GroupedRows.validGroup (C.map (encode l)) (S.map (encode l))
      ((group D l g).map (encode l)) := by
  let c := Circumstances.c D
  let f := SubA2Frame.i3 (Circumstances.labels D)
  have to_color (a) (ha : a ∈ group D l g) : c a = g := (group_mem D l g a).mp ha
  have hCcolor (a) (ha : a ∈ C) : c a = f := (mem_filter.mp (hC a ha)).2
  refine ⟨?_, ?_, ?_, pair_check D hc l C S g hC hS⟩
  · intro row hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have hne : a ≠ SubA2Frame.Tx (Circumstances.labels D) := by
      intro he
      exact hg ((to_color a ha).symm.trans (he.symm ▸ SubA2Frame.hTxc (Circumstances.labels D)))
    refine ⟨candidate D l hx a hne, ?_⟩
    rw [← List.map_append]
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    apply linear_encodes D l
    intro he
    rcases List.mem_append.mp hb with hb | hb
    · exact hg ((to_color a ha).symm.trans (he.symm ▸ hCcolor b hb))
    · have hs := hS b hb
      change csz c (c b) = 1 at hs
      rw [← he, to_color a ha] at hs
      exact (Nat.ne_of_gt hg2 hs).elim
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (blocks_sorted D l (cblk c g))
    intro a b ha hb hab
    exact ⟨hab, (disjoint_iff_not_meets D l a b).mp (proper_disjoint D
      ((blocks_mem D l _ _).mp ha) ((blocks_mem D l _ _).mp hb)
      (fun he => (Nat.ne_of_lt hab) (congrArg (key l) he)))⟩
  · obtain ⟨a, ha, hh⟩ := C00OtherThreeProof_H1ColorCuts.all_singletons D g hg2 S hS
    apply List.any_eq_true.mpr
    refine ⟨encode l a, List.mem_map.mpr ⟨a, (blocks_mem D l _ _).mpr ha, rfl⟩, ?_⟩
    simp only [missed, Bool.not_not, encoded_meets_all]
    exact hh

end C00OtherThreeProof_H1ValidGroups
end

section
/- A three-block distinguished color and three singleton triples
force one of two other double colors to be removable. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_DoubleIntoSingletons (singleton_unique)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)

namespace C00OtherThreeProof_ThreeSingletonColors

private def singles (D : Circumstances) : Finset (Large D) :=
  univ.filter fun s => csz (Circumstances.c D) (Circumstances.c D s) = 1

end C00OtherThreeProof_ThreeSingletonColors
end

section
/- Transport the labeled blocks and the local color tests to the finite search. -/

open Finset C00OtherThreeProof_EncodedFamily C00OtherThreeProof_H1PackedRows C00OtherThreeProof_H1ActualGroups
open C00OtherThreeProof_OtherThreeLabels C00OtherThreeProof_OtherThreeKernel
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.c Circumstances.labels Circumstances.proper Circumstances.balanced
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTx_eq SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.hw3x SubA2Frame.hw4x SubA2Frame.hw34 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_MaskBridge (vertex_mask_bit)
open C00OtherThreeProof_EightCliques (large_max)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)
open C00OtherThreeProof_NormalizedCertificate (block triplesFrom quadsFrom fold_vertices_test)
open C00OtherThreeProof_NormalizedCertificate (quads_eq quads)
open C00OtherThreeProof_H1QuadGeometryCheck (vertices compatible meets pairsOK missed)
open C00OtherThreeProof_OtherThreeKernel (rows base first size quad avoidsX singletonRows singletonRows_mem)
open C00OtherThreeProof_EncodedFamily (embedIndex)
open C00OtherThreeProof_H1ValidGroups (disjoint_iff_not_meets encoded_meets_all missed_pick)
open C00OtherThreeProof_ThreeSingletonColors (singles)

namespace C00OtherThreeProof_OtherThreePacked

variable {D : Circumstances}

private theorem tx_card (D : Circumstances) : (SubA2Frame.Tx (Circumstances.labels D)).1.card = 3 := by
  let L := Circumstances.labels D
  rw [SubA2Frame.hTx_eq]
  change ({Circumstances.x D, SubA2Frame.w3 L, SubA2Frame.w4 L} : Finset V).card = 3
  rw [card_insert_of_notMem (by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(SubA2Frame.hw3x L).symm, (SubA2Frame.hw4x L).symm⟩), card_pair (SubA2Frame.hw34 L)]

private theorem member_bit (l : V ↪ Fin 12) (R : Large D) {i : Nat} :
    (vertices (encode l R)).testBit i = true ↔ ∃ v ∈ R.1, (l v).val = i := by
  change (block (enumerate l R.1)).vertices.testBit i = true ↔ _
  rw [vertex_mask_bit]
  exact enumerate_encodes _ _ _

private theorem x_bit (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 11) (R : Large D) :
    (vertices (encode l R)).testBit 11 = true ↔ Circumstances.x D ∈ R.1 := by
  rw [member_bit]
  exact ⟨fun ⟨v, hv, hval⟩ => l.injective (Fin.ext (hval.trans hx.symm)) ▸ hv, fun h => ⟨_, h, hx⟩⟩

private theorem packed_row (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 11) (R : Large D) :
    encode l R ∈ rows := by
  by_cases h4 : R.1.card = 4
  · have hBound (v : V) (hv : v ∈ R.1) : (l v).val < 11 := by
      have hn : (l v).val ≠ 11 := fun he => by
        have hV := l.injective (Fin.ext (he.trans hx.symm))
        have hEq := x_only_tx D (hV ▸ hv)
        rw [hEq, tx_card D] at h4
        omega
      have h := (l v).isLt
      omega
    have hq := quad_of_encoding (enumerate_encodes l R.1) h4 hBound
    rw [quads_eq] at hq
    obtain ⟨points, hpoints, he⟩ := List.mem_map.mp hq
    exact List.mem_append_right _ (List.mem_map.mpr ⟨points, hpoints, by simp [encode,h4,he]⟩)
  · have h3 : R.1.card = 3 := by
      have hmin := (mem_filter.mp R.2).2
      have hmax := large_max D R
      omega
    let S := R.1.map (embedIndex l)
    have hlen : S.sort.length = 3 := by rw [length_sort, card_map, h3]
    have hs := S.sortedLT_sort.pairwise
    have henc (n : Nat) : n ∈ S.sort ↔ n ∈ enumerate l R.1 := by
      rw [mem_sort, enumerate_encodes l R.1 n, mem_map]
      rfl
    have hdom (n : Nat) (hn : n ∈ S.sort) : n ∈ List.range 12 := by
      obtain ⟨v, _, rfl⟩ := (enumerate_encodes l R.1 n).mp ((henc n).mp hn)
      exact List.mem_range.mpr (l v).isLt
    rcases h : S.sort with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩
    all_goals try simp [h] at hlen
    rw [h] at hs
    have hab := (List.pairwise_cons.mp hs).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
    have hrow : [a,b,c] ∈ triplesFrom (List.range 12) := List.mem_flatMap.mpr
      ⟨a, hdom a (by simp [h]), List.mem_flatMap.mpr ⟨b, hdom b (by simp [h]),
        List.mem_filterMap.mpr ⟨c, hdom c (by simp [h]), by simp [hab,hbc]⟩⟩⟩
    refine List.mem_append_left _ (List.mem_map.mpr ⟨[a,b,c], hrow, ?_⟩)
    simp only [encode, h4, if_false, Prod.mk.injEq, and_true]
    apply C00OtherThreeProof_MaskBridge.block_eq_of_mem
    intro n
    rw [← h]
    exact henc n

private theorem avoid_iff (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 11) (R : Large D) :
    avoidsX (encode l R) = true ↔ Circumstances.x D ∉ R.1 := by
  unfold avoidsX
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  exact not_congr (x_bit l hx R)

private theorem base_eq {f : I} {T : Large D} (L : Labels D f T) :
    [L.A, L.B, L.C].map (encode L.e.toEmbedding) = base L.a L.b L.c := by
  have hA := block_eq_of_encoding L.aLabels
  have hB := block_eq_of_encoding L.bLabels
  have hC := block_eq_of_encoding L.cLabels
  simp only [List.map_cons, List.map_nil, base, encode, ← hA, ← hB, ← hC]
  simp only [L.aSize, L.bSize, L.cSize]
  cases L.a <;> cases L.b <;> cases L.c <;> simp [size, quad]

private theorem root_eq {f : I} {T : Large D} (L : Labels D f T) (ht3 : T.1.card = 3) :
    encode L.e.toEmbedding T = first L.a L.b := by
  have he := block_eq_of_encoding L.rootLabels
  simp [encode, first, ht3, ← he]

private theorem pair_test (l : V ↪ Fin 12) {f i : I} (hf : csz (Circumstances.c D) f = 3) (hfi : f ≠ i)
    (C S : List (Large D)) (hC : ∀ a ∈ C, Circumstances.c D a = f)
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    pairsOK (C.map (encode l)) (S.map (encode l)) ((group D l i).map (encode l)) = true := by
  have aux (a b : Large D) (hab : a ≠ b) (hG : cblk (Circumstances.c D) i = {a,b}) :
      (!missed (S.map (encode l)) (encode l a) ||
      (C.map (encode l)).all (meets (encode l b))) = true := by
    cases h : missed (S.map (encode l)) (encode l a)
    · simp [h]
    · obtain ⟨s, hs, hd⟩ := missed_pick D l a S h
      simp only [h, Bool.not_true, Bool.false_or, encoded_meets_all]
      intro w hw
      by_contra hnon
      have hbw := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnon)
      exact C00OtherThreeProof_BalanceExchange.contradiction D f i a b w s hf hG hab (hC w hw) (hS s hs) hfi hd hbw.symm
  rcases h : group D l i with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  all_goals try rfl
  have hN := blocks_nodup D l (cblk (Circumstances.c D) i)
  change (group D l i).Nodup at hN
  rw [h] at hN
  have hn : a ≠ b := fun he => (List.nodup_cons.mp hN).1 (by simp [he])
  have he : cblk (Circumstances.c D) i = {a,b} := by
    ext r
    rw [← blocks_mem D l]
    change r ∈ group D l i ↔ _
    rw [h]
    simp
  exact Bool.and_eq_true_iff.mpr ⟨aux a b hn he, aux b a hn.symm (he.trans (pair_comm _ _))⟩

end C00OtherThreeProof_OtherThreePacked
end

section
/- Count colors and choose a singleton triple for the smaller-core normalization. -/

open Finset
open scoped Classical
open private I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_EightCliques (large_max)
open C00OtherThreeProof_NormalizeGeometry (classUpper)
open C00OtherThreeProof_DoubleIntoSingletons (singleton_unique)
open C00OtherThreeProof_ThreeSingletonColors (singles)

namespace C00OtherThreeProof_OtherThreeChoice

private def m (D : Circumstances) : Nat := (Triples (Circumstances.M D)).card
private def q (D : Circumstances) : Nat := ((Triples (Circumstances.M D)).filter fun b => b.card = 4).card
private def colors (D : Circumstances) (n : Nat) : Finset I :=
  univ.filter fun i => csz (Circumstances.c D) i = n

private theorem class_bound (D : Circumstances) (hc : colorSize D = 2) (i : I) :
    csz (Circumstances.c D) i ≤ 3 := by
  by_cases hi : i = SubA2Frame.i3 (Circumstances.labels D)
  · subst i
    exact (show csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 2 from hc).le.trans (by decide)
  · exact classUpper D hi

private theorem counts (D : Circumstances) (hc : colorSize D = 2) :
    (colors D 1).card + (colors D 2).card + (colors D 3).card = 7 ∧
    (colors D 1).card + 2 * (colors D 2).card + 3 * (colors D 3).card = m D := by
  let c := Circumstances.c D
  let A := colors D 1
  let B := colors D 2
  let C := colors D 3
  have h (n : Nat) (i : I) : i ∈ colors D n ↔ csz c i = n := by simp [colors, c]
  have hu : A ∪ B ∪ C = univ := by
    ext i
    simp only [A, B, C, mem_union, h, mem_univ, iff_true]
    have h₁ := Circumstances.nonemptyColors D i
    have h₃ := class_bound D hc i
    change 1 ≤ csz c i at h₁
    change csz c i ≤ 3 at h₃
    omega
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hj => by
    have h1 := (h 1 i).mp hi
    have h2 := (h 2 i).mp hj
    omega
  have hd' : Disjoint (A ∪ B) C := disjoint_left.mpr fun i hi hj => by
    have h3 := (h 3 i).mp hj
    rcases mem_union.mp hi with h1 | h2
    · have hh := (h 1 i).mp h1
      omega
    · have hh := (h 2 i).mp h2
      omega
  have hcard : A.card + B.card + C.card = 7 := by
    rw [← card_union_of_disjoint hd, ← card_union_of_disjoint hd', hu, card_univ]
    rfl
  have hcount (n : Nat) : (∑ i ∈ colors D n, csz c i) = n * (colors D n).card := by
    rw [sum_congr rfl (fun i hi => (h n i).mp hi), sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum : (∑ i : I, csz c i) = m D := by
    simpa only [csz, cblk, card_attach, m, c] using
      (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
        (t := (univ : Finset I)) (f := Circumstances.c D) (fun _ _ => mem_univ _)).symm
  rw [← hu, sum_union hd', sum_union hd] at hsum
  change ((∑ i ∈ colors D 1, csz c i) + ∑ i ∈ colors D 2, csz c i) +
      ∑ i ∈ colors D 3, csz c i = _ at hsum
  rw [hcount 1, hcount 2, hcount 3] at hsum
  exact ⟨hcard, by omega⟩

private theorem singleton_count (D : Circumstances) : (singles D).card = (colors D 1).card := by
  let c := Circumstances.c D
  have hImage : (singles D).image c = colors D 1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2⟩
    · intro hi
      have h1 : (cblk c i).card = 1 := (mem_filter.mp hi).2
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (cblk c i).card)
      have he : c a = i := (mem_filter.mp ha).2
      have hsize : csz c (c a) = 1 := by rwa [he]
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hsize⟩, he⟩
  rw [← hImage, card_image_of_injOn]
  intro a ha b _ h
  exact (singleton_unique D a (mem_filter.mp ha).2 b h.symm).symm

theorem palette (D : Circumstances) (hc : colorSize D = 2) {f : I}
    (hf : csz (Circumstances.c D) f = 3) (hmin : 10 ≤ m D) (hmax : m D ≤ 12) :
    (m D = 10 ∧ (colors D 1).card = 5 ∧ (colors D 2).card = 1 ∧ (colors D 3).card = 1) ∨
    (m D = 11 ∧ (colors D 1).card = 4 ∧ (colors D 2).card = 2 ∧ (colors D 3).card = 1) ∨
    (m D = 12 ∧ (colors D 1).card = 3 ∧ (colors D 2).card = 3 ∧ (colors D 3).card = 1) ∨
    (m D = 12 ∧ (colors D 1).card = 4 ∧ (colors D 2).card = 1 ∧ (colors D 3).card = 2) := by
  obtain ⟨h₁, h₂⟩ := counts D hc
  have hTwo : 0 < (colors D 2).card := card_pos.mpr
    ⟨SubA2Frame.i3 (Circumstances.labels D), mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have hThree : 0 < (colors D 3).card := card_pos.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
  omega

theorem singleton_triple (D : Circumstances) (hc : colorSize D = 2) {f : I}
    (hf : csz (Circumstances.c D) f = 3) (hmin : 10 ≤ m D) (hmax : m D ≤ 12)
    (hbudget : 2 * m D + 3 * q D ≤ 30) :
    ∃ T ∈ singles D, T.1.card = 3 := by
  have enough := palette D hc hf hmin hmax
  have hCount : q D < (singles D).card := by
    rw [singleton_count D]
    rcases enough with ⟨h₁, h₂, _, _⟩ | ⟨h₁, h₂, _, _⟩ | ⟨h₁, h₂, _, _⟩ | ⟨h₁, h₂, _, _⟩ <;> omega
  by_contra! h
  have hsub : (singles D).image Subtype.val ⊆ (Triples (Circumstances.M D)).filter (fun b => b.card = 4) := by
    intro b hb
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hb
    have hlo := (mem_filter.mp T.2).2
    have hhi := large_max D T
    exact mem_filter.mpr ⟨T.2, by have := h T hT; omega⟩
  have hLE := card_le_card hsub
  rw [card_image_of_injOn (Subtype.val_injective.injOn)] at hLE
  change (singles D).card ≤ q D at hLE
  omega

end C00OtherThreeProof_OtherThreeChoice
end

section
/- The remaining color classes meet the enumerator's local tests,
with exactly one pair of blocks containing the distinguished triple. -/

open Finset C00OtherThreeProof_H1PackedRows C00OtherThreeProof_H1ActualGroups C00OtherThreeProof_OtherThreeKernel C00OtherThreeProof_OtherThreeLabels
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.x Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.hTx_eq SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_NormalizeGeometry (proper_disjoint)
open C00OtherThreeProof_H1QuadGeometryCheck (Family vertices compatible meets pairsOK missed rowEdges quadCount groupKey orderedAfter combinedEdges)
open C00OtherThreeProof_NormalizedCertificate (disjoint)
open C00OtherThreeProof_H1GroupedRows (disjoint_prefix quad_nonneg quad_append)
open C00OtherThreeProof_H1ValidGroups (disjoint_iff_not_meets encoded_meets_all)
open C00OtherThreeProof_OtherThreeKernel (rows Fits FitsGroup hasX avoidsX xOK)
open C00OtherThreeProof_OtherThreePacked (packed_row pair_test x_bit)

namespace C00OtherThreeProof_OtherThreeGroups

variable {D : Circumstances}

private def Tested (C S g : Family) : Prop :=
  (∀ a ∈ g, a ∈ rows ∧ (C ++ S).all (compatible a) = true) ∧
  g.Pairwise (fun a b => vertices a < vertices b ∧ (!meets a b) = true) ∧
  g.any (fun a => !missed S a) = true ∧ pairsOK C S g = true

theorem local_tests (l : V ↪ Fin 12) (hx : (l (Circumstances.x D)).val = 11) {f i : I}
    (hf : csz (Circumstances.c D) f = 3) (hfi : f ≠ i) (hi : 1 < csz (Circumstances.c D) i)
    (C S : List (Large D)) (hC : ∀ a ∈ C, Circumstances.c D a = f)
    (hS : ∀ a ∈ S, csz (Circumstances.c D) (Circumstances.c D a) = 1) :
    Tested (C.map (encode l)) (S.map (encode l)) ((group D l i).map (encode l)) := by
  let c := Circumstances.c D
  have to_color (a) (ha : a ∈ group D l i) : c a = i := (group_mem D l i a).mp ha
  refine ⟨?_, ?_, ?_, pair_test l hf hfi C S hC hS⟩
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    refine ⟨packed_row l hx a, ?_⟩
    rw [← List.map_append]
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    apply linear_encodes D l
    intro he
    rcases List.mem_append.mp hb with hb | hb
    · exact hfi ((hC b hb).symm.trans (he ▸ to_color a ha))
    · have hcolor : c b = i := he ▸ to_color a ha
      have hs : csz c (c b) = 1 := hS b hb
      rw [hcolor] at hs
      exact (Nat.ne_of_gt hi) hs
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (blocks_sorted D l (cblk c i))
    intro a b ha hb hab
    exact ⟨hab, (disjoint_iff_not_meets D l a b).mp (proper_disjoint D
      ((blocks_mem D l _ _).mp ha) ((blocks_mem D l _ _).mp hb)
      (fun he => hab.ne (congrArg (key l) he)))⟩
  · obtain ⟨a, ha, hh⟩ := C00OtherThreeProof_H1ColorCuts.all_singletons D i hi S hS
    apply List.any_eq_true.mpr
    refine ⟨encode l a, List.mem_map.mpr ⟨a, (blocks_mem D l _ _).mpr ha, rfl⟩, ?_⟩
    simp only [missed, Bool.not_not, encoded_meets_all]
    exact hh

theorem group_x {l : V ↪ Fin 12} (hx : (l (Circumstances.x D)).val = 11) (i : I) :
    hasX ((group D l i).map (encode l)) = true ↔ i = SubA2Frame.i3 (Circumstances.labels D) := by
  unfold hasX
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hr
    have hbit : (vertices (encode l R)).testBit 11 = true := by
      change Bool.not (Bool.not ((vertices (encode l R)).testBit 11)) = true at hb
      simpa only [Bool.not_not] using hb
    have hR' := x_only_tx D ((x_bit l hx R).mp hbit)
    exact ((group_mem D l i R).mp hR).symm.trans (hR'.symm ▸ SubA2Frame.hTxc (Circumstances.labels D))
  · rintro rfl
    let T := SubA2Frame.Tx (Circumstances.labels D)
    have hT : T ∈ group D l (SubA2Frame.i3 (Circumstances.labels D)) :=
      (group_mem D l _ _).mpr (SubA2Frame.hTxc (Circumstances.labels D))
    have hTx : Circumstances.x D ∈ T.1 := by rw [SubA2Frame.hTx_eq]; simp
    refine ⟨encode l T, List.mem_map.mpr ⟨T,hT,rfl⟩, ?_⟩
    change Bool.not (Bool.not ((vertices (encode l T)).testBit 11)) = true
    simpa only [Bool.not_not] using (x_bit l hx T).mpr hTx

private def xCount (groups : List Family) : Nat := (groups.filter hasX).length

set_option maxHeartbeats 1300000 in
theorem fits (C S : Family) (groups : List Family) (used : Nat)
    (prev : Option (Nat × Nat)) (seen : Bool)
    (hhead : ∀ g, groups.head? = some g → orderedAfter prev g.length g = true)
    (horder : groups.Pairwise C00OtherThreeProof_H1GroupedRows.follows)
    (hgroups : ∀ g ∈ groups, Tested C S g)
    (hcross : groups.Pairwise (fun g h => ∀ b ∈ g, ∀ a ∈ h, compatible a b = true))
    (hused : ∀ a ∈ groups.flatten, disjoint (rowEdges a) used = true)
    (hxCount : xCount groups + (if seen then 1 else 0) = 1)
    (hxLength : ∀ g ∈ groups, hasX g = true → g.length = 2) :
    Fits C S (groups.map List.length) (quadCount groups.flatten) used prev seen groups := by
  induction groups generalizing used prev seen with
  | nil =>
    have h : seen = true := by cases seen <;> simp [xCount] at hxCount ⊢
    exact ⟨rfl, h⟩
  | cons g gs ih =>
    obtain ⟨ha, hrows, hhit, hp⟩ := hgroups g (by simp)
    change FitsGroup C S (quadCount (g ++ gs.flatten)) g.length used g ∧ _
    rw [quad_append]
    refine ⟨⟨rfl, ?_, hrows, by omega, hhit, hp⟩, hhead g rfl, ?_, ?_⟩
    · intro r hr
      obtain ⟨hrow,hcomp⟩ := ha r hr
      exact ⟨hrow, (quad_nonneg hr).trans (Nat.le_add_right _ _), hcomp, hused r (by simp [hr])⟩
    · cases h : hasX g
      · simp [xOK, h]
      · have hlen := hxLength g (by simp) h
        have hs : seen = false := by
          cases seen <;> simp [xCount, h] at hxCount ⊢ <;> omega
        simp [xOK, h, hlen, hs]
    · rw [List.flatten_cons, quad_append, Nat.add_sub_cancel_left]
      refine ih (combinedEdges g used) _ (seen || hasX g) ?_ (List.pairwise_cons.mp horder).2
        (fun a ha => hgroups _ (by simp [ha])) (List.pairwise_cons.mp hcross).2 ?_ ?_ ?_
      · intro a h
        exact (List.pairwise_cons.mp horder).1 a (List.mem_of_head? h)
      · intro a ha'
        obtain ⟨j, hj, hA⟩ := List.mem_flatten.mp ha'
        exact disjoint_prefix (fun b hb => (List.pairwise_cons.mp hcross).1 j hj b hb a hA)
          (hused a (by simp [ha']))
      · cases seen <;> cases h : hasX g <;> simp [xCount, h] at hxCount ⊢ <;> omega
      · exact fun a ha => hxLength a (by simp [ha])

end C00OtherThreeProof_OtherThreeGroups
end

section
/- Partition a smaller core by the chosen three-block color,
its singleton colors, and the remaining ordered color classes. -/

open Finset C00OtherThreeProof_H1ActualGroups C00OtherThreeProof_H1PackedRows C00OtherThreeProof_OtherThreeChoice C00OtherThreeProof_OtherThreeLabels
open scoped Classical
open private V I cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels Circumstances.nonemptyColors colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_ThreeSingletonColors (singles)
open C00OtherThreeProof_OtherThreeChoice (colors class_bound)
open C00OtherThreeProof_H1QuadGeometryCheck (Family groupKey orderedAfter)
open C00OtherThreeProof_OtherThreeKernel (hasX)
open C00OtherThreeProof_OtherThreeGroups (xCount)

namespace C00OtherThreeProof_OtherThreePartition

variable {D : Circumstances} {f : I} {T : Large D}

private noncomputable def C (L : Labels D f T) : List (Large D) := [L.A,L.B,L.C]
private noncomputable def S (L : Labels D f T) : List (Large D) := T :: blocks D L.e.toEmbedding ((singles D).erase T)
private def restColors (D : Circumstances) (f : I) (n : Nat) : Finset I := (colors D n).erase f
private noncomputable def order (l : V ↪ Fin 12) (n : Nat) : List I :=
  C00OtherThreeProof_H1SortKeys.sorted (groupStart D l) (restColors D f n).toList
private noncomputable def other (L : Labels D f T) : List I := order (D := D) (f := f) L.e.toEmbedding 2 ++ order (D := D) (f := f) L.e.toEmbedding 3
private noncomputable def groups (L : Labels D f T) : List (List (Large D)) := (other L).map (group D L.e.toEmbedding)

private theorem mem_C (L : Labels D f T) (a : Large D) : a ∈ C L ↔ Circumstances.c D a = f := by
  have hh : a ∈ cblk (Circumstances.c D) f ↔ Circumstances.c D a = f := by simp [cblk]
  rw [← hh, L.hclass]
  simp [C]

private theorem mem_S (L : Labels D f T) (hT : T ∈ singles D) (a : Large D) :
    a ∈ S L ↔ csz (Circumstances.c D) (Circumstances.c D a) = 1 := by
  rw [S, List.mem_cons, blocks_mem, ← mem_insert, insert_erase hT]
  simp [singles]

private theorem mem_order {l : V ↪ Fin 12} {n : Nat} {i : I} :
    i ∈ order (D := D) (f := f) l n ↔ i ≠ f ∧ csz (Circumstances.c D) i = n := by
  rw [order, (C00OtherThreeProof_H1SortKeys.perm _ _).mem_iff, mem_toList]
  simp [restColors, C00OtherThreeProof_OtherThreeChoice.colors]

private theorem mem_other (L : Labels D f T) (hc : colorSize D = 2) (i : I) :
    i ∈ other L ↔ i ≠ f ∧ 1 < csz (Circumstances.c D) i := by
  rw [other, List.mem_append, mem_order, mem_order]
  have hu : csz (Circumstances.c D) i ≤ 3 := class_bound D hc i
  constructor
  · rintro (⟨hne, hn⟩ | ⟨hne, hn⟩) <;> exact ⟨hne, by omega⟩
  · rintro ⟨hne, hl⟩
    have hm : csz (Circumstances.c D) i = 2 ∨ csz (Circumstances.c D) i = 3 := by omega
    exact hm.elim (fun h => Or.inl ⟨hne, h⟩) (fun h => Or.inr ⟨hne, h⟩)

private theorem other_nodup (L : Labels D f T) : (other L).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨(C00OtherThreeProof_H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _),
    (C00OtherThreeProof_H1SortKeys.perm _ _).nodup_iff.mpr (nodup_toList _), ?_⟩
  intro i h₂ h₃
  have h1 := (mem_order.mp h₂).2
  have h2 := (mem_order.mp h₃).2
  omega

private theorem mem_groups (L : Labels D f T) (hc : colorSize D = 2) (a : Large D) :
    a ∈ (groups L).flatten ↔ Circumstances.c D a ≠ f ∧ 1 < csz (Circumstances.c D) (Circumstances.c D a) := by
  rw [groups, List.mem_flatten]
  constructor
  · rintro ⟨g, hg, ha⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [(group_mem D L.e.toEmbedding i a).mp ha]
    exact (mem_other L hc i).mp hi
  · intro h
    let i := Circumstances.c D a
    exact ⟨group D L.e.toEmbedding i, List.mem_map.mpr ⟨i, (mem_other L hc i).mpr h, rfl⟩,
      (group_mem D L.e.toEmbedding i a).mpr rfl⟩

set_option maxHeartbeats 1400000 in
theorem all_blocks (L : Labels D f T) (hc : colorSize D = 2)
    (hf : csz (Circumstances.c D) f = 3) (hT : T ∈ singles D) :
    (C L ++ S L ++ (groups L).flatten).Perm (univ : Finset (Large D)).toList := by
  let l := L.e.toEmbedding
  have hC : (C L).Nodup := by simp [C, L.distinctAB, L.distinctAC, L.distinctBC]
  have hS : (S L).Nodup := List.nodup_cons.mpr
    ⟨fun h => (mem_erase.mp ((blocks_mem D l _ _).mp h)).1 rfl, blocks_nodup D l _⟩
  have hR : (groups L).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    rw [groups]
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      exact blocks_nodup D l _
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (other_nodup L))
      intro i j hne a hai haj
      exact hne (((group_mem D l i a).mp hai).symm.trans ((group_mem D l j a).mp haj))
  have hCS : (C L ++ S L).Nodup := List.nodup_append'.mpr ⟨hC, hS, fun a ha hb => by
    have he := (mem_C L a).mp ha
    have h1 := (mem_S L hT a).mp hb
    rw [he, hf] at h1
    omega⟩
  have hd : List.Disjoint (C L ++ S L) (groups L).flatten := by
    intro a ha hb
    obtain ⟨haF, ha2⟩ := (mem_groups L hc a).mp hb
    rcases List.mem_append.mp ha with ha | ha
    · exact haF ((mem_C L a).mp ha)
    · have h1 := (mem_S L hT a).mp ha
      omega
  apply (List.perm_ext_iff_of_nodup (List.nodup_append'.mpr ⟨hCS, hR, hd⟩) (nodup_toList _)).mpr
  intro a
  simp only [List.mem_append, mem_C, mem_S L hT, mem_groups L hc, mem_toList, mem_univ, iff_true]
  have hp := Circumstances.nonemptyColors D (Circumstances.c D a)
  omega

private theorem ordered_groups (L : Labels D f T) :
    ((groups L).map (List.map (encode L.e.toEmbedding))).Pairwise C00OtherThreeProof_H1GroupedRows.follows := by
  let l := L.e.toEmbedding
  have hp (i : I) : 0 < csz (Circumstances.c D) i := Circumstances.nonemptyColors D i
  have sorted (n : Nat) : (order (D := D) (f := f) l n).Pairwise (fun i j => groupStart D l i < groupStart D l j) :=
    C00OtherThreeProof_H1SortKeys.keys_strict _ _ (nodup_toList _) (fun _ _ _ _ he => group_key_inj D l hp he)
  have length (n : Nat) (i : I) (hi : i ∈ order (D := D) (f := f) l n) :
      ((group D l i).map (encode l)).length = n := by
    rw [List.length_map, group_length]
    exact (mem_order.mp hi).2
  unfold groups other
  rw [List.pairwise_map, List.pairwise_map, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (sorted 2)
    intro i j hi hj hij
    change orderedAfter
      (some (((group D l i).map (encode l)).length, groupStart D l i))
      ((group D l j).map (encode l)).length ((group D l j).map (encode l)) = true
    rw [length 2 i hi, length 2 j hj]
    simp only [orderedAfter, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hij
  · refine List.Pairwise.imp_of_mem ?_ (sorted 3)
    intro i j hi hj hij
    change orderedAfter
      (some (((group D l i).map (encode l)).length, groupStart D l i))
      ((group D l j).map (encode l)).length ((group D l j).map (encode l)) = true
    rw [length 3 i hi, length 3 j hj]
    simp only [orderedAfter, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inr hij
  · intro i hi j hj
    change orderedAfter
      (some (((group D l i).map (encode l)).length, groupStart D l i))
      ((group D l j).map (encode l)).length ((group D l j).map (encode l)) = true
    rw [length 2 i hi, length 3 j hj]
    simp [orderedAfter]

private theorem one_x (L : Labels D f T) (hc : colorSize D = 2) (hf : csz (Circumstances.c D) f = 3) :
    xCount ((groups L).map (List.map (encode L.e.toEmbedding))) = 1 := by
  let j := SubA2Frame.i3 (Circumstances.labels D)
  have hfj : f ≠ j := by
    intro he
    rw [he] at hf
    change csz (Circumstances.c D) j = 2 at hc
    omega
  have hj : j ∈ other L := (mem_other L hc j).mpr ⟨hfj.symm, show 1 < csz (Circumstances.c D) j from by
    rw [show csz (Circumstances.c D) j = 2 from hc]; decide⟩
  have hlist : ((other L).filter (· == j)) = [j] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup ((other_nodup L).filter _) (by simp)).mpr
    intro i
    simp only [List.mem_filter, List.mem_singleton, beq_iff_eq]
    exact ⟨And.right, fun hi => ⟨hi.symm ▸ hj, hi⟩⟩
  unfold xCount groups
  rw [List.map_map, List.filter_map, List.length_map]
  have he : (fun i : I => hasX ((group D L.e.toEmbedding i).map (encode L.e.toEmbedding))) = (· == j) := by
    funext i
    exact Bool.eq_iff_iff.mpr ((C00OtherThreeProof_OtherThreeGroups.group_x L.xLast i).trans beq_iff_eq.symm)
  simpa [Function.comp_def, he, hlist]

private theorem group_lengths (L : Labels D f T) (n : Nat) :
    (((order (D := D) (f := f) L.e.toEmbedding n).map (group D L.e.toEmbedding)).map List.length) =
      List.replicate (restColors D f n).card n := by
  rw [← length_toList, ← (C00OtherThreeProof_H1SortKeys.perm _ _).length_eq, ← List.map_const', List.map_map]
  apply List.map_congr_left
  intro i hi
  change (group D L.e.toEmbedding i).length = n
  rw [group_length]
  exact (mem_order.mp hi).2

end C00OtherThreeProof_OtherThreePartition
end

section
/- Compute a group edge mask once and check it against the occupied edges. -/

open C00OtherThreeProof_H1QuadGeometryCheck (Family rowEdges combinedEdges compatibleWith)
open C00OtherThreeProof_NormalizedCertificate (disjoint)

namespace C00OtherThreeProof_PackedGroupEdges

theorem combine_or (rows : Family) (used : Nat) :
    combinedEdges rows used = used ||| combinedEdges rows 0 := by
  induction rows generalizing used with
  | nil => simp [combinedEdges]
  | cons r tail ih =>
    simp only [combinedEdges, List.foldl_cons] at *
    rw [ih (used ||| rowEdges r), show 0 ||| rowEdges r = rowEdges r by simp, ih (rowEdges r),
      Nat.or_assoc]

theorem aggregate_compatibility (rows : Family) (used : Nat)
    (h : compatibleWith rows used = true) :
    disjoint (combinedEdges rows 0) used = true := by
  induction rows with
  | nil => simp [combinedEdges,disjoint]
  | cons r tail ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true_iff.mp h
    have hw := ih ht
    change disjoint (combinedEdges tail (0 ||| rowEdges r)) used = true
    rw [combine_or, Nat.zero_or]
    unfold disjoint at hr hw ⊢
    rw [beq_iff_eq] at hr hw ⊢
    rw [Nat.and_or_distrib_right, hr, hw]
    decide

end C00OtherThreeProof_PackedGroupEdges
end

section
/- Reuse the candidate groups while traversing all color combinations
with the same singleton blocks and the same three-block color. -/

open C00OtherThreeProof_H1QuadGeometryCheck C00OtherThreeProof_PackedGroupEdges
open C00OtherThreeProof_H1QuadGeometryCheck (Family combinedEdges orderedAfter quadCount compatibleWith groupKey)
open C00OtherThreeProof_OtherThreeKernel (base nextGroup nextGroup_mem FitsGroup Fits singletonRows hasX xOK)
open C00OtherThreeProof_NormalizedCertificate (disjoint)

namespace C00OtherThreeProof_OtherThreeCached

private structure Entry where
  rows : Family
  edges : Nat
  quads : Nat

private def entry (rows : Family) : Entry := ⟨rows, combinedEdges rows 0, quadCount rows⟩

private def prepare (C S : Family) (maxq n : Nat) : List Entry :=
  (nextGroup C S maxq n 0).map entry

private def cacheAt (C S : Family) (maxq : Nat) : Nat → List Entry :=
  let twos := prepare C S maxq 2
  let threes := prepare C S maxq 3
  fun n => if n = 2 then twos else if n = 3 then threes else prepare C S maxq n

private theorem cache_complete (C S : Family) {q maxq n used : Nat} {g : Family}
    (hle : q ≤ maxq) (hg : FitsGroup C S q n used g) :
    entry g ∈ cacheAt C S maxq n := by
  have hg' : FitsGroup C S maxq n 0 g := by
    obtain ⟨hlen, hrows, hp, hquad, hhit, hpair⟩ := hg
    refine ⟨hlen, ?_, hp, hquad.trans hle, hhit, hpair⟩
    intro r hr
    obtain ⟨hrow,hq,hC,_⟩ := hrows r hr
    exact ⟨hrow,hq.trans hle,hC,by simp [disjoint]⟩
  have hm : entry g ∈ (nextGroup C S maxq n 0).map entry :=
    List.mem_map.mpr ⟨g,nextGroup_mem hg',rfl⟩
  by_cases h2 : n = 2
  · subst n
    simpa [cacheAt,prepare] using hm
  · by_cases h3 : n = 3
    · subst n
      simpa [cacheAt,prepare,h2] using hm
    · simpa [cacheAt,prepare,h2,h3] using hm

private def check (cache : Nat → List Entry) :
    List Nat → Nat → Nat → Option (Nat × Nat) → Bool → Family → Bool
  | [], q, _, _, seen, current => if q == 0 && seen then checkLayout current else true
  | n :: ns, q, used, prev, seen, current =>
    (cache n).all fun item =>
      if decide (item.quads ≤ q) && orderedAfter prev n item.rows && xOK n seen item.rows &&
          disjoint item.edges used then
        check cache ns (q - item.quads) (used ||| item.edges)
          (some (n, groupKey item.rows)) (seen || hasX item.rows) (current ++ item.rows)
      else true

set_option maxHeartbeats 1000000 in
private theorem check_sound {C S : Family} {maxq : Nat} {sizes : List Nat} {q used : Nat}
    {prev : Option (Nat × Nat)} {seen : Bool} {current : Family} {gs : List Family}
    (hq : q ≤ maxq) (hCheck : check (cacheAt C S maxq) sizes q used prev seen current = true)
    (hFit : Fits C S sizes q used prev seen gs) : checkLayout (current ++ gs.flatten) = true := by
  induction sizes generalizing q used prev seen current gs with
  | nil =>
    cases gs with
    | nil =>
      obtain ⟨rfl,rfl⟩ := hFit
      simpa [check] using hCheck
    | cons g gs => exact False.elim hFit
  | cons n ns ih =>
    cases gs with
    | nil => exact False.elim hFit
    | cons g gs =>
      obtain ⟨hg, horder, hx, hnext⟩ := hFit
      have hEntry := cache_complete C S hq hg
      obtain ⟨_,hrows,_,hquad,_,_⟩ := hg
      have hcompat : compatibleWith g used = true := List.all_eq_true.mpr
        (fun r hr => (hrows r hr).2.2.2)
      have hedge := aggregate_compatibility g used hcompat
      have hh := List.all_eq_true.mp hCheck (entry g) hEntry
      have passes : (decide ((entry g).quads ≤ q) && orderedAfter prev n (entry g).rows &&
          xOK n seen (entry g).rows && disjoint (entry g).edges used) = true := by
        change (decide (quadCount g ≤ q) && orderedAfter prev n g &&
          xOK n seen g && disjoint (combinedEdges g 0) used) = true
        simp [hquad, horder, hx, hedge]
      rw [if_pos passes] at hh
      simp only [entry] at hh
      rw [← combine_or] at hh
      simpa only [List.flatten_cons,List.append_assoc] using ih ((Nat.sub_le _ _).trans hq) hh hnext

private def window (a b c : Bool) (s q : Nat) (sizes : List Nat) (start count : Nat) : Bool :=
  let C := base a b c
  let supports := singletonRows a b c s q
  (List.range' start count).all fun i =>
    (supports[i]?).elim true (fun S =>
      let current := C ++ S
      let remaining := q - quadCount current
      check (cacheAt C S remaining) sizes remaining (combinedEdges current 0) none false current)

theorem appendWindows {a b c : Bool} {s q start n k : Nat} {sizes : List Nat}
    (ha : window a b c s q sizes start n = true) (hb : window a b c s q sizes (start + n) k = true) :
    window a b c s q sizes start (n + k) = true := by
  unfold window at *
  simp only [← List.range'_append_1, List.all_append, ha, hb, Bool.and_self]

theorem repeatWindows {a b c : Bool} {s q : Nat} {sizes : List Nat} (start count : Nat)
    (h : ∀ i : Fin count, window a b c s q sizes (start + i.val) 1 = true) :
    window a b c s q sizes start count = true := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have hp : window a b c s q sizes start n = true := ih (fun i => h ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩)
    exact appendWindows hp (h ⟨n, Nat.lt_succ_self n⟩)

theorem checked_layout {a b c : Bool} {s q limit : Nat} {sizes : List Nat} {S : Family} {gs : List Family}
    (hCount : (singletonRows a b c s q).length ≤ limit)
    (hCheck : window a b c s q sizes 0 limit = true) (hS : S ∈ singletonRows a b c s q)
    (hFit : Fits (base a b c) S sizes (q - quadCount (base a b c ++ S))
      (combinedEdges (base a b c ++ S) 0) none false gs) :
    checkLayout (base a b c ++ S ++ gs.flatten) = true := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hS
  have hIn : i ∈ List.range' 0 limit := List.mem_range'.mpr ⟨i,hi.trans_le hCount,by simp⟩
  have h := List.all_eq_true.mp hCheck i hIn
  change ((singletonRows a b c s q)[i]?).elim true _ = true at h
  rw [List.getElem?_eq_some_iff.mpr ⟨hi,he⟩] at h
  exact check_sound le_rfl h hFit

end C00OtherThreeProof_OtherThreeCached
end

section
/- Count the quad flags in an encoding of all large blocks. -/

open Finset
open scoped Classical
open private V Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_H1QuadGeometryCheck (quadCount)

namespace C00OtherThreeProof_PackedQuadCount

private def quads (D : Circumstances) := (Triples (Circumstances.M D)).filter fun A => A.card = 4

theorem count_quads (D : Circumstances) (l : V ↪ Fin 12) (actual : List (Large D))
    (hAll : actual.Perm (univ : Finset (Large D)).toList) :
    quadCount (actual.map (C00OtherThreeProof_H1PackedRows.encode l)) = (quads D).card := by
  have count (L : List (Large D)) :
      quadCount (L.map (C00OtherThreeProof_H1PackedRows.encode l)) = L.countP (fun a => decide (a.1.card = 4)) := by
    induction L with
    | nil => rfl
    | cons a as ih =>
      change (if a.1.card = 4 then 1 else 0) + quadCount (as.map (C00OtherThreeProof_H1PackedRows.encode l)) =
        (a :: as).countP _
      rw [List.countP_cons, ih, Nat.add_comm]
      simp
  rw [count, hAll.countP_eq, List.countP_eq_length_filter]
  let T := (univ : Finset (Large D)).filter fun A => A.1.card = 4
  have hTl : ((univ : Finset (Large D)).toList.filter fun a => decide (a.1.card = 4)).Perm T.toList := by
    apply (List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).mpr
    intro a
    simp [T]
  rw [hTl.length_eq, length_toList]
  apply Finset.card_bij (fun a _ => a.1)
  · intro a ha
    exact mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro b hb
    obtain ⟨hb', h4⟩ := mem_filter.mp hb
    exact ⟨⟨b, hb'⟩, by simp [T, h4], rfl⟩

end C00OtherThreeProof_PackedQuadCount
end

section
/- A balanced seven-coloring with a three-block color cannot coexist
with a proper seven-coloring whose colors have at most two blocks. -/

open Finset E19H4Absorb7Pd9
open scoped Classical
open private I Triples Paint Proper cblk csz balScore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.c Circumstances.labels
  Circumstances.balanced Circumstances.nonemptyColors Circumstances.noSix colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open C00OtherThreeProof_EightColoring (Large)
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace C00OtherThreeProof_BalancedPairs

private theorem size_sum (D : Circumstances) (p : Paint (Circumstances.M D) 7) :
    ∑ i : I, csz p i = (Triples (Circumstances.M D)).card := by
  simpa only [csz, cblk, card_attach] using
    (card_eq_sum_card_fiberwise (s := (Triples (Circumstances.M D)).attach)
      (t := (univ : Finset I)) (f := p) (fun _ _ => mem_univ _)).symm

private theorem square_lower {n : Nat} (hn : 1 ≤ n) : 3 * n ≤ n * n + 2 := by
  by_cases h1 : n = 1
  · simp [h1]
  by_cases h2 : n = 2
  · simp [h2]
  have h3 : 3 ≤ n := by omega
  have h := Nat.mul_le_mul_right n h3
  omega

private theorem square_small {n : Nat} (hpos : 1 ≤ n) (hn : n ≤ 2) : 3 * n = n * n + 2 := by
  interval_cases n <;> decide

set_option maxHeartbeats 700000 in
theorem contradiction_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (p : Paint (Circumstances.M D) 7) (hp : Proper p) (hsize : ∀ i, csz p i ≤ 2) : False := by
  let c := Circumstances.c D
  let n := (Triples (Circumstances.M D)).card
  have hpPos (i : I) : 1 ≤ csz p i := csz_pos_of_no6 hp (Circumstances.noSix D) i
  have hCscore : (∑ i : I, 3 * csz c i) < ∑ i : I, (csz c i * csz c i + 2) := by
    apply sum_lt_sum (fun i _ => square_lower (Circumstances.nonemptyColors D i))
    have hf : 3 ≤ csz c f := hc
    refine ⟨f, mem_univ f, ?_⟩
    change 3 * csz c f < csz c f * csz c f + 2
    exact (Nat.mul_le_mul_right (csz c f) hf).trans_lt (Nat.lt_add_of_pos_right (by decide))
  have hPscore : (∑ i : I, 3 * csz p i) = ∑ i : I, (csz p i * csz p i + 2) :=
    sum_congr rfl fun i _ => square_small (hpPos i) (hsize i)
  rw [← mul_sum, size_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin] at hCscore hPscore
  change 3 * n < balScore c + 7 * 2 at hCscore
  change 3 * n = balScore p + 7 * 2 at hPscore
  have hb := Circumstances.balanced D p hp
  change balScore c ≤ balScore p at hb
  omega

theorem contradiction (D : Circumstances) (hc : 3 ≤ colorSize D)
    (p : Paint (Circumstances.M D) 7) (hp : Proper p) (hsize : ∀ i, csz p i ≤ 2) : False :=
  contradiction_at D (SubA2Frame.i3 (Circumstances.labels D)) hc p hp hsize

set_option maxHeartbeats 900000 in
/- Each group becomes one color. Singleton groups carry no disjointness premise. -/
theorem of_groups_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (groups : List (List (Large D))) (hlen : groups.length = 7)
    (hcover : ∀ a : Large D, a ∈ groups.flatten)
    (hsize : ∀ g ∈ groups, g.length ≤ 2)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1)) : False := by
  have located (a : Large D) : ∃ i : Fin groups.length, a ∈ groups[i] := by
    obtain ⟨g, hg, ha⟩ := List.mem_flatten.mp (hcover a)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hg
    exact ⟨⟨i, hi⟩, he.symm ▸ ha⟩
  let pos (a : Large D) : Fin groups.length := (located a).choose
  let c : Paint (Circumstances.M D) 7 := fun a => Fin.cast hlen (pos a)
  have loc (a : Large D) : a ∈ groups[pos a] := (located a).choose_spec
  have proper : Proper c := by
    intro a b hab hmeet he
    have he' : pos a = pos b := Fin.ext (congrArg (fun i : I => i.val) he)
    let row := groups.get (pos a)
    have ha : a ∈ row := loc a
    have hb : b ∈ row :=
      Eq.mp (congrArg (fun k : Fin groups.length => b ∈ groups.get k) he'.symm) (loc b)
    have h : row.Pairwise (fun p q => Disjoint p.1 q.1) :=
      hdisj _ (List.getElem_mem (pos a).isLt)
    obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hb
    have hne : i ≠ j := fun h => by
      subst j
      exact hab (hai.symm.trans hbj)
    obtain ⟨v, hv⟩ := hmeet
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn : Disjoint a.1 b.1 := by
        simpa only [hai,hbj] using List.pairwise_iff_getElem.mp h i j hi hj hlt
      exact disjoint_left.mp hn (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · have hn : Disjoint b.1 a.1 := by
        simpa only [hai,hbj] using List.pairwise_iff_getElem.mp h j i hj hi hgt
      exact disjoint_left.mp hn (mem_inter.mp hv).2 (mem_inter.mp hv).1
  refine contradiction_at D f hc c proper ?_
  intro i
  let j : Fin groups.length := Fin.cast hlen.symm i
  have hsub : cblk c i ⊆ groups[j].toFinset := by
    intro a ha
    have he := (mem_filter.mp ha).2
    have hp : pos a = j := Fin.ext (congrArg (fun i : I => i.val) he)
    have hm : a ∈ groups.get j :=
      Eq.mp (congrArg (fun k : Fin groups.length => a ∈ groups.get k) hp) (loc a)
    exact List.mem_toFinset.mpr hm
  exact ((card_le_card hsub).trans (List.toFinset_card_le _)).trans
    (hsize _ (List.getElem_mem j.isLt))

theorem of_groups (D : Circumstances) (hc : 3 ≤ colorSize D)
    (groups : List (List (Large D))) (hlen : groups.length = 7)
    (hcover : ∀ a : Large D, a ∈ groups.flatten)
    (hsize : ∀ g ∈ groups, g.length ≤ 2)
    (hdisj : ∀ g ∈ groups, g.Pairwise (fun a b => Disjoint a.1 b.1)) : False :=
  of_groups_at D (SubA2Frame.i3 (Circumstances.labels D)) hc groups hlen hcover hsize hdisj

end C00OtherThreeProof_BalancedPairs
end

section
/- Transport a checked numerical pairing partition back to the blocks
of the original C00 configuration. -/

open Finset C00OtherThreeProof_EncodedFamily
open scoped Classical
open private V I csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.c Circumstances.labels colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.i3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_NormalizedCertificate (block block_disjoint_sound)
open C00OtherThreeProof_MaskBridge (vertex_mask_bit)

namespace C00OtherThreeProof_PairedGeometryTransport

private noncomputable def encode (l : V ↪ Fin 12) {D : Circumstances} (T : Large D) : Nat :=
  (block (enumerate l T.1)).vertices

private theorem encode_injective (l : V ↪ Fin 12) (D : Circumstances) :
    Function.Injective (encode l : Large D → Nat) := by
  intro A B he
  apply Subtype.ext
  apply Finset.ext
  intro v
  have hn (T : Large D) : (encode l T).testBit (l v).val = true ↔ v ∈ T.1 := by
    rw [encode, vertex_mask_bit]
    constructor
    · intro h
      obtain ⟨u, hu, heu⟩ := (enumerate_encodes l T.1 _).mp h
      exact l.injective (Fin.ext heu) ▸ hu
    · intro h
      exact (enumerate_encodes l T.1 _).mpr ⟨v, h, rfl⟩
  rw [← hn A, ← hn B, he]

private theorem disjoint_of_mask (l : V ↪ Fin 12) {D : Circumstances} {A B : Large D}
    (h : C00OtherThreeProof_FinitePairings.disjoint (encode l A) (encode l B) = true) : Disjoint A.1 B.1 := by
  apply disjoint_left.mpr
  intro v hvA hvB
  have ha := (enumerate_encodes l A.1 (l v).val).mpr ⟨v, hvA, rfl⟩
  have hb := (enumerate_encodes l B.1 (l v).val).mpr ⟨v, hvB, rfl⟩
  exact block_disjoint_sound (beq_iff_eq.mp h) _ ha hb

set_option maxHeartbeats 1000000 in
theorem contradiction_at (D : Circumstances) (f : I) (hc : 3 ≤ csz (Circumstances.c D) f)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00OtherThreeProof_FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) :
    False := by
  obtain ⟨groups, hPerm, hGroup, hNum⟩ := C00OtherThreeProof_FinitePairings.partition check
  obtain ⟨B, _⟩ := List.length_pos_iff_exists_mem.mp (show 0 < actual.length by omega)
  letI : Nonempty (Large D) := ⟨B⟩
  let decode : Nat → Large D := Function.invFun (encode l)
  have hLeft : Function.LeftInverse decode (encode l) :=
    Function.leftInverse_invFun (encode_injective l D)
  have mask_decode (m : Nat) (hm : m ∈ groups.flatten) : encode l (decode m) = m := by
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp (hPerm.mem_iff.mp hm)
    exact congrArg (encode l) (hLeft A)
  let parts := groups.map (List.map decode)
  have hlen' : parts.length = 7 := by
    rw [show parts.length = groups.length by simp [parts]]
    rw [List.length_map] at hNum
    omega
  have hflat : parts.flatten.Perm actual := by
    rw [show parts.flatten = groups.flatten.map decode by symm; exact List.map_flatten]
    have h := hPerm.map decode
    simpa only [List.map_map, hLeft.comp_eq_id, List.map_id] using h
  refine C00OtherThreeProof_BalancedPairs.of_groups_at D f hc parts hlen'
    (fun a => (hflat.mem_iff).mpr (hcover a)) ?_ ?_
  · intro g hg
    obtain ⟨nums, hn, rfl⟩ := List.mem_map.mp hg
    have hf := hGroup nums hn
    cases nums with
    | nil => exact (show False from hf).elim
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons b rest =>
        cases rest with
        | nil => simp
        | cons c more => exact (show False from hf).elim
  · intro g hg
    obtain ⟨nums, hn, rfl⟩ := List.mem_map.mp hg
    have hf := hGroup nums hn
    cases nums with
    | nil => exact (show False from hf).elim
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons b rest =>
        cases rest with
        | cons c more => exact (show False from hf).elim
        | nil =>
          have ha := mask_decode a (List.mem_flatten.mpr ⟨[a, b], hn, by simp⟩)
          have hb := mask_decode b (List.mem_flatten.mpr ⟨[a, b], hn, by simp⟩)
          have hd : C00OtherThreeProof_FinitePairings.disjoint a b = true := hf
          have hm : C00OtherThreeProof_FinitePairings.disjoint (encode l (decode a)) (encode l (decode b)) = true := by
            rw [ha, hb]
            exact hd
          have h := disjoint_of_mask l hm
          exact List.pairwise_cons.mpr
            ⟨fun z hz => (List.mem_singleton.mp hz).symm ▸ h, by simp⟩

theorem contradiction (D : Circumstances) (hc : 3 ≤ colorSize D)
    (l : V ↪ Fin 12) (actual : List (Large D)) (hlen : 7 ≤ actual.length)
    (hcover : ∀ a : Large D, a ∈ actual)
    (check : C00OtherThreeProof_FinitePairings.check actual.length (actual.length - 7) (actual.map (encode l)) = true) : False :=
  contradiction_at D (SubA2Frame.i3 (Circumstances.labels D)) hc l actual hlen hcover check

end C00OtherThreeProof_PairedGeometryTransport
end

section
/- A certified pairing for every smaller-core layout rules out a three-block color. -/

open Finset C00OtherThreeProof_H1ActualGroups C00OtherThreeProof_H1PackedRows C00OtherThreeProof_OtherThreeLabels C00OtherThreeProof_OtherThreeKernel
open C00OtherThreeProof_OtherThreeChoice C00OtherThreeProof_OtherThreePartition C00OtherThreeProof_OtherThreeGroups C00OtherThreeProof_OtherThreePacked
open scoped Classical
open private V I Triples cblk csz
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private Circumstances Circumstances.M Circumstances.x Circumstances.c Circumstances.labels
  Circumstances.proper Circumstances.balanced colorSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private SubA2Frame.Tx SubA2Frame.hTxc SubA2Frame.i3 suba2_bal_31_hit
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
open C00OtherThreeProof_EightColoring (Large)
open C00OtherThreeProof_ThreeSingletonColors (singles)
open C00OtherThreeProof_H1QuadGeometryCheck (vertices compatible meets quadCount combinedEdges)
open C00OtherThreeProof_OtherThreeChoice (m q)
open C00OtherThreeProof_OtherThreeKernel (singletonRows singletonRows_mem avoidsX first base hasX)
open C00OtherThreeProof_OtherThreePacked (base_eq root_eq packed_row avoid_iff)
open C00OtherThreeProof_OtherThreePartition (C S groups restColors other mem_C mem_S mem_other mem_groups ordered_groups one_x group_lengths other_nodup order)
open C00OtherThreeProof_H1GroupedRows (quad_append)
open C00OtherThreeProof_OtherThreeGroups (Tested)
open C00OtherThreeProof_PackedQuadCount (count_quads)

namespace C00OtherThreeProof_OtherThreeFinish

variable {D : Circumstances} {f : I} {T : Large D}

private theorem singleton_certificate (L : Labels D f T) (hf : csz (Circumstances.c D) f = 3)
    (hc : colorSize D = 2) (hT : T ∈ singles D) (hT3 : T.1.card = 3)
    (hq : quadCount ((C L ++ S L).map (encode L.e.toEmbedding)) ≤ q D) :
    (S L).map (encode L.e.toEmbedding) ∈ singletonRows L.a L.b L.c (singles D).card (q D) := by
  let l := L.e.toEmbedding
  let U := (singles D).erase T
  let tail := blocks D l U
  have h1 (a : Large D) (ha : a ∈ singles D) : csz (Circumstances.c D) (Circumstances.c D a) = 1 :=
    (mem_filter.mp ha).2
  have hmember (a : Large D) (ha : a ∈ tail) : a ≠ T ∧ a ∈ singles D :=
    mem_erase.mp ((blocks_mem D l U a).mp ha)
  have different (a b : Large D) (ha : a ∈ singles D) (hb : b ∈ C L) : a ≠ b := by
    intro he
    have h := h1 a ha
    rw [he, (mem_C L b).mp hb, hf] at h
    omega
  have singleton_clique (a b : Large D) (ha : a ∈ singles D) (hb : b ∈ singles D) (hne : a ≠ b) :
    meets (encode l a) (encode l b) = true := by
    apply (meets_encodes l a b).mpr
    by_contra h
    exact C00OtherThreeProof_DoubleIntoSingletons.merge_singletons D a b hne (h1 a ha) (h1 b hb)
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
  have hNoX (a : Large D) (ha : a ∈ singles D) : Circumstances.x D ∉ a.1 := by
    intro hx
    have h := h1 a ha
    rw [x_only_tx D hx, SubA2Frame.hTxc (Circumstances.labels D)] at h
    change csz (Circumstances.c D) (SubA2Frame.i3 (Circumstances.labels D)) = 2 at hc
    omega
  have hBase : (C L).map (encode l) = base L.a L.b L.c := base_eq L
  have hRoot : encode l T = first L.a L.b := root_eq L hT3
  change encode l T :: tail.map (encode l) ∈ _
  rw [hRoot]
  apply singletonRows_mem
  · rw [List.length_map, blocks_length, card_erase_of_mem hT]
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hne, ha'⟩ := hmember a ha
    refine ⟨packed_row l L.xLast a, (avoid_iff l L.xLast a).mpr (hNoX a ha'), ?_, ?_, ?_⟩
    · rw [← hBase]
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      apply (meets_encodes l a b).mpr
      rw [inter_comm]
      exact suba2_bal_31_hit (Circumstances.proper D) (Circumstances.balanced D) hf (h1 a ha')
        (mem_filter.mpr ⟨mem_attach _ _, (mem_C L b).mp hb⟩) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
    · rw [← hBase, ← hRoot, List.all_cons, Bool.and_eq_true]
      refine ⟨linear_encodes D l hne, List.all_eq_true.mpr ?_⟩
      intro r hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact linear_encodes D l (different a b ha' hb)
    · rw [← hRoot]
      exact singleton_clique a T ha' hT hne
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (blocks_sorted D l U)
    intro a b ha hb hlt
    have hne : a ≠ b := fun he => hlt.ne (congrArg (key l) he)
    exact ⟨hlt, Bool.and_eq_true_iff.mpr ⟨singleton_clique a b (hmember a ha).2 (hmember b hb).2 hne,
      linear_encodes D l hne⟩⟩
  · simpa only [← hBase, ← hRoot, ← List.map_cons, ← List.map_append, S] using hq

private def sizes (D : Circumstances) (f : I) : List Nat :=
  List.replicate (restColors D f 2).card 2 ++ List.replicate (restColors D f 3).card 3

private def Verified (D : Circumstances) (f : I) : Prop :=
  ∀ a b c : Bool, !(a && b && c) = true → ∃ n : Nat,
    (singletonRows a b c (singles D).card (q D)).length ≤ n ∧
    C00OtherThreeProof_OtherThreeCached.window a b c (singles D).card (q D) (sizes D f) 0 n = true

set_option maxHeartbeats 2400000 in
theorem impossible_of_singleton (D : Circumstances) (hc : colorSize D = 2) (f : I)
    (hf : csz (Circumstances.c D) f = 3) (hmin : 7 ≤ m D)
    (T : Large D) (hT : T ∈ singles D) (hT3 : T.1.card = 3) (checked : Verified D f) : False := by
  obtain ⟨L⟩ := C00OtherThreeProof_OtherThreeLabels.normalize D hc hf T (mem_filter.mp hT).2 hT3
  let l := L.e.toEmbedding
  let core := (C L).map (encode l)
  let singletons := (S L).map (encode l)
  let otherRows := (groups L).map (List.map (encode l))
  let actual := C L ++ S L ++ (groups L).flatten
  have hAll := all_blocks L hc hf hT
  have he : actual.map (encode l) = core ++ singletons ++ otherRows.flatten := by
    simp only [actual, core, singletons, otherRows, List.map_append, List.map_flatten]
  have hquad := count_quads D l actual hAll
  change quadCount (actual.map (encode l)) = q D at hquad
  rw [he, quad_append] at hquad
  have hqb : quadCount (core ++ singletons) ≤ q D := by omega
  have hq : q D - quadCount (core ++ singletons) = quadCount otherRows.flatten := by omega
  have ht := singleton_certificate L hf hc hT hT3 (by simpa only [List.map_append] using hqb)
  have hsep : ∀ a ∈ otherRows.flatten, ∀ b ∈ core ++ singletons, compatible a b = true := by
    change ∀ a ∈ (((groups L).map (List.map (encode l))).flatten), _
    rw [← List.map_flatten, ← List.map_append]
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hne,hge⟩ := (mem_groups L hc A).mp hA
    apply linear_encodes D l
    intro hh
    rcases List.mem_append.mp hB with hB | hB
    · exact hne (hh.symm ▸ (mem_C L B).mp hB)
    · have hB1 := (mem_S L hT B).mp hB
      rw [← hh] at hB1
      omega
  have hxlen (g : _) (hg : g ∈ otherRows) (hx : hasX g = true) : g.length = 2 := by
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hG
    have h := (group_x L.xLast i).mp hx
    rw [List.length_map, group_length, h]
    exact hc
  have hlocal : ∀ r ∈ otherRows, Tested core singletons r := by
    intro r hr
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hn,h2⟩ := (mem_other L hc i).mp hi
    exact local_tests l L.xLast hf hn.symm h2 (C L) (S L) (fun a ha => (mem_C L a).mp ha) (fun a ha => (mem_S L hT a).mp ha)
  have hcross : otherRows.Pairwise (fun g h => ∀ b ∈ g, ∀ a ∈ h, compatible a b = true) := by
    change (((other L).map (group D l)).map (List.map (encode l))).Pairwise _
    rw [List.pairwise_map, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (other_nodup L))
    intro i j hij r hr s hs
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hr
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hs
    apply linear_encodes D l
    intro hh
    exact hij (((group_mem D l i R).mp hR).symm.trans (hh ▸ (group_mem D l j S).mp hS))
  have hfit := fits core singletons otherRows (combinedEdges (core ++ singletons) 0) none false
    (fun _ _ => rfl) (ordered_groups L) hlocal hcross
    (C00OtherThreeProof_H1GroupedRows.disjoint_combined _ _ hsep) (by simpa using one_x L hc hf) hxlen
  have hSizes : otherRows.map List.length = sizes D f := by
    have hmap (xs : List (List (Large D))) :
        (xs.map (List.map (encode l))).map List.length = xs.map List.length := by
      simp [List.map_map, Function.comp_def]
    unfold otherRows
    rw [hmap]
    unfold groups other sizes
    simp only [List.map_append]
    exact congrArg₂ List.append (group_lengths L 2) (group_lengths L 3)
  rw [← hq, hSizes, show core = base L.a L.b L.c from base_eq L] at hfit
  obtain ⟨n, hN, hWindow⟩ := checked L.a L.b L.c L.okay
  have hchecked := C00OtherThreeProof_OtherThreeCached.checked_layout hN hWindow ht hfit
  have hactual : 7 ≤ actual.length := by
    rw [hAll.length_eq, length_toList, card_univ, Fintype.card_coe]
    change 7 ≤ m D
    exact hmin
  apply C00OtherThreeProof_PairedGeometryTransport.contradiction_at D f (by omega) l actual hactual
    (fun a => hAll.mem_iff.mpr (mem_toList.mpr (mem_univ a)))
  rw [← show core = base L.a L.b L.c from base_eq L, ← he] at hchecked
  simp only [C00OtherThreeProof_H1QuadGeometryCheck.checkLayout, List.length_map, List.map_map] at hchecked
  exact hchecked

theorem impossible (D : Circumstances) (hc : colorSize D = 2) (f : I)
    (hf : csz (Circumstances.c D) f = 3) (hmin : 10 ≤ m D) (hmax : m D ≤ 12)
    (hb : 2 * m D + 3 * q D ≤ 30) (checked : Verified D f) : False := by
  obtain ⟨T,hT,hT3⟩ := singleton_triple D hc hf hmin hmax hb
  exact impossible_of_singleton D hc f hf (by omega) T hT hT3 checked

end C00OtherThreeProof_OtherThreeFinish
end

open Finset
open private Circumstances Circumstances.c colorSize from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
open private I csz from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private smallerCase largeCount quadCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
open C00OtherThreeProof_OtherThreeKernel (singletonRows)
open C00OtherThreeProof_OtherThreeCached (window)
open C00OtherThreeProof_OtherThreeChoice (m q colors palette singleton_count class_bound)
open C00OtherThreeProof_OtherThreePartition (restColors)
open C00OtherThreeProof_OtherThreeFinish (Verified sizes)

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

private def CheckSeed (q s : Nat) (sizes : List Nat) : Prop :=
  ∀ a b c : Bool, !(a && b && c) = true → ∃ n : Nat,
    (singletonRows a b c s q).length ≤ n ∧ window a b c s q sizes 0 n = true

def H1 : Prop := CheckSeed 2 5 [2] ∧ CheckSeed 3 5 [2]
def H2 : Prop := CheckSeed 2 4 [2, 2]
def H3 : Prop := CheckSeed 2 3 [2, 2, 2] ∧ CheckSeed 2 4 [2, 3]

def H4 : Prop := ∀ D : Circumstances, colorSize D = 2 → smallerCase D →
  10 ≤ largeCount D → 2 ≤ quadCount D → (∀ i : I, csz (Circumstances.c D) i ≤ 2) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro h10 h11 h12 htwo D hc hcounts hmin hq
  by_cases hthree : ∃ i : I, csz (Circumstances.c D) i = 3
  · obtain ⟨f, hf⟩ := hthree
    have hbound : 2 * m D + 3 * q D ≤ 30 := hcounts.2.2.1
    have hmax : m D ≤ 12 := hcounts.2.1
    have hmin' : 10 ≤ m D := hmin
    apply C00OtherThreeProof_OtherThreeFinish.impossible D hc f hf hmin' hmax hbound
    have not_two : f ∉ colors D 2 := by simp [colors, hf]
    have is_three : f ∈ colors D 3 := by simp [colors, hf]
    have hTwo : (restColors D f 2).card = (colors D 2).card := by simp [restColors, erase_eq_of_notMem not_two]
    have hThree : (restColors D f 3).card = (colors D 3).card - 1 := card_erase_of_mem is_three
    change 2 ≤ q D at hq
    unfold Verified sizes
    rw [singleton_count D, hTwo, hThree]
    rcases palette D hc hf hmin' hmax with he | he | he | he
    · obtain ⟨hm,hs,hb,hc3⟩ := he
      rw [hs,hb,hc3]
      have hq' : q D = 2 ∨ q D = 3 := by omega
      rcases hq' with hq' | hq'
      · rw [hq']; exact h10.1
      · rw [hq']; exact h10.2
    · obtain ⟨hm,hs,hb,hc3⟩ := he
      rw [hs,hb,hc3]
      have hq' : q D = 2 := by omega
      rw [hq']
      exact h11
    · obtain ⟨hm,hs,hb,hc3⟩ := he
      rw [hs,hb,hc3]
      have hq' : q D = 2 := by omega
      rw [hq']
      exact h12.1
    · obtain ⟨hm,hs,hb,hc3⟩ := he
      rw [hs,hb,hc3]
      have hq' : q D = 2 := by omega
      rw [hq']
      exact h12.2
  · exact htwo D hc hcounts hmin hq (fun i => by
      have h := class_bound D hc i
      have hn : csz (Circumstances.c D) i ≠ 3 := fun he => hthree ⟨i,he⟩
      omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
